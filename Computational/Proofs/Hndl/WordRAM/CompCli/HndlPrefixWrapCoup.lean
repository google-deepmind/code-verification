/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded appears in public signature
public import Computational.Proofs.Hndl.CompCli.Defs -- proof-setup: allow-public-import bhHndlPrefixRedWithSessionTracked, TargetFsGuarded, pqxdhKeyIndImpl1KeyHndl appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlBhGoodAns appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg -- proof-setup: allow-public-import hndlPrefixWrapTransducer and HndlPrefixCompiledPack appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import eqOnAnsPred appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessHonestAns appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import bankSz appears in public signatures
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup1
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets
import Computational.Proofs.LibsignalCli.MainHaltedDefs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# End-to-End Honest Kernel Coupling for `hndlPrefixWrapTransducer` (`HndlPrefixWrapCoup`)

Bridges the shallow HNDL session-tracked prefix reduction
`bhHndlPrefixRedWithSessionTracked (kemFailCoreTracker C.F K) P (pqxdhKeyIndImpl1KeyHndl S P) ... k`
on `B_A` directly to `Rw_hndl.{eval1Kernel, eval2Kernel}` (`hndlPrefixWrapTransducer`) on any
`B_raw` agreeing with `B_A` under `eqOnAnsPred (hndlBhGoodAns w S ℓ b qStart)` by combining
`HndlPrefixWrapCoup1` (Steps 1–2) with direct honest-phase coupling (Step 4) and `B_A ↔ B_raw`
transport (Step 5), exporting `hndlPrefixWrap_kernel_coupling_closed`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros
  RAMProgram RAMSnapshot RAMTransducerMid RAMWordWindow ShortAnsAt TwoStageRAMTransducer
  ansBudgetSum evalRAMPhase runRAMHandleLoop runRAMStage1Loop stepFuel)
open _root_.ReductionDsl (Comp Env Expr Iface Mid TwoStageCostedReduction Ty atomicE2EOps
  atomicPureOps atomicSig e2eSessionTargetIface prefixCtxT smQT smQenc)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ Primitives QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open _root_.CryptoGames.SM (MakesAtMostQueries)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes SessAdv bhModelSmDefault configRefuseEarlyBobCorr
  e2eTargetGameCodec paramsIdsWithSpqr sessionSchemeFixedSpk stageOneAsProbComp)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessGA mprimAnsBudget
  sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG modelCls prefixWire)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (drvTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (sessHTy)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedEval (e2eTargetGameCodec_rdec_atomicGameRespEnc)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftVal renExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRawTbl e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt mprim_tightShortAnsAt)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.Hndl.CompCli.Defs (TargetFsGuarded bhHndlPrefixRedWithSessionTracked
  pqxdhKeyIndImpl1KeyHndl)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (bhAnsBudgetTight_le_hndlBhAnsBudget
  hndlBhAnsBudget hndlBhGoodAns)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile (HndlPrefixCompiledPack
  hndlPrefixDelta hndlPrefixInv1 hndlPrefixInv2 hndlPrefixInvP hndlPrefixReach1 hndlPrefixReach2
  hndlPrefixReachP hndlPrefixTransducer hndlPrefixInv1_step_down hndlPrefixInv2_step_down
  hndlPrefixReach1_step_down hndlPrefixReach2_step_down)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslDefs (hndlPrefixRedRaw)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds (hndlPrefixRedGuarded
  hndlPrefixRedGuarded_chDone_congr hndlPrefixRedGuarded_finish_eval
  hndlPrefixRedGuarded_handlePost_congr hndlPrefixRedGuarded_handlePre_congr
  hndlPrefixRedGuarded_init_congr hndlPrefixRedGuarded_resume_congr)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard (RAMDataFits ramDataFits_empty)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec
  (fst_mem_support_of_mem_support_trackCorrFlag isNonCorrSessDomain isSessDomain trackCorrFlag
    trackCorrFlagStep trackCorrFlag_bind trackCorrFlag_map trackCorrFlag_pure)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh (extractDhSecretsResp revDhPostProg
  revDhPostProg_spec revDhPreProg revDhPreProg_spec)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup1 (dhSecretsGameRespE2EE
  env_get_succ env_get_zero hndlPrefixRedSemantic hndlPrefixRedSemanticGuarded
  hndlPrefixRedSemanticGuarded_eval1_and_eval2_eq hndlPrefixRedSemantic_stage12_eq_bhHndl
  hndlQEncBundle32OkE2EE hndlQEncBundle32OkE2EE_eval_eq_pure isRevealDhSecretsE2EE
  isRevealDhSecretsE2EE_eval isRevealDhSecretsQ
  isRevealDhSecretsQ_eq_false prefixSubsHndl rdec_dhSecretsGameRespE2EE
  reSampR2_hndlPrefixRedSemanticGuarded_deq)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg (hndlPrefixWrapTransducer
  hndlPrefixWrap_honest_phases proj12 proj12_touched)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (encInRevDhBits_len encode_revDh_bh s7)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono exprOpsB
  exprOps_of_exprOpsB)
open Computational.Proofs.WordRAM.Compile.CompileSim (phaseOKG_coup)
open Computational.Proofs.WordRAM.Compile.Compiled (gsupp_of_simulateQ)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup optionT_lift_inj simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.Transducer (phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight
  deqOnAnsPred eqOnAnsPred restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (IsInlE2EOp isPure_liftE2E)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound (targetAdvPerInstanceBounded_of_bh)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi.Internal
  (liftVal_unliftVal unliftVal unliftVal_liftVal unliftVal_prod_fst unliftVal_prod_snd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedCoupling.Internal
  (liftVal_list_length)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (liftC_renameM
  reSampC_renameM renComp_eq_renameM)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (gsupp_liftPureRed2_handlePre
  liftE_eq_ret_of_qFree lowerPrefixOpC lowerPrefixOpC_bind lowerPrefixOpC_caseOpt_of_qFree
  lowerPrefixOpC_caseSum_of_qFree lowerPrefixOpC_ite_of_qFree lowerPrefixOpC_ret_of_qFree
  prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR fwdU_e2eSessionTargetIfaceR_wQ liftPureRed2 prefixLiftIface prefixWireBij)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOrig wOrig)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  SessHonestAns)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (sessNoneDflt
  sessNoneDflt_honest)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl_eval)
open Computational.Proofs.WordRAM.Form1.Composition.TrackHaltedHonestAns
  (gameRTrackHalted_deq_of_honestBound)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
  (advGameBounded_of_bhTargetAdvPerInstanceBounded isQueryBoundP_restrictAnsPred_of_deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (MPrimSessHonestBoth
  bhGA_encode_sigma_eq gameRTrackHalted_deq_of_bothHonest midToRes
  mprimSessHonestBoth_imp_honest mprimSessHonestBoth_imp_short post_of_stepAt_evalRAMPhase
  sessHonestAns_nonempty support_restrictAnsPred_mono)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (isQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (liftPred)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (evalRAMPhase_transport)

/-! ## §4. Step 4 — Direct Honest-Phase Coupling `reSampR2 hndlPrefixRedSemanticGuarded` ↔ `Rw_hndl` -/

section Step4Coupling

/-- Generic `Coup` transport through any `simulateQ fImpl` (preserving `OptionT.lift`). -/
private theorem coup_simulateQ {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    {α β : Type} {R : α → β → Prop}
    (fImpl : QueryImpl W₁ (OracleComp W₂))
    {x : OracleComp W₁ α} {y : OracleComp W₁ β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y)) :
    Coup R (OptionT.lift (simulateQ fImpl x)) (OptionT.lift (simulateQ fImpl y)) := by
  have hSuppSub : ∀ {γ : Type} (c : OracleComp W₁ γ) (v : γ),
      v ∈ support (simulateQ fImpl c) → v ∈ support c := by
    intro γ c
    induction c using OracleComp.inductionOn with
    | pure a => intro v hv; simpa using hv
    | query_bind q mx ih =>
        intro v hv
        rw [simulateQ_query_bind, mem_support_bind_iff] at hv
        rcases hv with ⟨r, _, hrv⟩
        rw [mem_support_bind_iff]
        exact ⟨r, mem_support_query q r, ih r v hrv⟩
  obtain ⟨J, hJ1, hJ2, hJS⟩ := h
  have h1 : Option.map Prod.fst <$> J.run = some <$> x := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ1
  have h2 : Option.map Prod.snd <$> J.run = some <$> y := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ2
  refine ⟨OptionT.mk (simulateQ fImpl J.run), ?_, ?_, ?_⟩
  · apply OptionT.ext
    simp only [OptionT.run_map, OptionT.run_mk, OptionT.run_lift]
    have hLiftEq : (simulateQ fImpl x >>= fun a => pure (some a)) = some <$> simulateQ fImpl x := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [hLiftEq, ← simulateQ_map, ← simulateQ_map]
    exact congrArg (simulateQ fImpl) h1
  · apply OptionT.ext
    simp only [OptionT.run_map, OptionT.run_mk, OptionT.run_lift]
    have hLiftEq : (simulateQ fImpl y >>= fun a => pure (some a)) = some <$> simulateQ fImpl y := by
      rw [map_eq_bind_pure_comp]; rfl
    rw [hLiftEq, ← simulateQ_map, ← simulateQ_map]
    exact congrArg (simulateQ fImpl) h2
  · intro p hp
    exact hJS p (hSuppSub J.run (some p) hp)

/-- Extract `EvalDistEq` (`=ᵈ`) for `ProbComp` binds directly from a `Coup` on `OptionT.lift`. -/
private theorem evalDistEq_bind_of_coup {α β : Type} {R : α → β → Prop}
    {x : ProbComp α} {y : ProbComp β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y))
    (f : α → ProbComp Bool) (g : β → ProbComp Bool)
    (hfg : ∀ a b, R a b → f a =ᵈ g b) :
    (x >>= f) =ᵈ (y >>= g) := by
  obtain ⟨J, hJ1, hJ2, hJS⟩ := h
  have h1 : (Option.map Prod.fst <$> J.run) = some <$> x := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ1
  have h2 : (Option.map Prod.snd <$> J.run) = some <$> y := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ2
  have hL : (x >>= f) = (J.run >>= fun o => Option.elim o (pure false) (fun p => f p.1)) := by
    have h0 : (x >>= f) = ((some <$> x) >>= fun o => Option.elim o (pure false) f) := by
      rw [bind_map_left]; rfl
    rw [h0, ← h1, bind_map_left]
    refine bind_congr fun o => by cases o <;> rfl
  have hR : (y >>= g) = (J.run >>= fun o => Option.elim o (pure false) (fun p => g p.2)) := by
    have h0 : (y >>= g) = ((some <$> y) >>= fun o => Option.elim o (pure false) g) := by
      rw [bind_map_left]; rfl
    rw [h0, ← h2, bind_map_left]
    refine bind_congr fun o => by cases o <;> rfl
  rw [hL, hR]
  let : MeasurableSpace Bool := ⊤
  refine evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support J.run _ _ fun o ho => ?_)
  cases o with
  | none => rfl
  | some p => exact (hfg p.1 p.2 (hJS p ho)).evalDist_eq

/-- Support witness from `Coup` on `OptionT.lift` (right → left). -/
private theorem exists_left_of_coup_lift {ι : Type} {W : OracleSpec ι}
    {α β : Type} {R : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y)) {b : β} (hb : b ∈ support y) :
    ∃ a ∈ support x, R a b := by
  obtain ⟨J, hJ1, hJ2, hJS⟩ := h
  have h2 : Option.map Prod.snd <$> J.run = some <$> y := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ2
  have hmem : some b ∈ support (Option.map Prod.snd <$> J.run) := by
    rw [h2, support_map]; exact Set.mem_image_of_mem _ hb
  rw [support_map, Set.mem_image] at hmem
  rcases hmem with ⟨o, ho, hEq⟩
  cases o with
  | none => cases hEq
  | some p =>
      cases hEq
      have h1 : Option.map Prod.fst <$> J.run = some <$> x := by
        simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ1
      have hmem1 : some p.1 ∈ support (some <$> x) := by
        rw [← h1, support_map]; exact Set.mem_image_of_mem _ ho
      rw [support_map, Set.mem_image] at hmem1
      rcases hmem1 with ⟨a, ha, hEq1⟩
      have haEq : a = p.1 := Option.some.inj hEq1
      subst haEq
      exact ⟨p.1, ha, hJS p ho⟩

private theorem coup_symm {ι : Type} {W : OracleSpec ι} {α β : Type} {R : α → β → Prop}
    {x : OptionT (OracleComp W) α} {y : OptionT (OracleComp W) β} (h : Coup R x y) :
    Coup (fun b a => R a b) y x := by
  obtain ⟨J, h1, h2, hs⟩ := h
  refine ⟨Prod.swap <$> J, ?_, ?_, ?_⟩
  · rw [Functor.map_map]; exact h2
  · rw [Functor.map_map]; exact h1
  · intro p hp
    simp only [OptionT.run_map, support_map, Set.mem_image] at hp
    rcases hp with ⟨o, ho, hEq⟩
    cases o with
    | none => cases hEq
    | some q =>
        cases hEq
        exact hs q ho

private theorem coup_mono {ι : Type} {W : OracleSpec ι} {α β : Type} {R R' : α → β → Prop}
    {x : OptionT (OracleComp W) α} {y : OptionT (OracleComp W) β}
    (h : Coup R x y) (hImp : ∀ a b, R a b → R' a b) : Coup R' x y := by
  obtain ⟨J, h1, h2, hs⟩ := h
  exact ⟨J, h1, h2, fun p hp => hImp p.1 p.2 (hs p hp)⟩

private theorem coup_eq_right {ι : Type} {W : OracleSpec ι} {α β : Type} {R : α → β → Prop}
    {x : OptionT (OracleComp W) α} {y y' : OptionT (OracleComp W) β}
    (h : Coup R x y) (heq : y = y') : Coup R x y' := heq ▸ h

private theorem coup_of_eq_right {ι : Type} {W : OracleSpec ι} {α β : Type} {R : α → β → Prop}
    {x : OptionT (OracleComp W) α} {y y' : OptionT (OracleComp W) β}
    (heq : y' = y) (h : Coup R x y) : Coup R x y' := heq.symm ▸ h

private theorem coup_of_eq_both {ι : Type} {W : OracleSpec ι} {α β : Type} {R : α → β → Prop}
    {x x' : OptionT (OracleComp W) α} {y y' : OptionT (OracleComp W) β}
    (hx : x' = x) (hy : y' = y) (h : Coup R x y) : Coup R x' y' := hx.symm ▸ hy.symm ▸ h

private theorem isRevealDhSecretsQ_revDh {S : Setup} {A B : Type} :
    isRevealDhSecretsQ (S := S) (A := A) (B := B) (.inl (.inl .revealDhSecrets)) = true := rfl

private theorem construct_query_bind_spec {ι : Type} {spec : OracleSpec ι} {α β : Type}
    (hp : α → β)
    (hq : ∀ (t : spec.Domain), (spec.Range t → OracleComp spec α) → (spec.Range t → β) → β)
    (t : spec.Domain) (mx : spec.Range t → OracleComp spec α) :
    OracleComp.construct (C := fun _ => β) hp hq
      ((query (spec := spec) t : OracleComp spec (spec.Range t)) >>= mx) =
    hq t mx (fun u => OracleComp.construct (C := fun _ => β) hp hq (mx u)) :=
  OracleComp.construct_query_bind (C := fun _ => β) t mx hp hq

private theorem simulateQ_query_loc {ι : Type} {W : OracleSpec.{0, 0} ι}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (so : QueryImpl W m) (t : W.Domain) :
    simulateQ so (query (spec := W) t) = so t := by
  simp [OracleSpec.query]

private theorem dite_pos_cls {p : Prop} {α : Type*} {a : p → α} {b : ¬ p → α} (h : p) :
    @dite α p (Classical.propDecidable p) a b = a h := by
  cases Classical.propDecidable p with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

/-- Real-`MPrim` evaluation `QueryImpl` mapping `specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)`
into `OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ))`. -/
private def evalMPrimHonest {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP_b : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP_b.P)
    (hSpqr : SpqrOutBounded MP_b.P) :
    QueryImpl (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)))
  | .inl u =>
      (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inl u))
  | .inr (.inl (.inl p)) =>
      let c := SignalPqxdh.primImpl MP_b.P p
      have hFitT := mprim_tightShortAnsAt ℓ Pt hPtLe MP_b hP hSpqr
      have hFitS := mprim_shortAnsAt ℓ Pt hPtLe MP_b hP hSpqr
      liftM ((fun x : Subtype (MonadAttach.CanReturn c) =>
        (⟨x.1, ⟨hFitT (.inl p) x.1 x.2, hFitS (.inl p) x.1 x.2⟩⟩ :
          { a // MPrimSessHonestBoth (Pt := Pt) ℓ (.inl (.inl p)) a })) <$> MonadAttach.attach c)
  | .inr (.inl (.inr p)) =>
      let c := SessionPrim.sessPrimImpl ℓ Pt
        MP_b.sP.C MP_b.sP.K MP_b.sP.Dh MP_b.sP.encPt MP_b.sP.encT MP_b.sP.decT MP_b.sP.lam p
      have hFitT := mprim_tightShortAnsAt ℓ Pt hPtLe MP_b hP hSpqr
      have hFitS := mprim_shortAnsAt ℓ Pt hPtLe MP_b hP hSpqr
      liftM ((fun x : Subtype (MonadAttach.CanReturn c) =>
        (⟨x.1, ⟨hFitT (.inr p) x.1 x.2, hFitS (.inr p) x.1 x.2⟩⟩ :
          { a // MPrimSessHonestBoth (Pt := Pt) ℓ (.inl (.inr p)) a })) <$> MonadAttach.attach c)
  | .inr (.inr sq) =>
      (OracleSpec.query (spec := unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) (.inr sq) :
        OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ))
          { a : (SessGA ℓ).Range sq // SessHonestAns ℓ sq a })

private theorem evalMPrimHonest_compose_restrictAnsPred {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP_b : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP_b.P)
    (hSpqr : SpqrOutBounded MP_b.P) :
    evalMPrimHonest hPtLe MP_b hP hSpqr ∘ₛ
        restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ) =
      restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ) ∘ₛ
        simMPrimAdv ℓ Pt MP_b (SessGA ℓ) := by
  have hLiftProb : ∀ {α : Type} (c : ProbComp α),
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (liftM c : OracleComp (unifSpec + SessGA ℓ) α) =
        (liftM c : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) α) := by
    intro α c
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx ih =>
        rw [liftM_bind, simulateQ_bind]
        refine bind_congr fun r => ?_
        exact ih r
  have hMapLift : ∀ {α β : Type} (f : α → β) (c : ProbComp α),
      f <$> (liftM c : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) α) =
        (liftM (f <$> c) : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) β) := by
    intro α β f c
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx _ => simp [map_eq_bind_pure_comp, bind_assoc]
  funext t
  rcases t with u | ((p | p) | sq)
  · simp only [QueryImpl.compose, restrictAnsPred, simMPrimAdv]
    rw [simulateQ_query_loc, simulateQ_query_loc]; rfl
  · simp only [QueryImpl.compose, restrictAnsPred, simMPrimAdv]
    rw [simulateQ_map, simulateQ_query_loc]
    dsimp only [evalMPrimHonest]
    rw [hLiftProb, hMapLift, Functor.map_map]
    change liftM (Subtype.val <$> MonadAttach.attach (SignalPqxdh.primImpl MP_b.P p)) = _
    rw [WeaklyLawfulMonadAttach.map_attach]
  · simp only [QueryImpl.compose, restrictAnsPred, simMPrimAdv]
    rw [simulateQ_map, simulateQ_query_loc]
    dsimp only [evalMPrimHonest]
    rw [hLiftProb, hMapLift, Functor.map_map]
    let c := SessionPrim.sessPrimImpl ℓ Pt
      MP_b.sP.C MP_b.sP.K MP_b.sP.Dh MP_b.sP.encPt MP_b.sP.encT MP_b.sP.decT MP_b.sP.lam p
    change liftM (Subtype.val <$> MonadAttach.attach c) = _
    rw [WeaklyLawfulMonadAttach.map_attach]
  · simp only [QueryImpl.compose, restrictAnsPred, simMPrimAdv]
    rw [simulateQ_map, simulateQ_query_loc, simulateQ_query_loc]; rfl

private theorem simMPrimAdv_eq_mpSim {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP_b : ModelPrimBundle ℓ Pt) :
    simMPrimAdv ℓ Pt MP_b (SessGA ℓ) = (mpArgsOfBundle MP_b).sim (SessG ℓ) := by
  funext t; rcases t with u | ((p | p) | sq) <;> rfl

private theorem wireIso_prefixWireBij_impl_eq_wireBridge {ℓ w : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) :
    @Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl _ _
        (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) (MPrimG ℓ Pt + SessG ℓ)
        (prefixWireBij ℓ Pt MP w hw0).domCodec (prefixWireBij ℓ Pt MP w hw0).pairCodec _ _
        (WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)) =
      wireBridge (prefixLiftIface ℓ Pt MP w hw0) := by
  funext q
  rcases q with u | ⟨g, x⟩
  · rfl
  · exact ((prefixWireBij ℓ Pt MP w hw0).bridge g x).symm

/-- Unified `PhaseOKG` → `SessHonestAns ℓ` `Coup` directly between `simMPrimAdv (evalRAMPhase ...)`
and `simMPrimAdv (cm.eval ρ)`. -/
private theorem coup_simMPrim_of_phaseOKG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_b : ModelPrimBundle ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP_mp : CryptoWellFormedPrimitivesδ (mpArgsOfBundle MP_b).P)
    (hSpqr_mp : SpqrOutBounded (mpArgsOfBundle MP_b).P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt (mpArgsOfBundle MP_b) w (hwPos hWin)) Γ t}
    {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hPhase : Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _)
      (prefixLiftQueryCodecSpecInst ℓ qep w n (mpArgsOfBundle MP_b) hWin hLaw hPtW hP_mp hSpqr_mp).A
      p fuel snap bs cm ρ m Rel) :
    Coup Rel
      (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ ((mpArgsOfBundle MP_b).sim (SessG ℓ)) (cm.eval ρ)))) := by
  have hPtLe : ∀ x : Pt, (BitCodec.encode x).length ≤ 512 :=
    let ⟨kw, hkw, hEq⟩ := hPtW; fun x => (hEq x).le.trans hkw
  let hP : CryptoWellFormedPrimitivesδ MP_b.P := hP_mp
  let hSpqr : SpqrOutBounded MP_b.P := hSpqr_mp
  let MP := mpArgsOfBundle MP_b
  let hw0 := hwPos hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP_mp hSpqr_mp
  let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let impl := restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
  have hAnsIn : AnswersIn impl qcs.A := by
    intro g z y hy
    dsimp only [impl] at hy
    rw [QueryImpl.apply_compose,
      Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inr, simulateQ_map] at hy
    have hQ : simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ))
        (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inr (e.toQ ⟨g, z⟩))) =
        restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) (.inr (e.toQ ⟨g, z⟩)) := by
      simp [OracleSpec.query]
    rw [hQ] at hy
    simp only [restrictAnsPred, Functor.map_map, support_map, Set.mem_image] at hy
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
    exact qcs.honest_to_A_sessionIO hw0 g z a (mprimSessHonestBoth_imp_honest _ _ ha)
  have hC := phaseOKG_coup w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) _ p fuel snap bs cm ρ m Rel
    hPhase impl hAnsIn
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  have hC' := coup_simulateQ (evalMPrimHonest hPtLe MP_b hP hSpqr) hC
  have hL : simulateQ (evalMPrimHonest hPtLe MP_b hP hSpqr)
      (simulateQ impl (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0))
        w RAMMacros.none p fuel snap bs)) =
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p fuel snap bs)) := by
    dsimp only [impl]
    rw [QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose (evalMPrimHonest _ _ _ _),
      evalMPrimHonest_compose_restrictAnsPred hPtLe MP_b hP hSpqr,
      QueryImpl.simulateQ_compose, evalRAMPhase_transport e]
  have hR : simulateQ (evalMPrimHonest hPtLe MP_b hP hSpqr)
      (simulateQ impl (m <$> wireEval cm ρ)) =
      m <$> simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (MP.sim (SessG ℓ)) (cm.eval ρ)) := by
    rw [simulateQ_map, simulateQ_map]
    congr 1
    dsimp only [impl]
    rw [QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose (evalMPrimHonest _ _ _ _),
      evalMPrimHonest_compose_restrictAnsPred hPtLe MP_b hP hSpqr,
      QueryImpl.simulateQ_compose, simMPrimAdv_eq_mpSim MP_b,
      wireIso_prefixWireBij_impl_eq_wireBridge MP hw0, wireBridge_sound]
  rw [hL, hR] at hC'
  exact hC'

private theorem coup_simMPrim_of_phaseOK {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_b : ModelPrimBundle ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP_mp : CryptoWellFormedPrimitivesδ (mpArgsOfBundle MP_b).P)
    (hSpqr_mp : SpqrOutBounded (mpArgsOfBundle MP_b).P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt (mpArgsOfBundle MP_b) w (hwPos hWin)) Γ t}
    {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hPhase : Computational.Proofs.WordRAM.Compile.Transducer.PhaseOK w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _)
      (prefixLiftQueryCodecSpecInst ℓ qep w n (mpArgsOfBundle MP_b) hWin hLaw hPtW hP_mp hSpqr_mp).A
      p fuel snap bs cm ρ m Rel) :
    Coup Rel
      (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ ((mpArgsOfBundle MP_b).sim (SessG ℓ)) (cm.eval ρ)))) := by
  have hPtLe : ∀ x : Pt, (BitCodec.encode x).length ≤ 512 :=
    let ⟨kw, hkw, hEq⟩ := hPtW; fun x => (hEq x).le.trans hkw
  let hP : CryptoWellFormedPrimitivesδ MP_b.P := hP_mp
  let hSpqr : SpqrOutBounded MP_b.P := hSpqr_mp
  let MP := mpArgsOfBundle MP_b
  let hw0 := hwPos hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP_mp hSpqr_mp
  let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let impl := restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
  have hAnsIn : AnswersIn impl qcs.A := by
    intro g z y hy
    dsimp only [impl] at hy
    rw [QueryImpl.apply_compose,
      Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inr, simulateQ_map] at hy
    have hQ : simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ))
        (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inr (e.toQ ⟨g, z⟩))) =
        restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) (.inr (e.toQ ⟨g, z⟩)) := by
      simp [OracleSpec.query]
    rw [hQ] at hy
    simp only [restrictAnsPred, Functor.map_map, support_map, Set.mem_image] at hy
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
    exact qcs.honest_to_A_sessionIO hw0 g z a (mprimSessHonestBoth_imp_honest _ _ ha)
  have hC := phaseOK_coup w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) _ p fuel snap bs cm ρ m Rel
    hPhase impl hAnsIn
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  have hC' := coup_simulateQ (evalMPrimHonest hPtLe MP_b hP hSpqr) hC
  have hL : simulateQ (evalMPrimHonest hPtLe MP_b hP hSpqr)
      (simulateQ impl (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0))
        w RAMMacros.none p fuel snap bs)) =
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p fuel snap bs)) := by
    dsimp only [impl]
    rw [QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose (evalMPrimHonest _ _ _ _),
      evalMPrimHonest_compose_restrictAnsPred hPtLe MP_b hP hSpqr,
      QueryImpl.simulateQ_compose, evalRAMPhase_transport e]
  have hR : simulateQ (evalMPrimHonest hPtLe MP_b hP hSpqr)
      (simulateQ impl (m <$> wireEval cm ρ)) =
      m <$> simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (MP.sim (SessG ℓ)) (cm.eval ρ)) := by
    rw [simulateQ_map, simulateQ_map]
    congr 1
    dsimp only [impl]
    rw [QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose (evalMPrimHonest _ _ _ _),
      evalMPrimHonest_compose_restrictAnsPred hPtLe MP_b hP hSpqr,
      QueryImpl.simulateQ_compose, simMPrimAdv_eq_mpSim MP_b,
      wireIso_prefixWireBij_impl_eq_wireBridge MP hw0, wireBridge_sound]
  rw [hL, hR] at hC'
  exact hC'

/-- `insts.length ≤ nInst + 1` invariant for `qencSat` vs `qenc` equivalence on `.inr ⟨i, sq⟩`. -/
private def InstsLenLeHndl {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  s.1.2.2.2.1.length ≤ nInst + 1

private theorem instsLenLeHndl_of_reach1 {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k m : ℕ}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : hndlPrefixReach1 S ℓ qep n b qStart qs k m s) :
    InstsLenLeHndl (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) s :=
  h.2.1.1.2.1

private theorem instsLenLeHndl_of_reach2 {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ qep n : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {m : ℕ}
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (h : hndlPrefixReach2 S ℓ qep n b qStart qs m s) :
    InstsLenLeHndl (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) s :=
  h.2.1.1.2.1

private theorem simulateQ_liftPureRed2_phases {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (MP : ModelPrimArgs ℓ Pt)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I G Cd rIn aIn aOut ch rIn2 out) :
    let Rp := liftPureRed2 MP R
    (∀ ρ : Env [rIn], simulateQ (MP.sim W) (Rp.init.eval ρ) = R.init.eval ρ) ∧
    (∀ ρ : Env [R.σ, Cd.Q], simulateQ (MP.sim W) (Rp.handlePre.eval ρ) = R.handlePre.eval ρ) ∧
    (∀ ρ : Env [R.σ, aOut], simulateQ (MP.sim W) (Rp.chDone.eval ρ) = R.chDone.eval ρ) ∧
    (∀ ρ : Env [R.σ, R.π, rIn2], simulateQ (MP.sim W) (Rp.resume.eval ρ) = R.resume.eval ρ) ∧
    (∀ ρ : Env [R.σ, Cd.Q], simulateQ (MP.sim W) (Rp.handlePost.eval ρ) = R.handlePost.eval ρ) ∧
    (∀ ρ : Env [R.σ, aOut, rIn2], simulateQ (MP.sim W) (Rp.finish.eval ρ) = R.finish.eval ρ) := by
  have hA := Computational.Proofs.ReductionDsl.OpQueryE2EBij.sim_ansOK_raw W MP I
  have hL : ∀ {Γ t} (c : Comp _ I Γ t) (ρ : Env Γ),
      simulateQ (MP.sim W)
        ((Comp.inlR _ (e2eRest ℓ Pt W)
          (liftC I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I) c)).eval ρ) = c.eval ρ :=
    fun c ρ => (congrArg (simulateQ (MP.sim W)) (Comp.inlR_eval (Rt := e2eRest ℓ Pt W) _ ρ)).trans
      (Computational.Proofs.ReductionDsl.OpQuery.simulateQ_liftC_eval hA c ρ)
  exact ⟨fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.init ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.handlePre ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.chDone ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.resume ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.handlePost ρ),
         fun ρ => (congrArg (simulateQ (MP.sim W))
            ((compUnInl_eval _ _ ρ).trans (compUnInl_eval _ _ ρ))).trans (hL R.finish ρ)⟩

private theorem simulateQ_guardPurePrefixRed2_phases {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ)}
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (s : R.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) :
    let Rg := Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.guardPurePrefixRed2
      S ℓ w (liftPureRed2 MP R)
    simulateQ (MP.sim (SessG ℓ)) (Rg.handlePre.eval (.cons s (.cons q .nil))) =
      (if (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil)) = true
       then R.handlePre.eval (.cons s (.cons q .nil))
       else pure (.inl (.inl (.inl (.inl ())), s))) ∧
    simulateQ (MP.sim (SessG ℓ)) (Rg.handlePost.eval (.cons s (.cons q .nil))) =
      (if (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil)) = true
       then R.handlePost.eval (.cons s (.cons q .nil))
       else pure (.inl (.inl (.inl ())), s)) := by
  intro Rg
  obtain ⟨_, hpreL, _, _, hpostL, _⟩ :=
    simulateQ_liftPureRed2_phases (W := SessG ℓ) (I := I) MP R
  constructor
  · change simulateQ (MP.sim (SessG ℓ))
        (if (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil)) = true
         then (liftPureRed2 MP R).handlePre.eval (.cons s (.cons q .nil))
         else pure (.inl (.inl (.inl (.inl ())), s))) = _
    cases hc : (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil))
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]; rfl
    · simp only [↓reduceIte]
      exact hpreL (.cons s (.cons q .nil))
  · change simulateQ (MP.sim (SessG ℓ))
        (if (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil)) = true
         then (liftPureRed2 MP R).handlePost.eval (.cons s (.cons q .nil))
         else pure (.inl (.inl (.inl ())), s)) = _
    cases hc : (qEncBundle32OkPureE S ℓ Pt (σ := R.σ)).eval (.cons s (.cons q .nil))
    · simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_pure]; rfl
    · simp only [↓reduceIte]
      exact hpostL (.cons s (.cons q .nil))

private theorem hndlPrefixRedGuarded_lift_pre_post {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) :
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let f := e2eSessionReSampFn ℓ Pt w hw0
    let R_raw := hndlPrefixRedRaw S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k
    simulateQ (MP.sim (SessG ℓ)) (Rp'.handlePre.eval (.cons s (.cons q .nil))) =
      (if (hndlQEncBundle32OkE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q .nil)) = true
       then (reSampC f R_raw.handlePre).eval (.cons s (.cons q .nil))
       else pure (.inl (.inl (.inl (.inl ())), s))) ∧
    simulateQ (MP.sim (SessG ℓ)) (Rp'.handlePost.eval (.cons s (.cons q .nil))) =
      (if (hndlQEncBundle32OkE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q .nil)) = true
       then (reSampC f R_raw.handlePost).eval (.cons s (.cons q .nil))
       else pure (.inl (.inl (.inl ())), s)) := by
  intro Rp' f R_raw
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let R0_sat := Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.withCodec2Sat w (reSampR2 f R_orig)
  constructor
  · rw [hndlQEncBundle32OkE2EE_eval_eq_pure]
    have hTrans := hndlPrefixRedGuarded_handlePre_congr
      S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ π c =>
        ∀ (hσ : σ = R0_sat.σ) (hπ : π = R0_sat.π) (s' : R0_sat.σ.denote),
          simulateQ (MP.sim (SessG ℓ))
            ((hσ ▸ hπ ▸ c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
              [R0_sat.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
              (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R0_sat.σ)
                (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod R0_sat.π R0_sat.σ)))).eval
              (.cons s' (.cons q .nil))) =
          (if (qEncBundle32OkPureE S ℓ Pt (σ := R0_sat.σ)).eval (.cons s' (.cons q .nil)) = true
           then R0_sat.handlePre.eval (.cons s' (.cons q .nil))
           else pure (.inl (.inl (.inl (.inl ())), s'))))
    have hOnG :
        ∀ (hσ : (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
              S ℓ MP qep w hw0 b qStart qDR qInst k).σ = R0_sat.σ)
          (hπ : (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
              S ℓ MP qep w hw0 b qStart qDR qInst k).π = R0_sat.π)
          (s' : R0_sat.σ.denote),
          simulateQ (MP.sim (SessG ℓ))
            ((hσ ▸ hπ ▸ (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
              S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre :
              Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
                [R0_sat.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
                (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R0_sat.σ)
                  (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod R0_sat.π R0_sat.σ)))).eval
              (.cons s' (.cons q .nil))) =
          (if (qEncBundle32OkPureE S ℓ Pt (σ := R0_sat.σ)).eval (.cons s' (.cons q .nil)) = true
           then R0_sat.handlePre.eval (.cons s' (.cons q .nil))
           else pure (.inl (.inl (.inl (.inl ())), s'))) := by
      intro hσ hπ s'
      have hσ_eq : hσ = rfl := Subsingleton.elim _ _
      have hπ_eq : hπ = rfl := Subsingleton.elim _ _
      subst hσ_eq; subst hπ_eq
      exact (simulateQ_guardPurePrefixRed2_phases S ℓ w MP R0_sat s' q).1
    exact (hTrans.mpr hOnG) rfl rfl s
  · rw [hndlQEncBundle32OkE2EE_eval_eq_pure]
    have hTrans := hndlPrefixRedGuarded_handlePost_congr
      S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ c =>
        ∀ (hσ : σ = R0_sat.σ) (s' : R0_sat.σ.denote),
          simulateQ (MP.sim (SessG ℓ))
            ((hσ ▸ c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
              [R0_sat.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
              (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R0_sat.σ)).eval
              (.cons s' (.cons q .nil))) =
          (if (qEncBundle32OkPureE S ℓ Pt (σ := R0_sat.σ)).eval (.cons s' (.cons q .nil)) = true
           then R0_sat.handlePost.eval (.cons s' (.cons q .nil))
           else pure (.inl (.inl (.inl ())), s')))
    have hOnG :
        ∀ (hσ : (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
              S ℓ MP qep w hw0 b qStart qDR qInst k).σ = R0_sat.σ)
          (s' : R0_sat.σ.denote),
          simulateQ (MP.sim (SessG ℓ))
            ((hσ ▸ (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
              S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost :
              Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
                [R0_sat.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
                (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R0_sat.σ)).eval
              (.cons s' (.cons q .nil))) =
          (if (qEncBundle32OkPureE S ℓ Pt (σ := R0_sat.σ)).eval (.cons s' (.cons q .nil)) = true
           then R0_sat.handlePost.eval (.cons s' (.cons q .nil))
           else pure (.inl (.inl (.inl ())), s')) := by
      intro hσ s'
      have hσ_eq : hσ = rfl := Subsingleton.elim _ _
      subst hσ_eq
      exact (simulateQ_guardPurePrefixRed2_phases S ℓ w MP R0_sat s' q).2
    exact (hTrans.mpr hOnG) rfl s

set_option maxHeartbeats 800000 in
/-- On any state with `s.1.2.2.2.1.length ≤ nInst + 1` and `nInst + 1 ≤ 2 ^ (w - 2)`, `qencSat` and
`qenc` evaluate identically in `reSampC f (hndlPrefixRedSemanticGuarded.{handlePre, handlePost})`
for every non-`.revealDhSecrets` query `t`. -/
private theorem sat_qenc_eq_std_hndl {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain)
    (hLen : InstsLenLeHndl (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) s)
    (hneRev : t ≠ .inl (.inl .revealDhSecrets)) :
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_rs := reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
      (hndlPrefixRedSemanticGuarded S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k)
    simulateQ (MP.sim (SessG ℓ))
        (Rp'.handlePre.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) =
      R_rs.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) ∧
    simulateQ (MP.sim (SessG ℓ))
        (Rp'.handlePost.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) =
      R_rs.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) := by
  intro Rp' R_rs
  let f := e2eSessionReSampFn ℓ Pt w hw0
  let R_raw := hndlPrefixRedRaw S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst k
  have hCondRev : (isRevealDhSecretsE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      (σ := PrefixExecSigmaTy S ℓ Pt)).eval
        (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = false := by
    rw [isRevealDhSecretsE2EE_eval]; exact isRevealDhSecretsQ_eq_false hneRev
  -- Step A: `simulateQ (MP.sim) Rp'` = guarded `reSampC f R_raw` at `qencSat t`
  obtain ⟨hLiftPre, hLiftPost⟩ := hndlPrefixRedGuarded_lift_pre_post
    S ℓ MP qep w hw0 b qStart qDR qInst k s ((e2eTargetGameCodecSat S ℓ Pt w).qenc t)
  -- Step B: unfold `R_rs` on `t ≠ .revealDhSecrets`
  have hRsPre : R_rs.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
      (if (hndlQEncBundle32OkE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (σ := PrefixExecSigmaTy S ℓ Pt)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true
       then (reSampC f R_raw.handlePre).eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))
       else pure (.inl (.inl (.inl (.inl ())), s))) := by
    let q0 := (e2eTargetGameCodec S ℓ Pt).qenc t
    change (if (isRevealDhSecretsE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
                (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = true
            then _
            else if (hndlQEncBundle32OkE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
                      (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = true
                 then (reSampC f R_raw.handlePre).eval (.cons s (.cons q0 .nil))
                 else pure (.inl (.inl (.inl (.inl ())), s))) = _
    have hC : (isRevealDhSecretsE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = false := hCondRev
    rw [hC]; rfl
  have hRsPost : R_rs.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) =
      (if (hndlQEncBundle32OkE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
            (σ := PrefixExecSigmaTy S ℓ Pt)).eval
          (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil)) = true
       then (reSampC f R_raw.handlePost).eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc t) .nil))
       else pure (.inl (.inl (.inl ())), s)) := by
    let q0 := (e2eTargetGameCodec S ℓ Pt).qenc t
    change (if (isRevealDhSecretsE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
                (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = true
            then _
            else if (hndlQEncBundle32OkE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
                      (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = true
                 then (reSampC f R_raw.handlePost).eval (.cons s (.cons q0 .nil))
                 else pure (.inl (.inl (.inl ())), s)) = _
    have hC : (isRevealDhSecretsE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = false := hCondRev
    rw [hC]; rfl
  rw [hLiftPre, hLiftPost, hRsPre, hRsPost]
  rcases t with (kq | cq) | ⟨i, sq⟩
  · rw [e2eTargetGameCodecSat_qenc_inl]; exact ⟨rfl, rfl⟩
  · rw [e2eTargetGameCodecSat_qenc_inl]; exact ⟨rfl, rfl⟩
  · by_cases hi : i < 2 ^ (w - 2)
    · have hSat : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) =
          (e2eTargetGameCodec S ℓ Pt).qenc (.inr ⟨i, sq⟩) := by
        rw [e2eTargetGameCodecSat_qenc_inr, Nat.min_eq_left (Nat.le_of_lt hi)]
      rw [hSat]; exact ⟨rfl, rfl⟩
    · -- `i ≥ 2 ^ (w - 2) ≥ nInst + 1`: both `min i (2 ^ (w - 2))` and `i` are out-of-bounds (`≥ s.1.2.2.2.1.length`)!
      let b_on := onlineClampedBudget b
      let nInst := min qStart (min b_on.q_total S.N_send_tot)
      let subs := prefixSubsHndl (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT b_on qStart
      have hnInstEq : min qStart (min (min b.q_on b.q_total) S.N_send_tot) = nInst := rfl
      have hInstLen : s.1.2.2.2.1.length ≤ nInst + 1 := hLen
      have hi1 : s.1.2.2.2.1.length ≤ min i (2 ^ (w - 2)) := by omega
      have hi2 : s.1.2.2.2.1.length ≤ i := by omega
      have hne1 : decide (min i (2 ^ (w - 2)) = min k nInst) = false := by
        apply decide_eq_false; have := Nat.min_le_right k nInst; omega
      have hne2 : decide (i = min k nInst) = false := by
        apply decide_eq_false; have := Nat.min_le_right k nInst; omega
      have hGetNone : ∀ {α : Type} (m idx : ℕ), m ≤ idx →
          ∀ (xs : List α),
            (xs.foldr (fun x (acc : ℕ × Option α) =>
                (acc.1 + 1, if decide (acc.1 + 1 + idx = m) = true then some x else acc.2)) (0, none)).2 = none := by
        intro α m idx hmi xs
        induction xs with
        | nil => rfl
        | cons x tl ih =>
            have hne : decide ((tl.foldr (fun x (acc : ℕ × Option α) =>
                (acc.1 + 1, if decide (acc.1 + 1 + idx = m) = true then some x else acc.2)) (0, none)).1 +
                1 + idx = m) = false := by
              apply decide_eq_false; omega
            simp only [List.foldr, hne, Bool.false_eq_true, ↓reduceIte]
            exact ih
      have hSmGe : ∀ idx, s.1.2.2.2.1.length ≤ idx →
          (reSampC f (subs.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))).eval
            (.cons (idx, smQenc sq) (.cons s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) (Sum.inr (idx, smQenc sq)) .nil))) =
            pure (((none, (none, none)), s) :
              ((_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT).prod (subs.drvTy.prod subs.sessHTy.list)).denote) := by
        intro idx hidx
        dsimp only [subs, prefixSubsHndl, prefixSubprogramsHalted,
          Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC]
        simp only [reSampC, Comp.eval, Expr.eval, Expr.v0, Expr.v1, env_get_zero,
          env_get_succ, pure_bind]
        let xIn := unliftVal (Pt := Pt)
          (t := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy S ℓ) (s.1, (idx, smQenc sq))
        let ρTop : Env [Ty.prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))),
            Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
            Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)),
            (e2eTargetGameCodec S ℓ Pt).Q] :=
          .cons (s, (idx, smQenc sq)) (.cons (idx, smQenc sq)
            (.cons s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) (Sum.inr (idx, smQenc sq)) .nil)))
        have hArgIn : (Expr.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)) :
            Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) _ _).eval ρTop =
            liftVal (Pt := Pt) (t := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy S ℓ) xIn := by
          simp only [Expr.eval, env_get_zero, ρTop]
          exact (liftVal_unliftVal (t := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy S ℓ) _).symm
        have happ := (Computational.Proofs.E2E.Dsl.CompositionHaltedReds.haltedDrStepOps (Pt := Pt)
            ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).appLiftE_eval
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE (S := S) nInst b_on.q_total b_on.q_total)
          (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero))) ρTop xIn hArgIn
        have hxLen : xIn.1.2.2.2.1.length ≤ idx := by
          dsimp only [xIn, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy]
          rw [unliftVal_prod_fst, unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd,
            unliftVal_prod_fst]
          have h := congrArg List.length
            (liftVal_unliftVal (Pt := Pt) (t := .list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ))
              s.1.2.2.2.1)
          rw [liftVal_list_length] at h; exact h.le.trans hidx
        have hx2 : xIn.2.1 = idx := by
          dsimp only [xIn, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy]
          rw [unliftVal_prod_snd, unliftVal_prod_fst]; exact unliftVal_liftVal (Pt := Pt) (t := .nat) idx
        have hPrep : (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE
            (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) nInst b_on.q_total b_on.q_total).eval (.cons xIn .nil) =
            .inl ((none, (none, none)), xIn.1) := by
          unfold Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE
          simp only [Expr.eval, Expr.v0, env_get_zero]
          split_ifs
          · rfl
          · have hNone : (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
                (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
                nInst (.fst (.snd (.snd (.snd (.fst (.var .zero))))))
                (.fst (.snd (.var .zero)))).eval (.cons xIn .nil) = none := by
              unfold Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
              simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]
              rw [hx2]
              exact hGetNone xIn.1.2.2.2.1.length idx hxLen (xIn.1.2.2.2.1.take nInst)
            rw [hNone]; rfl
        rw [hPrep] at happ; rw [happ]
        simp only [Expr.eval, Expr.v2, env_get_zero, env_get_succ]
        have hx1 : liftVal (Pt := Pt) (t := Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) xIn.1 = s.1 := by
          dsimp only [xIn, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy]
          rw [unliftVal_prod_fst, liftVal_unliftVal]
        change pure ((((none, (none, none)),
          (liftVal (Pt := Pt) (t := Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) xIn.1, s.2)) :
          ((_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT).prod (subs.drvTy.prod subs.sessHTy.list)).denote)) = _
        rw [hx1]; rfl
      rw [e2eTargetGameCodecSat_qenc_inr]
      have hB32_1 : (hndlQEncBundle32OkE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
          (σ := PrefixExecSigmaTy S ℓ Pt)).eval
          (.cons s (.cons (Sum.inr (min i (2 ^ (w - 2)), smQenc sq)) .nil)) = true := rfl
      have hB32_2 : (hndlQEncBundle32OkE2EE S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
          (σ := PrefixExecSigmaTy S ℓ Pt)).eval
          (.cons s (.cons (Sum.inr (i, smQenc sq)) .nil)) = true := rfl
      simp only [e2eTargetGameCodec, ReductionDsl.e2eGameCodec, hB32_1, hB32_2, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · change ((reSampC f (subs.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))).eval
            (.cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s (.cons _ .nil))) >>= _) =
          ((reSampC f (subs.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))).eval
            (.cons (i, smQenc sq) (.cons s (.cons _ .nil))) >>= _)
        rw [hSmGe _ hi1, hSmGe _ hi2, pure_bind, pure_bind]; rfl
      · change (if decide (min i (2 ^ (w - 2)) = min k nInst) = true then _
            else (reSampC f (subs.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))).eval
              (.cons (min i (2 ^ (w - 2)), smQenc sq) (.cons s (.cons _ .nil))) >>= _) =
          (if decide (i = min k nInst) = true then _
            else (reSampC f (subs.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))).eval
              (.cons (i, smQenc sq) (.cons s (.cons _ .nil))) >>= _)
        rw [hne1, hne2]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hSmGe _ hi1, hSmGe _ hi2, pure_bind, pure_bind]; rfl

/-- Per-session Forward-Secrecy corruption-map transition on a `BhG` query `gq` and answer `a`. -/
private def targetCorrNext {S : Setup} {ℓ : ℕ} (corr : ℕ → Bool)
    (gq : (BhG S ℓ).Domain) (a : (BhG S ℓ).Range gq) : ℕ → Bool :=
  match gq, a with
  | .inr ⟨i, .inr _⟩, some _ => Function.update corr i true
  | _, _ => corr

/-- Non-dependent Forward-Secrecy query guard: non-`corr` SM query on slot `i` requires `corr i = false`. -/
private def targetCorrOk {S : Setup} {ℓ : ℕ} (corr : ℕ → Bool) : (BhG S ℓ).Domain → Prop
  | .inr ⟨i, .inl _⟩ => corr i = false
  | _ => True

/-- Boundedness + Forward-Secrecy `TargetFsGuarded` + `nIO`-wire-fit predicate lifted to
`simulateQ (restrictAnsPred P_bh) oa`. -/
private def HndlAdvResBounded {S : Setup} {ℓ : ℕ}
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop) (nIO : ℕ) :
    (ℕ → Bool) → ℕ → OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) Bool → Prop :=
  fun corr fuel X =>
    OracleComp.construct
      (fun _ => fun _ _ => True)
      (fun q _ r => fun c f =>
        match q with
        | .inl _ => ∀ u, r u c f
        | .inr gq =>
            0 < f ∧ (BitCodec.encode gq).length ≤ nIO ∧
            targetCorrOk c gq ∧
            ∀ a, r a (targetCorrNext c gq a.1) (f - 1))
      X corr fuel

private theorem hndlAdvResBounded_mono {S : Setup} {ℓ : ℕ}
    {P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop} {nIO : ℕ}
    {X : OracleComp (unifSpec + specAnsPred (BhG S ℓ) P_bh) Bool} :
    ∀ {corr : ℕ → Bool} {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      HndlAdvResBounded P_bh nIO corr m₁ X → HndlAdvResBounded P_bh nIO corr m₂ X := by
  induction X using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; trivial
  | query_bind q mx ih =>
      intro corr m₁ m₂ hle hB
      dsimp only [HndlAdvResBounded, OracleComp.construct_query_bind] at hB ⊢
      rcases q with u | gq
      · intro v; exact ih v hle (hB v)
      · exact ⟨by have := hB.1; omega, hB.2.1, hB.2.2.1, fun a => ih a (by omega) (hB.2.2.2 a)⟩

private theorem hndlAdvResBounded_of_bounds {S : Setup} {ℓ : ℕ}
    (P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop) (nIO : ℕ)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool) :
    ∀ {corr : ℕ → Bool} {m : ℕ},
      B.IsQueryBoundP (fun q => q.isRight = true) m →
      TargetFsGuarded corr B →
      AllGameQueriesFit nIO B →
      HndlAdvResBounded P_bh nIO corr m (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B) := by
  induction B using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; trivial
  | query_bind q mx ih =>
      intro corr m hQ hFS hF
      rw [isQueryBoundP_query_bind_iff] at hQ
      rcases q with u | gq
      · simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred]
        change ∀ v, HndlAdvResBounded P_bh nIO corr m
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx v))
        exact fun v => ih v (by simpa using hQ.2 v) (hFS v) (hF v)
      · have hPos : 0 < m := hQ.1.resolve_left (by simp)
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind]
        rcases gq with gqL | ⟨i, sqL | party⟩
        · exact ⟨hPos, hF.1, trivial, fun a =>
            ih a.1 (by simpa using hQ.2 a.1) (hFS a.1) (hF.2 a.1)⟩
        · exact ⟨hPos, hF.1, hFS.1, fun a =>
            ih a.1 (by simpa using hQ.2 a.1) (hFS.2 a.1) (hF.2 a.1)⟩
        · refine ⟨hPos, hF.1, trivial, fun a => ?_⟩
          rcases a with ⟨_ | st, ha⟩
          · exact ih none (by simpa using hQ.2 none) hFS.1 (hF.2 none)
          · exact ih (some st) (by simpa using hQ.2 (some st)) (hFS.2 st) (hF.2 (some st))

private theorem hndlAdvResBounded_unpack_inl {S : Setup} {ℓ : ℕ}
    {P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop} {nIO m : ℕ}
    {corr : ℕ → Bool}
    {u : unifSpec.Domain}
    {mx : unifSpec.Range u → OracleComp (unifSpec + BhG S ℓ) Bool}
    (h : HndlAdvResBounded P_bh nIO corr m
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
        (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inl u)) >>= mx))) :
    ∀ v, HndlAdvResBounded P_bh nIO corr m
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx v)) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred] at h
  exact h

private theorem hndlAdvResBounded_unpack_inr {S : Setup} {ℓ : ℕ}
    {P_bh : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop} {nIO m : ℕ}
    {corr : ℕ → Bool}
    {gq : (BhG S ℓ).Domain}
    {mx : (BhG S ℓ).Range gq → OracleComp (unifSpec + BhG S ℓ) Bool}
    (h : HndlAdvResBounded P_bh nIO corr m
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh)
        (liftM (OracleSpec.query (spec := unifSpec + BhG S ℓ) (.inr gq)) >>= mx))) :
    0 < m ∧ (BitCodec.encode gq).length ≤ nIO ∧
    targetCorrOk corr gq ∧
    ∀ a : { r : (BhG S ℓ).Range gq // P_bh gq r },
      HndlAdvResBounded P_bh nIO (targetCorrNext corr gq a.1) (m - 1)
        (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1)) := by
  simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
    map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind] at h
  exact h

private theorem mem_support_of_mem_support_simulateQ {ι₁ ι₂ : Type}
    {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂} {α : Type}
    (impl : QueryImpl W₁ (OracleComp W₂)) (c : OracleComp W₁ α) {y : α}
    (hy : y ∈ support (simulateQ impl c)) : y ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa using hy
  | query_bind q mx ih =>
      rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hy
      obtain ⟨r, _, hmr⟩ := hy
      change y ∈ support (liftM (OracleSpec.query q) >>= mx)
      rw [mem_support_bind_iff]
      exact ⟨r, by simp, ih r hmr⟩

private theorem coup_strengthen_left {ι : Type} {W : OracleSpec ι} {α β : Type}
    {R : α → β → Prop} {P : α → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y))
    (hP : ∀ a ∈ support x, P a) :
    Coup (fun a b => P a ∧ R a b) (OptionT.lift x) (OptionT.lift y) := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := h
  refine ⟨J, hJ1, hJ2, fun p hp => ⟨hP p.1 ?_, hJR p hp⟩⟩
  have h1 : Option.map Prod.fst <$> J.run = some <$> x := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ1
  have hmem : some p.1 ∈ support (some <$> x) := by
    rw [← h1, support_map]; exact Set.mem_image_of_mem _ hp
  rw [support_map, Set.mem_image] at hmem
  rcases hmem with ⟨a, ha, hEq⟩
  cases hEq; exact ha

private theorem coup_strengthen_right {ι : Type} {W : OracleSpec ι} {α β : Type}
    {R : α → β → Prop} {Q : β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y))
    (hQ : ∀ b ∈ support y, Q b) :
    Coup (fun a b => R a b ∧ Q b) (OptionT.lift x) (OptionT.lift y) := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := h
  refine ⟨J, hJ1, hJ2, fun p hp => ⟨hJR p hp, hQ p.2 ?_⟩⟩
  have h2 : Option.map Prod.snd <$> J.run = some <$> y := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ2
  have hmem : some p.2 ∈ support (some <$> y) := by
    rw [← h2, support_map]; exact Set.mem_image_of_mem _ hp
  rw [support_map, Set.mem_image] at hmem
  rcases hmem with ⟨b, hb, hEq⟩
  cases hEq; exact hb

private theorem exists_right_of_coup_lift {ι : Type} {W : OracleSpec ι}
    {α β : Type} {R : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (h : Coup R (OptionT.lift x) (OptionT.lift y)) {a : α} (ha : a ∈ support x) :
    ∃ b ∈ support y, R a b :=
  exists_left_of_coup_lift (coup_symm h) ha

private theorem support_wireEval_mprimSessHonestBoth_loc {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    let hw0 := hwPos hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    let impl := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
    AnswersIn impl qcs.A ∧
    ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec (prefixLiftIface ℓ Pt MP w hw0)) α)
      (v : α), v ∈ support (simulateQ impl oa) →
      v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A oa ∧
      v ∈ support (simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ e.impl) oa) := by
  intro hw0 qcs e impl
  have hHonA : ∀ g z a, MPrimSessHonestBoth ℓ (e.toQ ⟨g, z⟩) a → qcs.A g z (e.ansBack ⟨g, z⟩ a) :=
    fun g z a ha => qcs.honest_to_A_sessionIO hw0 g z a (mprimSessHonestBoth_imp_honest _ _ ha)
  have hAnsIn : AnswersIn impl qcs.A := by
    intro g z y hy
    dsimp only [impl] at hy
    rw [QueryImpl.apply_compose,
      Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inr, simulateQ_map] at hy
    have hQ : simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ))
        (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inr (e.toQ ⟨g, z⟩))) =
        restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) (.inr (e.toQ ⟨g, z⟩)) := by
      simp [OracleSpec.query]
    rw [hQ] at hy
    simp only [restrictAnsPred, Functor.map_map, support_map, Set.mem_image] at hy
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
    exact hHonA g z a ha
  refine ⟨hAnsIn, fun oa v hv => ⟨gsupp_of_simulateQ impl qcs.A hAnsIn oa hv, ?_⟩⟩
  revert v hv
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro v hv; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
      subst hv; simp
  | query_bind q mx ih =>
      intro v hv
      rcases q with u | q'
      · have hSim1 : simulateQ impl (liftM (OracleSpec.query (Sum.inl u)) >>= mx) =
            impl (Sum.inl u) >>= fun r => simulateQ impl (mx r) := by simp [OracleSpec.query]
        have hSim2 : simulateQ (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl)
              (liftM (OracleSpec.query (Sum.inl u)) >>= mx) =
            (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl) (Sum.inl u) >>=
              fun r => simulateQ (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl) (mx r) := by
          simp [OracleSpec.query]
        rw [hSim1, mem_support_bind_iff] at hv; rw [hSim2, mem_support_bind_iff]
        obtain ⟨r, _, hr⟩ := hv
        refine ⟨r, ?_, ih r v hr⟩
        rw [QueryImpl.apply_compose, Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inl]
        have hQ : simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inl u)) =
            restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) (.inl u) := by
          simp [OracleSpec.query]
        rw [hQ]; simp [restrictHonest]
      · have hSim1 : simulateQ impl (liftM (OracleSpec.query (Sum.inr q')) >>= mx) =
            impl (Sum.inr q') >>= fun r => simulateQ impl (mx r) := by simp [OracleSpec.query]
        have hSim2 : simulateQ (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl)
              (liftM (OracleSpec.query (Sum.inr q')) >>= mx) =
            (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl) (Sum.inr q') >>=
              fun r => simulateQ (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl) (mx r) := by
          simp [OracleSpec.query]
        rw [hSim1, mem_support_bind_iff] at hv; rw [hSim2, mem_support_bind_iff]
        obtain ⟨y, hy, hv'⟩ := hv
        dsimp only [impl] at hy
        rw [QueryImpl.apply_compose,
          Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inr, simulateQ_map] at hy
        have hQ1 : simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ))
            (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inr (e.toQ q'))) =
            restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) (.inr (e.toQ q')) := by
          simp [OracleSpec.query]
        rw [hQ1] at hy
        simp only [restrictAnsPred, Functor.map_map, support_map, Set.mem_image] at hy
        obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
        refine ⟨e.ansBack q' a, ?_, ih _ v hv'⟩
        rw [QueryImpl.apply_compose,
          Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inr, simulateQ_map]
        have hQ2 : simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inr (e.toQ q'))) =
            restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) (.inr (e.toQ q')) := by
          simp [OracleSpec.query]
        rw [hQ2]
        simp only [restrictHonest, Functor.map_map, support_map, Set.mem_image]
        exact ⟨⟨a, mprimSessHonestBoth_imp_honest _ _ ha⟩, by simp, rfl⟩

private theorem support_evalRAMPhase_of_phaseOKG_loc {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t}
    {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hPhase : Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      p fuel snap bs cm ρ m Rel) :
    let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w (hwPos hWin))
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p fuel snap bs)),
      ∃ v,
        v ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
          (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A (wireEval cm ρ) ∧
        v ∈ support (simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ e.impl)
          (wireEval cm ρ)) ∧
        Rel pr (m v) := by
  intro e pr hpr
  obtain ⟨hAnsIn, hSuppSub⟩ := support_wireEval_mprimSessHonestBoth_loc (qep := qep) (n := n) (MP := MP)
    hWin hLaw hPtW hP hSpqr
  let impl := restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
  have hCoup := phaseOKG_coup w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) _ p fuel snap bs cm ρ m Rel
    hPhase impl hAnsIn
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hCoup
  have hpr' : pr ∈ support (simulateQ impl
      (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w (hwPos hWin))) w RAMMacros.none p fuel snap bs)) := by
    rw [evalRAMPhase_transport e] at hpr
    simpa [impl, QueryImpl.simulateQ_compose] using hpr
  obtain ⟨mv, hmv, hRel⟩ := exists_right_of_coup_lift hCoup hpr'
  rw [simulateQ_map, support_map] at hmv
  obtain ⟨v, hv, rfl⟩ := hmv
  obtain ⟨hG, hH⟩ := hSuppSub (wireEval cm ρ) v hv
  exact ⟨v, hG, hH, hRel⟩

private theorem support_evalRAMPhase_of_phaseOKG_and_pred_loc {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t}
    {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    {Q : t.denote → Prop}
    (hPhase : Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      p fuel snap bs cm ρ m Rel)
    (hAll : ∀ z ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A (wireEval cm ρ), Q z) :
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p fuel snap bs)),
      ∃ v, Q v ∧ Rel pr (m v) := by
  intro pr hpr
  obtain ⟨v, hvG, _, hRel⟩ := support_evalRAMPhase_of_phaseOKG_loc hWin hLaw hPtW hP hSpqr hPhase pr hpr
  exact ⟨v, hAll v hvG, hRel⟩

/-- Single-query evaluation of `trackCorrFlag` on a `SessGA.corr` query. -/
private theorem trackCorrFlag_query_corr {Pt : Type} {ℓ : ℕ}
    {P_ans : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    (initCorr : Bool) (party : _root_.CryptoGames.Party) :
    trackCorrFlag (P := P_ans) initCorr
      (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans)
        (.inr (.inr (.inr party))))) =
    (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans)
        (.inr (.inr (.inr party)))) >>= fun a => pure (a, if a.val.isSome then true else initCorr)) := by
  unfold trackCorrFlag
  rw [simulateQ_spec_query]
  dsimp only [trackCorrFlagStep]
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  refine bind_congr fun a => ?_
  by_cases ha : a.val.isSome
  · simp only [ha, ↓reduceIte, set, StateT.run_bind, StateT.run_pure]
    change (fun p => (a, p.2)) <$> (pure ((), true) : OracleComp _ _) = pure (a, true)
    exact map_pure _ _
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]

/-- Projecting the first component of `trackCorrFlag` recovers the original computation identically. -/
private theorem fst_map_trackCorrFlag {Pt : Type} {ℓ : ℕ}
    {P_ans : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} :
    ∀ {initCorr : Bool}
      (oa : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) α),
      Prod.fst <$> trackCorrFlag (P := P_ans) initCorr oa = oa := by
  intro initCorr oa
  induction oa using OracleComp.inductionOn generalizing initCorr with
  | pure a => simp [trackCorrFlag_pure]
  | query_bind q mx ih =>
      rw [trackCorrFlag_bind, map_bind]
      rcases q with u | (mp | (sq | party))
      · change ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inl u)) >>=
            fun a => pure (a, initCorr)) >>= fun p => Prod.fst <$> trackCorrFlag (P := P_ans) p.2 (mx p.1)) = _
        simp only [bind_assoc, pure_bind]
        exact bind_congr fun a => ih a
      · change ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inr (.inl mp))) >>=
            fun a => pure (a, initCorr)) >>= fun p => Prod.fst <$> trackCorrFlag (P := P_ans) p.2 (mx p.1)) = _
        simp only [bind_assoc, pure_bind]
        exact bind_congr fun a => ih a
      · change ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inr (.inr (.inl sq)))) >>=
            fun a => pure (a, initCorr)) >>= fun p => Prod.fst <$> trackCorrFlag (P := P_ans) p.2 (mx p.1)) = _
        simp only [bind_assoc, pure_bind]
        exact bind_congr fun a => ih a
      · rw [trackCorrFlag_query_corr, bind_assoc]
        simp only [pure_bind]
        exact bind_congr fun a => ih a

/-- Transport `Coup` on `OptionT.lift` across `trackCorrFlag` (preserving equality of the tracked
corruption bit on coupled runs). -/
private theorem coup_trackCorrFlag {Pt : Type} {ℓ : ℕ}
    {P_ans : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α β : Type} {Rel : α → β → Prop}
    {x : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) α}
    {y : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) β}
    (initCorr : Bool)
    (h : Coup Rel (OptionT.lift x) (OptionT.lift y)) :
    Coup (fun p q => Rel p.1 q.1 ∧ p.2 = q.2)
      (OptionT.lift (trackCorrFlag (P := P_ans) initCorr x))
      (OptionT.lift (trackCorrFlag (P := P_ans) initCorr y)) := by
  obtain ⟨J, hJ1, hJ2, hJR⟩ := h
  have h1 : Option.map Prod.fst <$> J.run = Option.some <$> x := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ1
  have h2 : Option.map Prod.snd <$> J.run = Option.some <$> y := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ2
  let mkJ : Option (α × β) × Bool → Option ((α × Bool) × (β × Bool)) :=
    fun pb => pb.1.map (fun ab => ((ab.1, pb.2), (ab.2, pb.2)))
  refine ⟨OptionT.mk (mkJ <$> trackCorrFlag (P := P_ans) initCorr J.run), ?_, ?_, ?_⟩
  · apply OptionT.ext
    simp only [OptionT.run_map, OptionT.run_lift, OptionT.run_mk, Functor.map_map]
    rw [show (trackCorrFlag (P := P_ans) initCorr x >>= fun a => pure (some a)) =
        Option.some <$> trackCorrFlag (P := P_ans) initCorr x by rw [map_eq_bind_pure_comp]; rfl]
    change (Option.map Prod.fst ∘ mkJ) <$> trackCorrFlag (P := P_ans) initCorr J.run =
      Option.some <$> trackCorrFlag (P := P_ans) initCorr x
    have hL : (Option.map Prod.fst ∘ mkJ) =
        (fun p : Option α × Bool => p.1.map (fun a => (a, p.2))) ∘ Prod.map (Option.map Prod.fst) id := by
      funext ⟨o, b⟩; cases o <;> rfl
    have hMap : ((fun p : Option α × Bool => p.1.map (fun a => (a, p.2))) ∘
        Prod.map (Option.map Prod.fst) id) <$> trackCorrFlag (P := P_ans) initCorr J.run =
        (fun p : Option α × Bool => p.1.map (fun a => (a, p.2))) <$>
          (Prod.map (Option.map Prod.fst) id <$> trackCorrFlag (P := P_ans) initCorr J.run) := by
      simp only [Functor.map_map]; rfl
    rw [hL, hMap, ← trackCorrFlag_map, h1, trackCorrFlag_map, Functor.map_map]
    rfl
  · apply OptionT.ext
    simp only [OptionT.run_map, OptionT.run_lift, OptionT.run_mk, Functor.map_map]
    rw [show (trackCorrFlag (P := P_ans) initCorr y >>= fun a => pure (some a)) =
        Option.some <$> trackCorrFlag (P := P_ans) initCorr y by rw [map_eq_bind_pure_comp]; rfl]
    change (Option.map Prod.snd ∘ mkJ) <$> trackCorrFlag (P := P_ans) initCorr J.run =
      Option.some <$> trackCorrFlag (P := P_ans) initCorr y
    have hR : (Option.map Prod.snd ∘ mkJ) =
        (fun p : Option β × Bool => p.1.map (fun b => (b, p.2))) ∘ Prod.map (Option.map Prod.snd) id := by
      funext ⟨o, b⟩; cases o <;> rfl
    have hMap : ((fun p : Option β × Bool => p.1.map (fun b => (b, p.2))) ∘
        Prod.map (Option.map Prod.snd) id) <$> trackCorrFlag (P := P_ans) initCorr J.run =
        (fun p : Option β × Bool => p.1.map (fun b => (b, p.2))) <$>
          (Prod.map (Option.map Prod.snd) id <$> trackCorrFlag (P := P_ans) initCorr J.run) := by
      simp only [Functor.map_map]; rfl
    rw [hR, hMap, ← trackCorrFlag_map, h2, trackCorrFlag_map, Functor.map_map]
    rfl
  · intro p hp
    simp only [OptionT.run_mk, support_map, Set.mem_image] at hp
    obtain ⟨⟨o, c⟩, hoc, hEq⟩ := hp
    cases o with
    | none => cases hEq
    | some ab =>
        simp only [mkJ, Option.map_some, Option.some.injEq] at hEq
        subst hEq
        exact ⟨hJR ab (fst_mem_support_of_mem_support_trackCorrFlag hoc), rfl⟩

/-- Transfer `IsQueryBoundP` syntactically across any `Coup` on `OptionT.lift`. -/
private theorem isQueryBoundP_of_coup_lift_loc {ι : Type} {W : OracleSpec ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    {P : ι → Prop} [DecidablePred P] {q : ℕ}
    (hC : Coup Rel (OptionT.lift x) (OptionT.lift y)) :
    x.IsQueryBoundP P q ↔ y.IsQueryBoundP P q := by
  obtain ⟨J, hJ1, hJ2, _⟩ := hC
  have h1 : Option.map Prod.fst <$> J.run = Option.some <$> x := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ1
  have h2 : Option.map Prod.snd <$> J.run = Option.some <$> y := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ2
  rw [← OracleComp.isQueryBoundP_map_iff x Option.some q, ← h1,
    OracleComp.isQueryBoundP_map_iff J.run (Option.map Prod.fst) q,
    ← OracleComp.isQueryBoundP_map_iff J.run (Option.map Prod.snd) q, h2,
    OracleComp.isQueryBoundP_map_iff y Option.some q]

/-- Domain predicate selecting `SessGA.corr` queries in `unifSpec + specAnsPred (MPrimGA + SessGA) P`. -/
private def isCorrSessDomain {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop} :
    (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P).Domain → Prop
  | .inr (.inr (.inr _)) => True
  | _ => False

private instance {Pt : Type} {ℓ : ℕ}
    {P : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop} :
    DecidablePred (isCorrSessDomain (Pt := Pt) (ℓ := ℓ) (P := P)) := fun q =>
  match q with
  | .inr (.inr (.inr _)) => isTrue trivial
  | .inr (.inr (.inl _)) => isFalse id
  | .inr (.inl _) => isFalse id
  | .inl _ => isFalse id

/-- Lift any query bound on `unifSpec + (MPrimGA + SessGA)` through `simulateQ (restrictAnsPred P_ans)`. -/
private theorem isQueryBoundP_simulateQ_restrictAnsPred_gen {Pt : Type} {ℓ : ℕ}
    {P_ans : ∀ q : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    (P_raw : (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain → Prop) [DecidablePred P_raw]
    (P_res : (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans).Domain → Prop) [DecidablePred P_res]
    (hInl : ∀ u, P_res (.inl u) ↔ P_raw (.inl u))
    (hInr : ∀ q, P_res (.inr q) ↔ P_raw (.inr q))
    {α : Type} {X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α} {n : ℕ}
    (hX : X.IsQueryBoundP P_raw n) :
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_ans) X).IsQueryBoundP P_res n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind q mx ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      have hq := (isQueryBoundP_query_bind_iff P_raw q mx n).mp hX
      rcases q with u | gq
      · change (liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inl u)) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP P_res n
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨by rcases hq.1 with h | h; exact Or.inl ((hInl u).not.mpr h); exact Or.inr h, fun r => ?_⟩
        by_cases hp : P_raw (.inl u)
        · have hp' : P_res (.inl u) := (hInl u).mpr hp
          simpa [hp, hp'] using ih r (by simpa [hp] using hq.2 r)
        · have hp' : ¬ P_res (.inl u) := (hInl u).not.mpr hp
          simpa [hp, hp'] using ih r (by simpa [hp] using hq.2 r)
      · change ((Subtype.val <$> liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inr gq))) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP P_res n
        rw [bind_map_left, isQueryBoundP_query_bind_iff]
        refine ⟨by rcases hq.1 with h | h; exact Or.inl ((hInr gq).not.mpr h); exact Or.inr h, fun r => ?_⟩
        by_cases hp : P_raw (.inr gq)
        · have hp' : P_res (.inr gq) := (hInr gq).mpr hp
          simpa [hp, hp'] using ih r.1 (by simpa [hp] using hq.2 r.1)
        · have hp' : ¬ P_res (.inr gq) := (hInr gq).not.mpr hp
          simpa [hp, hp'] using ih r.1 (by simpa [hp] using hq.2 r.1)

/-- If `oa` issues zero `SessGA.corr` queries, `trackCorrFlag initCorr oa` never changes `initCorr`. -/
private theorem trackCorrFlag_eq_init_of_noCorr {Pt : Type} {ℓ : ℕ}
    {P_ans : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} (initCorr : Bool)
    {oa : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) α}
    (hNoCr : oa.IsQueryBoundP (isCorrSessDomain (Pt := Pt) (ℓ := ℓ) (P := P_ans)) 0) :
    trackCorrFlag (P := P_ans) initCorr oa = (fun a => (a, initCorr)) <$> oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [trackCorrFlag_pure]
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hNoCr
      rw [trackCorrFlag_bind, map_bind]
      rcases q with u | (mp | (sq | party))
      · change ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inl u)) >>=
            fun a => pure (a, initCorr)) >>= fun p => trackCorrFlag (P := P_ans) p.2 (mx p.1)) = _
        simp only [bind_assoc, pure_bind]
        exact bind_congr fun a => ih a (by simpa [isCorrSessDomain] using hNoCr.2 a)
      · change ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inr (.inl mp))) >>=
            fun a => pure (a, initCorr)) >>= fun p => trackCorrFlag (P := P_ans) p.2 (mx p.1)) = _
        simp only [bind_assoc, pure_bind]
        exact bind_congr fun a => ih a (by simpa [isCorrSessDomain] using hNoCr.2 a)
      · change ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred _ P_ans) (.inr (.inr (.inl sq)))) >>=
            fun a => pure (a, initCorr)) >>= fun p => trackCorrFlag (P := P_ans) p.2 (mx p.1)) = _
        simp only [bind_assoc, pure_bind]
        exact bind_congr fun a => ih a (by simpa [isCorrSessDomain] using hNoCr.2 a)
      · exfalso
        rcases hNoCr.1 with h | h
        · exact h trivial
        · omega

private theorem qFree_of_isPure_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {ιW : Type} (W : OracleSpec ιW) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (KO ℓ MP) Γ t),
      ExprOps IsPureE2EOp e → qFree (modelRawTbl ℓ Pt W MP) e = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
      intro h
      rcases o with (opPure | _) | _
      · dsimp only [qFree, modelRawTbl, e2eRawTbl]; exact iha h.2
      all_goals exact nomatch h.1
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2]; rfl
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; dsimp only [qFree]; rw [iha h.1, ihb h.2.1, ihc h.2.2]; rfl

private theorem exprOps_renExpr_loc {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {P : O.Op → Prop} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ {u}, _root_.ReductionDsl.Var Γ₁ u → _root_.ReductionDsl.Var Γ₂ u) (e : Expr O Γ₁ t) :
    ExprOps P (renExpr f e) ↔ ExprOps P e := by
  induction e generalizing Γ₂ with
  | var _ | unit | bool _ | nat _ | none | nil => exact Iff.rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih f
  | op _ _ ih => exact and_congr Iff.rfl (ih f)
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 => exact and_congr (ih1 f) (ih2 f)
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
      exact and_congr (ih1 f) (ih2 _)
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 f))
  | caseOpt _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))
  | caseSum _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 _) (ih3 _))
  | foldrB _ _ _ _ ih1 ih2 ih3 => exact and_congr (ih1 f) (and_congr (ih2 f) (ih3 _))

private def inlB_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt} :
    (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op → Bool
  | .inl _ => true
  | .inr _ => false

private theorem isInl_of_inlB_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (h : exprOpsB (inlB_loc (MP := MP)) e = true) : ExprOps IsInlE2EOp e :=
  ExprOps.mono (fun o ho => by rcases o with o | o <;> simp_all [inlB_loc, IsInlE2EOp]) e
    (exprOps_of_exprOpsB _ e h)

private theorem isInl_prepLocalSmE2EE_loc {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (nInst q1 q2 : ℕ) :
    ExprOps IsInlE2EOp
      (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE
        (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) nInst q1 q2) :=
  isInl_of_inlB_loc _ rfl

private theorem isPure_appLiftE_loc {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {a b' : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b')
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (hf : ExprOps IsInlE2EOp f) (ha : ExprOps IsPureE2EOp argE) :
    ExprOps IsPureE2EOp ((stOps ℓ MP).appLiftE f argE) :=
  ⟨ha, (exprOps_renExpr_loc _ _).2 (isPure_liftE2E _ hf)⟩

private theorem exprOps_isInl_hdrEqE_loc {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (h1 h2 : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _)
    (hh1 : ExprOps IsInlE2EOp h1) (hh2 : ExprOps IsInlE2EOp h2) :
    ExprOps IsInlE2EOp
      (Computational.Proofs.E2E.Dsl.StartAndExtSmAux.hdrEqE h1 h2) := by
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSmAux.hdrEqE
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.optPu32EqE
  simp [Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrIkA,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrEkA,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrSpkId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrOpkId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrPqId,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.hdrKemCt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    ExprOps, IsInlE2EOp, hh1, hh2]

private theorem exprOps_isInl_filterSmQueryE_loc {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (dE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _)
    (imE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (hd : ExprOps IsInlE2EOp dE) (him : ExprOps IsInlE2EOp imE) (hsq : ExprOps IsInlE2EOp sqE) :
    ExprOps IsInlE2EOp
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt) dE imE sqE) := by
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE
    Computational.Proofs.E2E.Dsl.StartAndExtSm.filterDeliverE
    Computational.Proofs.E2E.Dsl.StartAndExtSm.filterInjectE
  simp [Computational.Proofs.E2E.Dsl.StartAndExtSm.mkDeliverSmQE,
    Computational.Proofs.E2E.Dsl.StartAndExtSm.mkInjectSmQE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.imBobAccepted,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miSid,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.miHdr,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhInitRegIdE,
    Computational.Proofs.E2E.Dsl.StartAndExtSmAux.bhDrvSessionInitPrinE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.isSomeE,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.TablesHonest.e2ePureOp, ExprOps, IsInlE2EOp, hd, him, hsq]
  exact ⟨exprOps_isInl_hdrEqE_loc _ _ trivial trivial, exprOps_isInl_hdrEqE_loc _ _ trivial trivial⟩

/-- On any non-`corr` SM query, `filterSmQueryE` NEVER outputs `some (.inr (.inr (.inr (.inr _))))`. -/
private theorem filterSmQueryE_eval_nonCorr {S : Setup} {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (dE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _)
    (imE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ _)
    (sqE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ
      CryptoVerification.E2E.Costed.smQT)
    (ρ : Env Γ)
    (sqL : (((_root_.CryptoGames.Party × Plain ℓ × Option (BitVec 512) ⊕
      _root_.CryptoGames.Party × Plain ℓ × Plain ℓ × Option (BitVec 512)) ⊕
      _root_.CryptoGames.Party × Bytes) ⊕ _root_.CryptoGames.Party × Bytes))
    (hsq : sqE.eval ρ = CryptoVerification.E2E.Costed.smQenc (St := GhostState Bytes) (.inl sqL)) :
    ∀ b : Bool,
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt)
        dE imE sqE).eval ρ ≠ some (.inr (.inr (.inr (.inr b)))) := by
  intro b
  unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE
  dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, Expr.eval, env_get_zero, env_get_succ]
  rw [hsq]
  rcases sqL with ((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩
  · simp [CryptoVerification.E2E.Costed.smQenc]
  · simp [CryptoVerification.E2E.Costed.smQenc]
  · simp only [CryptoVerification.E2E.Costed.smQenc]
    unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.filterDeliverE
      Computational.Proofs.E2E.Dsl.StartAndExtSm.mkDeliverSmQE
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.optMapE
    dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, Expr.eval, env_get_zero, env_get_succ]
    intro hEq
    repeat (first | simp at hEq | split at hEq)
  · simp only [CryptoVerification.E2E.Costed.smQenc]
    unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.filterInjectE
      Computational.Proofs.E2E.Dsl.StartAndExtSm.mkInjectSmQE
    dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseOpt,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
      Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, Expr.eval, env_get_zero, env_get_succ]
    intro hEq
    repeat (first | simp at hEq | split at hEq)

/-- Zero-`SessG`-query bound for any `lowerPrefixOpC c` whose source `c` has `queries (fun _ => 1) 0 = 0`. -/
private theorem lowerPrefixOpC_noSessQ_of_queries_zero {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (ρ : Env Γ) (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    ((lowerPrefixOpC ℓ Pt MP w hw0 c).eval ρ).IsQueryBoundP
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) 0 := by
  let I := e2eSessionTargetIfaceR ℓ Pt w hw0
  let cR := reSampC (e2eSessionReSampFn ℓ Pt w hw0) c
  let P : ℕ ⊕ ((_root_.SignalPqxdh.PrimQuery ⊕ _root_.SessionPrim.SessPrimQuery ℓ Pt) ⊕
      (SessG ℓ).Domain) → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  have hU0 : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P ((modelE ℓ Pt (SessG ℓ)).emb i)) 0 := by
    intro n
    have h0 := fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0 n
    refine IsQueryBoundP.of_imp (fun i hi => ?_) h0
    rcases i with _ | _ <;> simp [P, modelE, Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid,
      modelCls, wQ] at hi ⊢
  have hU : ∀ n, ((withOpQ I (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).fwdU n).IsQueryBoundP P 0 :=
    fwdU_withOpQ_isQueryBoundP_zero P hU0
  have hwTag : ∀ g z, P ((withOpQ I (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).enc g z) →
      1 ≤ wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (fun _ => 1) g := by
    rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
      have hf := (htbl o io hio).2 z
      simp only [withOpQ, hio, Option.get_some, P] at hp
      rw [hf] at hp; cases hp
    · cases hs
    · simp [wOrig]
  have hBnd := Comp.queryBound_eval P
    (wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1))
    (fun _ => 0) hwTag hU
    (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) cR) ρ
  refine hBnd.mono ?_
  have h1 := liftC_queries_wOrig (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I) (fun _ => 1) cR
  have h2 : cR.queries (I := I) (fun _ => 1) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) :=
    queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c
  omega

/-- Every `liftE` makes zero `SessG` queries (since `liftE = lowerPrefixOpC (.ret e)`). -/
private theorem liftE_noSessQ {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) (ρ : Env Γ) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    ((liftE I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) e).eval ρ).IsQueryBoundP
      (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) 0 :=
  lowerPrefixOpC_noSessQ_of_queries_zero MP hw0 (.ret e) ρ rfl

/-- On `.pair a b` with `qFree tbl a = true`, every output `p` in the support of `(liftE (.pair a b)).eval ρ`
has `p.1 = a.eval ρ`. -/
private theorem liftE_pair_fst_of_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e1 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ a)
    (e2 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b)
    (hq1 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e1 = true) (ρ : Env Γ) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    ∀ p ∈ support ((liftE I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (.pair e1 e2)).eval ρ),
      p.1 = e1.eval ρ := by
  intro I p hp
  dsimp only [liftE, Computational.Proofs.ReductionDsl.OpQuery.guardQ] at hp
  split_ifs at hp with hq
  · simp only [Comp.eval, Expr.eval, support_pure, Set.mem_singleton_iff] at hp
    subst hp; rfl
  · rw [liftE_eq_ret_of_qFree _ _ _ _ e1 hq1] at hp
    simp only [Comp.eval, Expr.eval, pure_bind, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hp
    obtain ⟨y, _, rfl⟩ := hp
    rfl

/-- Lift `lowerPrefixOpC (.ite b c d)` across any property `Φ` closed under left-binding
zero-`SessG`-query computations (no `qFree` hypothesis needed on `b`!). -/
private theorem lowerPrefixOpC_ite_closed {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {P_ans : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (Φ : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) t.denote → Prop)
    (hBind0 : ∀ {α : Type} (m₀ : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) α)
      (k : α → OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) t.denote),
      m₀.IsQueryBoundP isSessDomain 0 → (∀ x, Φ (k x)) → Φ (m₀ >>= k))
    (b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (c d : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (ρ : Env Γ)
    (hc : Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 c).eval ρ)))
    (hd : Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 d).eval ρ))) :
    Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 (.ite b c d)).eval ρ)) := by
  dsimp only [lowerPrefixOpC, reSampC, liftC]
  split_ifs with hq
  · dsimp only [Comp.eval]
    split_ifs <;> [exact hc; exact hd]
  · simp only [Comp.eval, simulateQ_bind]
    refine hBind0 _ _ ?_ fun bv => ?_
    · exact isQueryBoundP_simulateQ_restrictAnsPred_gen
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) isSessDomain
        (fun _ => by simp [isSessDomain, modelCls])
        (fun q => by rcases q with _ | _ <;> simp [isSessDomain, modelCls])
        (liftE_noSessQ MP hw0 b ρ)
    · cases bv
      · change Φ (simulateQ (restrictAnsPred P_ans)
          ((Comp.wk1 (lowerPrefixOpC ℓ Pt MP w hw0 d)).eval (.cons (t := .bool) false ρ)))
        have hR := Comp.renameM_eval (ξ := fun ⦃_⦄ v => v.succ) (lowerPrefixOpC ℓ Pt MP w hw0 d)
          (ρ₁ := ρ) (ρ₂ := .cons (t := .bool) false ρ) (fun ⦃_⦄ _ => rfl)
        rw [Comp.wk1, hR]; exact hd
      · change Φ (simulateQ (restrictAnsPred P_ans)
          ((Comp.wk1 (lowerPrefixOpC ℓ Pt MP w hw0 c)).eval (.cons (t := .bool) true ρ)))
        have hR := Comp.renameM_eval (ξ := fun ⦃_⦄ v => v.succ) (lowerPrefixOpC ℓ Pt MP w hw0 c)
          (ρ₁ := ρ) (ρ₂ := .cons (t := .bool) true ρ) (fun ⦃_⦄ _ => rfl)
        rw [Comp.wk1, hR]; exact hc

/-- Lift `lowerPrefixOpC (.caseOpt e n s)` across any property `Φ` closed under left-binding
zero-`SessG`-query computations (no `qFree` hypothesis needed on `e`!). -/
private theorem lowerPrefixOpC_caseOpt_closed {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {P_ans : (q : (MPrimGA ℓ Pt + SessGA ℓ).Domain) → (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (Φ : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) t.denote → Prop)
    (hBind0 : ∀ {β : Type} (m₀ : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) β)
      (k : β → OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) t.denote),
      m₀.IsQueryBoundP isSessDomain 0 → (∀ x, Φ (k x)) → Φ (m₀ >>= k))
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (a :: Γ) t)
    (ρ : Env Γ)
    (hn : Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 n).eval ρ)))
    (hs : ∀ x : a.denote,
      Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 s).eval (.cons x ρ)))) :
    Φ (simulateQ (restrictAnsPred P_ans) ((lowerPrefixOpC ℓ Pt MP w hw0 (.caseOpt e n s)).eval ρ)) := by
  dsimp only [lowerPrefixOpC, reSampC, liftC]
  split_ifs with hq
  · dsimp only [Comp.eval]
    cases e.eval ρ with
    | none => exact hn
    | some x => exact hs x
  · simp only [Comp.eval, simulateQ_bind]
    refine hBind0 _ _ ?_ fun ov => ?_
    · exact isQueryBoundP_simulateQ_restrictAnsPred_gen
        (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) isSessDomain
        (fun _ => by simp [isSessDomain, modelCls])
        (fun q => by rcases q with _ | _ <;> simp [isSessDomain, modelCls])
        (liftE_noSessQ MP hw0 e ρ)
    · cases ov with
      | none =>
          change Φ (simulateQ (restrictAnsPred P_ans)
            ((Comp.wk1 (lowerPrefixOpC ℓ Pt MP w hw0 n)).eval (.cons (t := .opt a) none ρ)))
          have hR := Comp.renameM_eval (ξ := fun ⦃_⦄ v => v.succ) (lowerPrefixOpC ℓ Pt MP w hw0 n)
            (ρ₁ := ρ) (ρ₂ := .cons (t := .opt a) none ρ) (fun ⦃_⦄ _ => rfl)
          rw [Comp.wk1, hR]; exact hn
      | some x =>
          change Φ (simulateQ (restrictAnsPred P_ans)
            ((Comp.renameM (ReductionDsl.liftRen fun ⦃_⦄ v => v.succ)
              (lowerPrefixOpC ℓ Pt MP w hw0 s)).eval (.cons x (.cons (t := .opt a) (some x) ρ))))
          rw [Comp.renameM_eval (ρ₁ := .cons x ρ) _ (fun ⦃_⦄ v => by cases v <;> rfl)]
          exact hs x

/-- Polymorphic helper over opaque `R_orig`: strips `guardPurePrefixRed2`, `compUnInl`, and
`Comp.inlR` on `handlePost.eval` without unfolding `redsHalted`! -/
private theorem guardPurePrefixRed2_handlePost_eval_lower {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (s₀ : R_orig.σ.denote) (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) :
    let R_sat : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIfaceR ℓ Pt w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
        .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
      withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
    (guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP R_sat)).handlePost.eval
        (.cons s₀ (.cons qv .nil)) =
      if (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
      then (lowerPrefixOpC ℓ Pt MP w hw0 R_orig.handlePost).eval (.cons s₀ (.cons qv .nil))
      else (pure (((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)) :
        OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ))
          ((e2eTargetGameCodecSat S ℓ Pt w).R.prod R_orig.σ).denote) := by
  intro R_sat
  let Rp := liftPureRed2 (W := SessG ℓ) MP R_sat
  by_cases hg : (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
  · change (if (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
        then Rp.handlePost.eval (.cons s₀ (.cons qv .nil))
        else pure (((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀))) = _
    simp only [hg, ↓reduceIte]
    exact ((compUnInl_eval _ _ _).trans (compUnInl_eval _ _ _)).trans
      (Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ)) _ _)
  · change (if (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
        then Rp.handlePost.eval (.cons s₀ (.cons qv .nil))
        else pure (((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀))) = _
    simp only [hg, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Polymorphic helper over opaque `R_orig`: strips `guardPurePrefixRed2`, `liftPureRed2`, and
`withCodec2Sat` on `z ∈ gsupp ... (wireEval handlePre ...)` without unfolding `redsHalted`! -/
private theorem guardPurePrefixRed2_handlePre_gsupp {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (s₀ : R_orig.σ.denote) (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod R_orig.σ).sum
      (prefixCtxT.prod (R_orig.π.prod R_orig.σ))).denote)
    (hMem : z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
      (wireEval (guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))).handlePre
        (.cons s₀ (.cons qv .nil)))) :
    ((qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true ∧
      z ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R_orig.handlePre) (.cons s₀ (.cons qv .nil)))) ∨
    z = Sum.inl (((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)) := by
  let R_sat : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIfaceR ℓ Pt w hw0) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool :=
    withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  let Rp := liftPureRed2 (W := SessG ℓ) MP R_sat
  by_cases hOk : (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
  · left
    refine ⟨hOk, ?_⟩
    have hMem' : z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval Rp.handlePre (.cons s₀ (.cons qv .nil))) := by
      change z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (if (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
         then wireEval Rp.handlePre (.cons s₀ (.cons qv .nil))
         else pure (Sum.inl (((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)))) at hMem
      simpa only [hOk, ↓reduceIte] using hMem
    have hEq := gsupp_liftPureRed2_handlePre MP R_sat A (.cons s₀ (.cons qv .nil))
    exact Set.ext_iff.mp hEq z |>.mp hMem'
  · right
    have hMem' : z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (pure (Sum.inl ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀))) := by
      change z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (if (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
         then wireEval Rp.handlePre (.cons s₀ (.cons qv .nil))
         else pure (Sum.inl ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀))) at hMem
      simp only [hOk, Bool.false_eq_true, ↓reduceIte] at hMem
      exact hMem
    exact mem_gsupp_pure hMem'

/-- Polymorphic eliminator for `guardPurePrefixRed2 ... .handlePost`: keeps `RpG` intact so
instantiating on `haltedPurePrefixRed2Guarded` never unfolds `redsHalted`! -/
private theorem guardPurePrefixRed2_handlePost_F {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (Q : ∀ (σ : Ty (atomicSig ℓ Pt)),
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) ((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).denote → Prop)
    (hNone : ∀ (s₀ : R_orig.σ.denote),
      Q R_orig.σ (pure ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)))
    (hLower : ∀ (s₀ : R_orig.σ.denote),
      Q R_orig.σ ((lowerPrefixOpC ℓ Pt MP w hw0 R_orig.handlePost).eval (.cons s₀ (.cons qv .nil)))) :
    let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))
    ∀ (s₀ : RpG.σ.denote), Q RpG.σ (RpG.handlePost.eval (.cons s₀ (.cons qv .nil))) := by
  intro RpG s₀
  have hEq := guardPurePrefixRed2_handlePost_eval_lower MP hw0 R_orig s₀ qv
  have hRes : Q R_orig.σ
      (if (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
       then (lowerPrefixOpC ℓ Pt MP w hw0 R_orig.handlePost).eval (.cons s₀ (.cons qv .nil))
       else (pure (((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)) :
         OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ))
           ((e2eTargetGameCodecSat S ℓ Pt w).R.prod R_orig.σ).denote)) := by
    by_cases hOk : (qEncBundle32OkPureE S ℓ Pt (σ := R_orig.σ)).eval (.cons s₀ (.cons qv .nil)) = true
    · simp only [hOk, ↓reduceIte]; exact hLower s₀
    · simp only [hOk]; exact hNone s₀
  exact hEq.symm ▸ hRes

/-- Polymorphic eliminator for `guardPurePrefixRed2 ... .handlePre`: keeps `RpG` intact so
instantiating on `haltedPurePrefixRed2Guarded` never unfolds `redsHalted`! -/
private theorem guardPurePrefixRed2_handlePre_F {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (Q : ∀ (σ π : Ty (atomicSig ℓ Pt)),
      σ.denote →
      (((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).sum (prefixCtxT.prod (π.prod σ))).denote → Prop)
    (hNone : ∀ (s₀ : R_orig.σ.denote),
      Q R_orig.σ R_orig.π s₀
        (Sum.inl ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)))
    (hLower : ∀ (s₀ : R_orig.σ.denote) (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod R_orig.σ).sum
        (prefixCtxT.prod (R_orig.π.prod R_orig.σ))).denote),
      z ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R_orig.handlePre) (.cons s₀ (.cons qv .nil))) →
      Q R_orig.σ R_orig.π s₀ z) :
    let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))
    ∀ (s₀ : RpG.σ.denote) (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod RpG.σ).sum
        (prefixCtxT.prod (RpG.π.prod RpG.σ))).denote),
      z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval RpG.handlePre (.cons s₀ (.cons qv .nil))) →
      Q RpG.σ RpG.π s₀ z := by
  intro RpG s₀ z hMem
  rcases guardPurePrefixRed2_handlePre_gsupp MP hw0 R_orig A s₀ qv z hMem with ⟨_, hL⟩ | hEq
  · exact hLower s₀ z hL
  · rw [hEq]; exact hNone s₀

private def haltedPrefixSubs {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (b : QueryBudget) (qStart : ℕ) :=
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  { subs0 with
    promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
    promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
    promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
    promoteSlotKC_queries := fun _ {_} kE idxOptE σE w => subs0.promoteSlotKC_queries nInst kE idxOptE σE w }

private theorem redsHalted_prefixRed_congr {Pt : Type}
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep : ℕ)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (P : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool → Prop) :
    P ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k) ↔
    P (Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted
      (haltedPrefixSubs S ℓ MP b qStart) (onlineClampedBudget b) qStart qInst qep
      (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))) := Iff.rfl

private theorem hndlPrefixRedGuarded_handlePost_F {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (Q : ∀ (σ : Ty (atomicSig ℓ Pt)),
      OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) ((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).denote → Prop)
    (hNone : ∀ (s₀ : (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
        (haltedPrefixSubs S ℓ MP b qStart)).denote),
      Q (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy (haltedPrefixSubs S ℓ MP b qStart))
        (pure ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)))
    (hLower : ∀ (s₀ : (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
        (haltedPrefixSubs S ℓ MP b qStart)).denote),
      Q (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy (haltedPrefixSubs S ℓ MP b qStart))
        ((lowerPrefixOpC ℓ Pt MP w hw0
          (prefixHandlePostHalted (haltedPrefixSubs S ℓ MP b qStart)
            (onlineClampedBudget b) qStart qInst qep
            (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))))).eval
          (.cons s₀ (.cons qv .nil)))) :
    ∀ (s₀ : (PrefixExecSigmaTy S ℓ Pt).denote),
      Q (PrefixExecSigmaTy S ℓ Pt)
        ((hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost.eval
          (.cons s₀ (.cons qv .nil))) := by
  let F : ∀ (σ : Ty (atomicSig ℓ Pt)),
      Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
        [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
        (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) → Prop :=
    fun σ c => ∀ (s₀ : σ.denote), Q σ (c.eval (.cons s₀ (.cons qv .nil)))
  refine (hndlPrefixRedGuarded_handlePost_congr S ℓ MP qep w hw0 b qStart qDR qInst k F).mpr ?_
  change F (guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k))))).σ
    (guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k))))).handlePost
  refine (redsHalted_prefixRed_congr S ℓ MP qep b qStart qDR qInst k (fun R_orig =>
    let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))
    F RpG.σ RpG.handlePost)).mpr ?_
  exact guardPurePrefixRed2_handlePost_F MP hw0
    (Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted
      (haltedPrefixSubs S ℓ MP b qStart) (onlineClampedBudget b) qStart qInst qep
      (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))) qv Q hNone hLower

private structure InGsupp {S : ReductionDsl.Sig} {ι : Type} {W : OracleSpec ι}
    (I : Iface S W) (A : AnsPred I) {α : Type}
    (m : OracleComp (unifSpec + wireSpec I) α) (x : α) : Prop where
  mem : x ∈ gsupp I A m

private theorem InGsupp.bind_elim {S : ReductionDsl.Sig} {ι : Type} {W : OracleSpec ι}
    {I : Iface S W} {A : AnsPred I} {α β : Type}
    {mx : OracleComp (unifSpec + wireSpec I) α} {f : α → OracleComp (unifSpec + wireSpec I) β}
    {y : β} {P : Prop}
    (h : InGsupp I A (mx >>= f) y)
    (k : ∀ x, InGsupp I A mx x → InGsupp I A (f x) y → P) : P := by
  rcases mem_gsupp_bind h.mem with ⟨x, hx, hy⟩
  exact k x ⟨hx⟩ ⟨hy⟩

private theorem InGsupp.pure_eq {S : ReductionDsl.Sig} {ι : Type} {W : OracleSpec ι}
    {I : Iface S W} {A : AnsPred I} {α : Type} {x y : α}
    (h : InGsupp I A (pure x) y) : y = x :=
  mem_gsupp_pure h.mem

private theorem InGsupp.bind_pure_inl_pair_inr_elim {S : ReductionDsl.Sig} {ι : Type} {W : OracleSpec ι}
    {I : Iface S W} {A : AnsPred I} {α β γ δ : Type}
    {mx : OracleComp (unifSpec + wireSpec I) (α × β)}
    {r : γ ⊕ α} {s : β} {P : Prop}
    (h : InGsupp I A (mx >>= fun x => pure (Sum.inl ((Sum.inr x.1, x.2))))
      (Sum.inl (r, s) : ((γ ⊕ α) × β) ⊕ δ))
    (k : ∀ a : α, InGsupp I A mx (a, s) → r = Sum.inr a → P) : P :=
  h.bind_elim fun x hx hy => by
    have hEq := hy.pure_eq
    cases hEq
    exact k x.1 hx rfl

private theorem hndlPrefixRedGuarded_handlePre_F {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (Q : ∀ (σ π : Ty (atomicSig ℓ Pt)),
      σ.denote →
      (((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).sum (prefixCtxT.prod (π.prod σ))).denote → Prop)
    (hNone : ∀ (s₀ : (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
        (haltedPrefixSubs S ℓ MP b qStart)).denote),
      Q (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy (haltedPrefixSubs S ℓ MP b qStart))
        (.opt .nat) s₀
        (Sum.inl ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)))
    (hLower : ∀ (s₀ : (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
          (haltedPrefixSubs S ℓ MP b qStart)).denote)
        (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod
          (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
            (haltedPrefixSubs S ℓ MP b qStart))).sum
          (prefixCtxT.prod (Ty.nat.opt.prod
            (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
              (haltedPrefixSubs S ℓ MP b qStart))))).denote),
      z ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
          (prefixHandlePreHalted (haltedPrefixSubs S ℓ MP b qStart)
            (onlineClampedBudget b) qStart qInst qep
            (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))))
          (.cons s₀ (.cons qv .nil))) →
      Q (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy (haltedPrefixSubs S ℓ MP b qStart))
        (.opt .nat) s₀ z) :
    ∀ (s₀ : (PrefixExecSigmaTy S ℓ Pt).denote)
      (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod (PrefixExecSigmaTy S ℓ Pt)).sum
        (prefixCtxT.prod (Ty.nat.opt.prod (PrefixExecSigmaTy S ℓ Pt)))).denote),
      z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre
          (.cons s₀ (.cons qv .nil))) →
      Q (PrefixExecSigmaTy S ℓ Pt) (.opt .nat) s₀ z := by
  let F : ∀ (σ π : Ty (atomicSig ℓ Pt)),
      Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
        [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
        (.sum (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ)
          (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ))) → Prop :=
    fun σ π c => ∀ (s₀ : σ.denote) (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).sum
        (prefixCtxT.prod (π.prod σ))).denote),
      z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval c (.cons s₀ (.cons qv .nil))) →
      Q σ π s₀ z
  refine (hndlPrefixRedGuarded_handlePre_congr S ℓ MP qep w hw0 b qStart qDR qInst k F).mpr ?_
  change F (guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k))))).σ
    (guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k))))).π
    (guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0)
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k))))).handlePre
  refine (redsHalted_prefixRed_congr S ℓ MP qep b qStart qDR qInst k (fun R_orig =>
    let RpG := guardPurePrefixRed2 S ℓ w (liftPureRed2 (W := SessG ℓ) MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))
    F RpG.σ RpG.π RpG.handlePre)).mpr ?_
  exact guardPurePrefixRed2_handlePre_F MP hw0
    (Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixRedHalted
      (haltedPrefixSubs S ℓ MP b qStart) (onlineClampedBudget b) qStart qInst qep
      (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))) A qv Q hNone hLower

private theorem hndlPrefixRedGuarded_handlePre_InGsupp {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote)
    (Q : ∀ (σ π : Ty (atomicSig ℓ Pt)),
      σ.denote →
      (((e2eTargetGameCodecSat S ℓ Pt w).R.prod σ).sum (prefixCtxT.prod (π.prod σ))).denote → Prop)
    (hNone : ∀ (s₀ : (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
        (haltedPrefixSubs S ℓ MP b qStart)).denote),
      Q (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy (haltedPrefixSubs S ℓ MP b qStart))
        (.opt .nat) s₀
        (Sum.inl ((.inl (.inl (.inl ())) : (e2eTargetGameCodecSat S ℓ Pt w).R.denote), s₀)))
    (hLower : ∀ (s₀ : (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
          (haltedPrefixSubs S ℓ MP b qStart)).denote)
        (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod
          (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
            (haltedPrefixSubs S ℓ MP b qStart))).sum
          (prefixCtxT.prod (Ty.nat.opt.prod
            (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
              (haltedPrefixSubs S ℓ MP b qStart))))).denote),
      InGsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
          (prefixHandlePreHalted (haltedPrefixSubs S ℓ MP b qStart)
            (onlineClampedBudget b) qStart qInst qep
            (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)))))
          (.cons s₀ (.cons qv .nil))) z →
      Q (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy (haltedPrefixSubs S ℓ MP b qStart))
        (.opt .nat) s₀ z) :
    ∀ (s₀ : (PrefixExecSigmaTy S ℓ Pt).denote)
      (z : (((e2eTargetGameCodecSat S ℓ Pt w).R.prod (PrefixExecSigmaTy S ℓ Pt)).sum
        (prefixCtxT.prod (Ty.nat.opt.prod (PrefixExecSigmaTy S ℓ Pt)))).denote),
      z ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) A
        (wireEval (hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre
          (.cons s₀ (.cons qv .nil))) →
      Q (PrefixExecSigmaTy S ℓ Pt) (.opt .nat) s₀ z :=
  hndlPrefixRedGuarded_handlePre_F S ℓ MP qep w hw0 b qStart qDR qInst k A qv Q hNone
    (fun s₀ z => hLower s₀ z ∘ InGsupp.mk)

private def prefixInstsLen {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : ℕ :=
  s.1.2.2.2.1.length

private theorem haltedPrefixSubs_promoteSlotKC_eq {Pt : Type}
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (b : QueryBudget) (qStart : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat)
    (idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (σE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (haltedPrefixSubs S ℓ MP b qStart).drvTy) :
    let nInst := min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)
    (haltedPrefixSubs S ℓ MP b qStart).promoteSlotKC qStart kE idxOptE σE =
      .bind (.ret (.pair kE (.pair idxOptE σE)))
        (.ite (.lt (.fst .v0) (.nat nInst))
          (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedC nInst
            (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
          (.ret (.inl (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))) := rfl

private theorem wk1Comp_lowerPrefixOpC_eval {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {a t : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) [a] t)
    (x : a.denote) (ρ : Env Γ) :
    (lowerPrefixOpC ℓ Pt MP w hw0
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp c)).eval (.cons x ρ) =
    (lowerPrefixOpC ℓ Pt MP w hw0 c).eval (.cons x .nil) := by
  rw [Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp,
    renComp_eq_renameM, lowerPrefixOpC, reSampC_renameM, liftC_renameM,
    Comp.renameM_eval (ρ₁ := .cons x .nil) _ (fun ⦃_⦄ v => by cases v with | zero => rfl | succ v' => cases v')]
  rfl

private theorem haltedPrefixSubs_extSmStepC_eval {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ)
    {b' : QueryBudget} {qStart' : ℕ} {Γ : List (Ty (atomicSig ℓ Pt))}
    {kE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat}
    {drvE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (haltedPrefixSubs S ℓ MP b qStart).drvTy}
    {qE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (smQT (ℓ := ℓ) (Pt := Pt))}
    {ρ : Env Γ}
    (hqK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqD : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) drvE = true)
    (hqQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) qE = true) :
    (lowerPrefixOpC ℓ Pt MP w hw0
      ((haltedPrefixSubs S ℓ MP b qStart).extSmStepC b' qStart' kE drvE qE)).eval ρ =
    (lowerPrefixOpC ℓ Pt MP w hw0
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.StartAndExtSm.extSmStepC (S := S) (ℓ := ℓ) (Pt := Pt)
          (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (Γ := [.prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)])
          (min qStart' (min b'.q_total S.N_send_tot)) b'.q_total b'.q_total
          (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))))).eval
      (.cons (kE.eval ρ, (drvE.eval ρ, qE.eval ρ)) .nil) := by
  have hqP : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair kE (.pair drvE qE)) = true := by
    dsimp only [qFree]; rw [hqK, hqD, hqQ]; rfl
  change (lowerPrefixOpC ℓ Pt MP w hw0
    (.bind (.ret (.pair kE (.pair drvE qE)))
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
          (Computational.Proofs.E2E.Dsl.StartAndExtSm.extSmStepC (S := S) (ℓ := ℓ) (Pt := Pt)
            (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
            (Γ := [.prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)])
            (min qStart' (min b'.q_total S.N_send_tot)) b'.q_total b'.q_total
            (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))))))).eval ρ = _
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ hqP]
  dsimp only [Comp.eval, Expr.eval]; rw [pure_bind]
  exact wk1Comp_lowerPrefixOpC_eval MP hw0 _ _ _

private theorem lowerPrefixOpC_ite_eqN_eval_pos {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    {a b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat}
    {cT cF : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ τ}
    {ρ : Env Γ}
    (hqA : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a = true)
    (hqB : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = true)
    (hEq : a.eval ρ = b.eval ρ) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.ite (.eqN a b) cT cF)).eval ρ =
    (lowerPrefixOpC ℓ Pt MP w hw0 cT).eval ρ := by
  have hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (Expr.eqN a b) = true := by
    dsimp only [qFree]; rw [hqA, hqB]; rfl
  rw [lowerPrefixOpC_ite_of_qFree _ _ _ _ _ _ _ _ hq]
  dsimp only [Comp.eval, Expr.eval]
  simp [hEq]

private theorem lowerPrefixOpC_ite_eqN_eval_neg {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)}
    {a b : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .nat}
    {cT cF : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) Γ τ}
    {ρ : Env Γ}
    (hqA : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) a = true)
    (hqB : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) b = true)
    (hNe : a.eval ρ ≠ b.eval ρ) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.ite (.eqN a b) cT cF)).eval ρ =
    (lowerPrefixOpC ℓ Pt MP w hw0 cF).eval ρ := by
  have hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (Expr.eqN a b) = true := by
    dsimp only [qFree]; rw [hqA, hqB]; rfl
  rw [lowerPrefixOpC_ite_of_qFree _ _ _ _ _ _ _ _ hq]
  dsimp only [Comp.eval, Expr.eval]
  simp [hNe]

private theorem lowerPrefixOpC_caseSum_v1_eval {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {σ Q1 Q2 τ : Ty (atomicSig ℓ Pt)}
    (cL : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (Q1 :: σ :: (.sum Q1 Q2) :: []) τ)
    (cR : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (Q2 :: σ :: (.sum Q1 Q2) :: []) τ)
    (s : σ.denote) (qv : (Ty.sum Q1 Q2).denote) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.caseSum Expr.v1 cL cR)).eval (.cons s (.cons qv .nil)) =
    match qv with
    | .inl x => (lowerPrefixOpC ℓ Pt MP w hw0 cL).eval (.cons x (.cons s (.cons qv .nil)))
    | .inr y => (lowerPrefixOpC ℓ Pt MP w hw0 cR).eval (.cons y (.cons s (.cons qv .nil))) := by
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
  cases qv <;> rfl

private theorem lowerPrefixOpC_caseSum_v0_eval {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Q1 Q2 τ : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (cL : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (Q1 :: (.sum Q1 Q2) :: Γ) τ)
    (cR : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (Q2 :: (.sum Q1 Q2) :: Γ) τ)
    (x : (Ty.sum Q1 Q2).denote) (ρ : Env Γ) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.caseSum Expr.v0 cL cR)).eval (.cons x ρ) =
    match x with
    | .inl a => (lowerPrefixOpC ℓ Pt MP w hw0 cL).eval (.cons a (.cons x ρ))
    | .inr b => (lowerPrefixOpC ℓ Pt MP w hw0 cR).eval (.cons b (.cons x ρ)) := by
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
  cases x <;> rfl

private theorem lowerPrefixOpC_caseSum_v1_wireEval {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {σ Q1 Q2 τ : Ty (atomicSig ℓ Pt)}
    (cL : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (Q1 :: σ :: (.sum Q1 Q2) :: []) τ)
    (cR : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (Q2 :: σ :: (.sum Q1 Q2) :: []) τ)
    (s : σ.denote) (qv : (Ty.sum Q1 Q2).denote) :
    wireEval (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.caseSum Expr.v1 cL cR)) (.cons s (.cons qv .nil)) =
    match qv with
    | .inl x => wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cL) (.cons x (.cons s (.cons qv .nil)))
    | .inr y => wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cR) (.cons y (.cons s (.cons qv .nil))) := by
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
  cases qv <;> rfl

private theorem lowerPrefixOpC_caseSum_v0_wireEval {Pt : Type} [BitCodec Pt]
    {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Q1 Q2 τ : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (cL : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (Q1 :: (.sum Q1 Q2) :: Γ) τ)
    (cR : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) (Q2 :: (.sum Q1 Q2) :: Γ) τ)
    (x : (Ty.sum Q1 Q2).denote) (ρ : Env Γ) :
    wireEval (lowerPrefixOpC ℓ Pt MP w hw0 (Comp.caseSum Expr.v0 cL cR)) (.cons x ρ) =
    match x with
    | .inl a => wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cL) (.cons a (.cons x ρ))
    | .inr b => wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cR) (.cons b (.cons x ρ)) := by
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
  cases x <;> rfl

private theorem promoteSlotKC_nInst_inGsupp_inl {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (A : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (idxOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (σE0 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (drvTy S ℓ Pt))
    (hqi : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
    (hqσ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE0 = true)
    (ρ : Env Γ)
    (vProm0 : (Ty.sum (.prod (.opt .nat) (drvTy S ℓ Pt))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvTy S ℓ Pt)))).denote)
    (hvProm0 : InGsupp (prefixOpIface ℓ Pt MP w hw0) A
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
        (.bind (.ret (.pair (.nat nInst) (.pair idxOptE σE0)))
          (.ite (.lt (.fst .v0) (.nat nInst))
            (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs.promoteSlotKHaltedC nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
            (.ret (.inl (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))))) ρ) vProm0) :
    ∃ p0, vProm0 = .inl p0 := by
  have hqPair : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (Expr.pair (.nat nInst) (.pair idxOptE σE0)) = true := by
    dsimp only [qFree]; rw [hqi, hqσ]; rfl
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ hqPair,
    lowerPrefixOpC_ite_of_qFree _ _ _ _ _ _ _ _ rfl,
    lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hvProm0
  dsimp only [wireEval] at hvProm0
  exact hvProm0.bind_elim fun p0 hp0 hp2' => by
    have hp0Eq := hp0.pure_eq; subst hp0Eq
    have hCond :
        (Expr.lt (.fst .v0) (.nat nInst) :
          Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
            (Ty.prod .nat (.prod (.opt .nat) (drvTy S ℓ Pt)) :: _) .bool).eval
          (.cons ((Expr.pair (.nat nInst) (.pair idxOptE σE0)).eval ρ) ρ) =
        decide (nInst < nInst) := rfl
    rw [hCond, decide_eq_false (Nat.lt_irrefl nInst)] at hp2'
    simp only [Bool.false_eq_true, ↓reduceIte] at hp2'
    exact ⟨(idxOptE.eval ρ, σE0.eval ρ), hp2'.pure_eq⟩

private theorem prepLocalSmE2EE_eval_ge {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (nInst qTot k : ℕ)
    (xIn : (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy S ℓ).denote)
    (hxLen : xIn.1.2.2.2.1.length ≤ k) (hx2 : xIn.2.1 = k) :
    (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE
      (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) nInst qTot qTot).eval (.cons xIn .nil) =
    .inl ((none, (none, none)), xIn.1) := by
  have hGetNone : ∀ {α : Type} (m idx : ℕ), m ≤ idx →
      ∀ (xs : List α),
        (xs.foldr (fun x (acc : ℕ × Option α) =>
            (acc.1 + 1, if decide (acc.1 + 1 + idx = m) = true then some x else acc.2)) (0, none)).2 = none := by
    intro α m idx hmi xs
    induction xs with
    | nil => rfl
    | cons x tl ih =>
        have hne : decide ((tl.foldr (fun x (acc : ℕ × Option α) =>
            (acc.1 + 1, if decide (acc.1 + 1 + idx = m) = true then some x else acc.2)) (0, none)).1 +
            1 + idx = m) = false := by apply decide_eq_false; omega
        simp only [List.foldr, hne, Bool.false_eq_true, ↓reduceIte]; exact ih
  unfold Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE
  simp only [Expr.eval, Expr.v0, env_get_zero]
  split_ifs
  · rfl
  · have hNone : (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
        (O := CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        nInst (.fst (.snd (.snd (.snd (.fst (.var .zero))))))
        (.fst (.snd (.var .zero)))).eval (.cons xIn .nil) = none := by
      unfold Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
      simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]
      rw [hx2]; exact hGetNone xIn.1.2.2.2.1.length k hxLen (xIn.1.2.2.2.1.take nInst)
    rw [hNone]; rfl

private theorem haltedStepLocalSmC_corr_k_none {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qInst k : ℕ)
    (A : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (s₁ : (PrefixExecSigmaTy S ℓ Pt).denote) (hLen1 : prefixInstsLen s₁ ≤ k)
    (party : _root_.CryptoGames.Party)
    (rSm : (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT).denote)
    (s'' : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hM' : InGsupp (prefixOpIface ℓ Pt MP w hw0) A
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0
          (Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC
            (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
            (onlineClampedBudget b) qStart qInst qep .v1 (.fst .v0) (.snd .v0)))
          (.cons (k, smQenc (St := GhostState Bytes) (.inr party))
            (.cons s₁ (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
              (Sum.inr (k, smQenc (St := GhostState Bytes) (.inr party))) .nil))))
        ((rSm, s'') : (Ty.prod (_root_.ReductionDsl.smRT _root_.ReductionDsl.GhostStT) (PrefixExecSigmaTy S ℓ Pt)).denote)) :
    rSm.2.2 = none := by
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.haltedStepLocalSmGenC] at hM'
  let ΓTop : List (Ty (atomicSig ℓ Pt)) :=
    [Ty.prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))),
     Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)),
     Ty.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)),
     (e2eTargetGameCodec S ℓ Pt).Q]
  have hQPrep : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      ((stOps ℓ MP).appLiftE (Γ := ΓTop)
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE
          (S := S) (ℓ := ℓ) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) nInst b_on.q_total b_on.q_total)
        (.pair (.fst (.fst Expr.v0)) (.snd Expr.v0))) = true :=
    qFree_of_isPure_loc (SessG ℓ) _
      (isPure_appLiftE_loc _ _ (isInl_prepLocalSmE2EE_loc nInst b_on.q_total b_on.q_total)
        (by simp [ExprOps, Expr.v0]))
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl,
    lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ hQPrep] at hM'
  dsimp only [wireEval, Expr.eval, Expr.v0, Expr.v1] at hM'
  exact hM'.bind_elim fun p0 hp0 hM2 => by
    have hp0Eq := hp0.pure_eq
    rw [env_get_succ, env_get_zero, env_get_zero] at hp0Eq
    subst hp0Eq
    exact hM2.bind_elim fun p1 hp1 hM3 => by
      have hp1Eq := hp1.pure_eq
      let xIn := unliftVal (Pt := Pt)
        (t := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy S ℓ)
        (s₁.1, (k, smQenc (St := GhostState Bytes) (.inr party)))
      let ρTop : Env ΓTop :=
        .cons (s₁, (k, smQenc (St := GhostState Bytes) (.inr party)))
          (.cons (k, smQenc (St := GhostState Bytes) (.inr party))
            (.cons s₁ (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q)
              (Sum.inr (k, smQenc (St := GhostState Bytes) (.inr party))) .nil)))
      have hArgIn : (Expr.pair (.fst (.fst (.var .zero))) (.snd (.var .zero)) :
          Expr (KO ℓ MP) ΓTop _).eval ρTop =
          liftVal (Pt := Pt) (t := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy S ℓ) xIn := by
        simp only [Expr.eval, env_get_zero, ρTop]
        exact (liftVal_unliftVal (t := Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy S ℓ) _).symm
      have happ := (stOps ℓ MP).appLiftE_eval
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmE2EE
          (S := S) nInst b_on.q_total b_on.q_total)
        (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero))) ρTop xIn hArgIn
      have hxLen : xIn.1.2.2.2.1.length ≤ k := by
        dsimp only [xIn, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy]
        rw [unliftVal_prod_fst, unliftVal_prod_snd, unliftVal_prod_snd, unliftVal_prod_snd,
          unliftVal_prod_fst]
        have h := congrArg List.length
          (liftVal_unliftVal (Pt := Pt) (t := .list (Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ))
            s₁.1.2.2.2.1)
        rw [liftVal_list_length] at h; exact h.le.trans hLen1
      have hx2 : xIn.2.1 = k := by
        dsimp only [xIn, Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmInTy]
        rw [unliftVal_prod_snd, unliftVal_prod_fst]; exact unliftVal_liftVal (Pt := Pt) (t := .nat) k
      rw [prepLocalSmE2EE_eval_ge S ℓ MP nInst b_on.q_total k xIn hxLen hx2] at happ
      rw [happ] at hp1Eq
      subst hp1Eq
      rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl] at hM3
      dsimp only [wireEval, Expr.eval, env_get_zero] at hM3
      rw [lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hM3
      dsimp only [wireEval, Expr.eval, env_get_zero] at hM3
      cases hM3.pure_eq; rfl

/-- When `nInst ≤ k`, `Rp'.handlePre` NEVER pauses (`z = .inr _` is unreachable in `gsupp`). -/
private theorem r_handlePre_noPause_of_ge {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hk_ge : min qStart (min (min b.q_on b.q_total) S.N_send_tot) ≤ k)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (gq : (BhG S ℓ).Domain) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ∀ (ch : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote) (pv : (Ty.nat.opt (S := atomicSig ℓ Pt)).denote)
      (s' : (PrefixExecSigmaTy S ℓ Pt).denote),
      Sum.inr (ch, pv, s') ∉ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
        (wireEval Rp'.handlePre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil))) := by
  intro qDR qInst Rp' qcs ch pv s'
  let hw0 := hwPos hWin
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  exact hndlPrefixRedGuarded_handlePre_InGsupp S ℓ MP qep w hw0 b qStart qDR qInst k qcs.A
    ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq)
    (fun _ _ _ z => match z with | .inl _ => True | .inr _ => False)
    (fun _ => trivial)
    (fun s₁ z hM' => by
      rcases z with _ | ⟨ch', pv', s''⟩
      · trivial
      dsimp only [prefixHandlePreHalted] at hM'
      rcases gq with (kq | ctl) | ⟨i, sq⟩
      · have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq)) =
            .inl (.inl (_root_.ReductionDsl.keyIndQenc kq)) := by
          rw [e2eTargetGameCodecSat_qenc_inl]
        rw [hqEq, lowerPrefixOpC_caseSum_v1_wireEval] at hM'
        dsimp only at hM'
        rw [lowerPrefixOpC_caseSum_v0_wireEval] at hM'
        dsimp only at hM'
        rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hM'
        dsimp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hM'
        exact hM'.bind_elim fun _ _ h' => by cases h'.pure_eq
      · cases ctl with
        | startDR sid =>
            have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr (.startDR sid))) =
                .inl (.inr (_root_.ReductionDsl.sidV sid)) := by
              rw [e2eTargetGameCodecSat_qenc_inl]; rfl
            rw [hqEq, lowerPrefixOpC_caseSum_v1_wireEval] at hM'
            dsimp only at hM'
            rw [lowerPrefixOpC_caseSum_v0_wireEval] at hM'
            dsimp only at hM'
            rw [lowerPrefixOpC_bind, lowerPrefixOpC_bind] at hM'
            dsimp only [wireEval] at hM'
            exact hM'.bind_elim fun p1 _ hM2 => hM2.bind_elim fun p2 hp2 hEq => by
              have hMinEq : min k nInst = nInst := Nat.min_eq_right hk_ge
              rw [hMinEq, haltedPrefixSubs_promoteSlotKC_eq] at hp2
              obtain ⟨p0, rfl⟩ := promoteSlotKC_nInst_inGsupp_inl S ℓ MP w hw0 nInst
                (AnsPred.inl qcs.A) (.fst .v0) (.fst (.snd .v0)) rfl rfl _ p2 hp2
              rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl] at hEq
              dsimp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hEq
              rw [lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hEq
              dsimp only [wireEval, Expr.eval] at hEq
              cases hEq.pure_eq
      · rw [e2eTargetGameCodecSat_qenc_inr, lowerPrefixOpC_caseSum_v1_wireEval] at hM'
        dsimp only at hM'
        rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hM'
        dsimp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hM'
        exact hM'.bind_elim fun _ _ h' => by cases h'.pure_eq)
    s (Sum.inr (ch, pv, s'))

/-- In Stage 1, if `k < nInst`, `nInst + 1 ≤ 2^(w-2)`, `s.1.2.2.2.1.length ≤ k`, and
`gq = .inr ⟨k, .inr party⟩`, then any `.inl (r, s')` returned by `Rp'.handlePre` decodes to `none`. -/
private theorem r_handlePre_corr_k_none {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hk_lt : k < min qStart (min (min b.q_on b.q_total) S.N_send_tot))
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (hLen : prefixInstsLen s ≤ k)
    (gq : (BhG S ℓ).Domain) (party : _root_.CryptoGames.Party) (hgq : gq = .inr ⟨k, .inr party⟩) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    ∀ (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote) (s' : (PrefixExecSigmaTy S ℓ Pt).denote),
      Sum.inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) qcs.A
        (wireEval Rp'.handlePre (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil))) →
      (e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨k, .inr party⟩) r = none := by
  intro qDR qInst Rp' qcs r s'
  subst hgq
  let hw0 := hwPos hWin
  let gq0 : (BhG S ℓ).Domain := .inr ⟨k, .inr party⟩
  exact Function.swap (hndlPrefixRedGuarded_handlePre_InGsupp S ℓ MP qep w hw0 b qStart qDR qInst k qcs.A
    ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq0)
    (fun σ _ s₁ z =>
      (∃ hσ' : σ = PrefixExecSigmaTy S ℓ Pt, prefixInstsLen (hσ' ▸ s₁ : (PrefixExecSigmaTy S ℓ Pt).denote) ≤ k) →
      match z with
      | .inl (r', _) => (e2eTargetGameCodecSat S ℓ Pt w).rdec gq0 r' = none
      | .inr _ => True)
    (fun _ _ => rfl)
    (fun s₁ z hM' ⟨hσ', hLen1⟩ => by
      rcases z with ⟨r', s''⟩ | _
      · have hMinK : min k (2 ^ (w - 2)) = k := Nat.min_eq_left (by omega)
        dsimp only [gq0, prefixHandlePreHalted] at hM' ⊢
        rw [e2eTargetGameCodecSat_qenc_inr, hMinK, lowerPrefixOpC_caseSum_v1_wireEval] at hM'
        dsimp only at hM'
        rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl] at hM'
        dsimp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hM'
        exact hM'.bind_pure_inl_pair_inr_elim fun rSm hSm hrEq => by
          subst hrEq
          have hσ_eq : hσ' = rfl := Subsingleton.elim _ _
          subst hσ_eq
          have hNone := haltedStepLocalSmC_corr_k_none S ℓ MP qep w hw0 b qStart qInst k _ s₁ hLen1 party rSm s'' hSm
          change rSm.2.2.map id = none
          rw [hNone]; rfl
      · trivial)
    s (Sum.inl (r, s'))) ⟨rfl, hLen⟩

/-- Stage-1 helper: if `corr k = false` before `gq`, and `Rp'.handlePre` answered `.inl (r, s')`
while `s.1.2.2.2.1.length ≤ k`, then `corr k` remains `false` after `gq`. -/
private theorem hkCorrNext_of_pre_gsupp {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hkLt : k < min qStart (min (min b.q_on b.q_total) S.N_send_tot))
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (hLenS : s.1.2.2.2.1.length ≤ k)
    (gq : (BhG S ℓ).Domain) (corr : ℕ → Bool) (hk_corr : corr k = false)
    (respBits : List Bool)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (s' : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hDec : (prefixWire S ℓ Pt).game.decR gq respBits = (e2eTargetGameCodecSat S ℓ Pt w).rdec gq r)
    (hvG : Sum.inl (r, s') ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      (wireEval (hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).handlePre
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)))) :
    (targetCorrNext corr gq ((prefixWire S ℓ Pt).game.decR gq respBits)) k = false := by
  cases hgq : gq with
  | inl _ => exact hk_corr
  | inr p =>
      rcases p with ⟨i, sq⟩
      cases sq with
      | inl _ => exact hk_corr
      | inr party =>
          by_cases hik : i = k
          · have hNone : (e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨k, .inr party⟩) r = none :=
              r_handlePre_corr_k_none S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
                hkLt hwInst s hLenS gq party (by rw [hgq, hik]) r s' hvG
            subst hgq; subst hik
            rw [hDec, hNone]
            exact hk_corr
          · subst hgq
            cases (prefixWire S ℓ Pt).game.decR (.inr ⟨i, .inr party⟩) respBits with
            | none => exact hk_corr
            | some _ =>
                dsimp only [targetCorrNext]
                rw [Function.update_of_ne (Ne.symm hik)]
                exact hk_corr

private theorem hNoSessImpl_helper {Pt : Type} [BitCodec Pt] {ℓ : ℕ}
    {α : Type} {m : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ)) α}
    (hm0 : m.IsQueryBoundP (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) 0) :
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon) m).IsQueryBoundP
      isNonCorrSessDomain 0 ∧
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon) m).IsQueryBoundP
      (isCorrSessDomain (P := P_hon)) 0 := by
  intro P_hon
  have hSess0 : (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon) m).IsQueryBoundP
      isSessDomain 0 :=
    isQueryBoundP_simulateQ_restrictAnsPred_gen _ isSessDomain
      (fun _ => by simp [isSessDomain, modelCls])
      (fun q => by rcases q with _ | _ <;> simp [isSessDomain, modelCls]) hm0
  exact ⟨isQueryBoundP_mono_pred hSess0 (fun q hq => by
      rcases q with _ | (_ | (_ | _)) <;> simp [isNonCorrSessDomain, isSessDomain] at hq ⊢) le_rfl,
    isQueryBoundP_mono_pred hSess0 (fun q hq => by
      rcases q with _ | (_ | (_ | _)) <;> simp [isCorrSessDomain, isSessDomain] at hq ⊢) le_rfl⟩

private theorem exprOps_castExpr_aux {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {P : O.Op → Prop} {Γ : List (Ty S₀)} {t u : Ty S₀} (h : t = u) (e : Expr O Γ t) :
    ExprOps P (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castExpr h e) ↔ ExprOps P e := by
  cases h; exact Iff.rfl

private theorem isPure_liftE2E_aux {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
      {t : Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)}
      (e : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ P C K decT encT) Γ t),
      ExprOps IsInlE2EOp e →
      ExprOps (Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsPureE2EOp (ℓ := ℓ) (Pt := Pt))
        (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
  | op o a iha =>
      intro h
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr]
      rw [exprOps_castExpr_aux]
      refine ⟨?_, ?_⟩
      · rcases o with o | _
        · trivial
        · exact nomatch h.1
      · rw [exprOps_castExpr_aux]
        exact iha h.2
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; exact ⟨iha h.1, ihb h.2.1, ihc h.2.2⟩

private theorem lowerPrefixOpC_sessQuery_var0_eval {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (g : (e2eSessionTargetIface ℓ Pt).Tag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) (ρ : Env Γ) :
    (lowerPrefixOpC ℓ Pt MP w hw0 (.query g (.var .zero))).eval (.cons x ρ) =
    liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + SessGA ℓ))
      ((modelE ℓ Pt (SessG ℓ)).emb ((e2eSessionTargetIface ℓ Pt).enc g x))) >>=
      fun r => pure ((e2eSessionTargetIface ℓ Pt).dec g x
        ((modelE ℓ Pt (SessG ℓ)).cast ((e2eSessionTargetIface ℓ Pt).enc g x) r)) := by
  simp only [lowerPrefixOpC, reSampC, liftC, qFree, ↓reduceIte, Comp.eval, Expr.eval,
    withOpQ, reSampI]
  rfl

private theorem lowerPrefixOpC_queryBind_noCorr {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ' : List (Ty (atomicSig ℓ Pt))} {τ' : Ty (atomicSig ℓ Pt)}
    (g : (e2eSessionTargetIface ℓ Pt).Tag)
    (x : ((e2eSessionTargetIface ℓ Pt).dom g).denote) (ρ' : Env Γ')
    (hx : ¬ isCorrSessDomain (P := MPrimSessHonestBoth (Pt := Pt) ℓ)
      ((modelE ℓ Pt (SessG ℓ)).emb ((e2eSessionTargetIface ℓ Pt).enc g x)))
    (eRet : Expr (KO ℓ MP) ((e2eSessionTargetIface ℓ Pt).cod g :: (e2eSessionTargetIface ℓ Pt).dom g :: Γ') τ')
    (hqR : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) eRet = true) :
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth (Pt := Pt) ℓ))
      ((lowerPrefixOpC ℓ Pt MP w hw0 (.bind (.query g (.var .zero)) (.ret eRet))).eval
        (.cons x ρ'))).IsQueryBoundP (isCorrSessDomain (P := MPrimSessHonestBoth (Pt := Pt) ℓ)) 0 := by
  let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
  rw [lowerPrefixOpC_bind]
  simp only [Comp.eval, simulateQ_bind]
  refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ fun a _ => ?_).mono (by omega)
  · rw [lowerPrefixOpC_sessQuery_var0_eval MP hw0 g x ρ', simulateQ_bind]
    refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ (fun _ _ => by
      rw [simulateQ_pure]; exact OracleComp.isQueryBoundP_pure (isCorrSessDomain (P := P_hon)) _ 0)).mono (by omega)
    have hSimQ : ∀ (q : (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)).Domain),
        ¬ isCorrSessDomain (P := P_hon) q →
        (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (liftM (OracleSpec.query q))).IsQueryBoundP (isCorrSessDomain (P := P_hon)) 0 := by
      intro q hnq
      cases q with
      | inl u =>
          change OracleComp.IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) (.inl u)) :
              OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) _) >>= pure)
            (isCorrSessDomain (P := P_hon)) 0
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl hnq, fun u => OracleComp.isQueryBoundP_pure (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) (isCorrSessDomain (P := P_hon)) u 0⟩
      | inr q' =>
          change OracleComp.IsQueryBoundP
            (Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) (.inr q')) :
              OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) _))
            (isCorrSessDomain (P := P_hon)) 0
          rw [HndlPrefixFsGuardExec.isQueryBoundP_map_iff]
          change OracleComp.IsQueryBoundP
            ((liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) (.inr q')) :
              OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) _) >>= pure)
            (isCorrSessDomain (P := P_hon)) 0
          rw [isQueryBoundP_query_bind_iff]
          exact ⟨Or.inl hnq, fun u => OracleComp.isQueryBoundP_pure (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) (isCorrSessDomain (P := P_hon)) u 0⟩
    exact hSimQ _ hx
  · rw [lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ hqR]
    simp only [Comp.eval, simulateQ_pure]
    exact OracleComp.isQueryBoundP_pure (isCorrSessDomain (P := P_hon)) _ 0

private theorem simulateQ_lowerPrefixOpC_crQuery_var0 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (x : Bool) (ρ : Env Γ) :
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
      ((lowerPrefixOpC ℓ Pt MP w hw0 (.query _root_.ReductionDsl.E2ESessionTag.cr (.var .zero))).eval
        (.cons x ρ)) =
    Subtype.val <$>
      liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (.inr (.inr (.inr (_root_.ReductionDsl.boolToParty x))))) := by
  intro P_hon
  have h0 := lowerPrefixOpC_sessQuery_var0_eval MP hw0 _root_.ReductionDsl.E2ESessionTag.cr x ρ
  rw [h0, simulateQ_bind]
  simp only [simulateQ_pure]
  change ((Subtype.val <$> (liftM (OracleSpec.query (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) (.inr (.inr (.inr (_root_.ReductionDsl.boolToParty x))))) : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) _)) >>= pure) = _
  rw [bind_pure]

private theorem unliftVal_smQenc_eq {ℓ : ℕ} {Pt : Type} [Zero Pt]
    (sq : (_root_.CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain) :
    unliftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.smQT)
      (smQenc (St := GhostState Bytes) sq) =
    CryptoVerification.E2E.Costed.smQenc (St := GhostState Bytes) sq := by
  rcases sq with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _ <;>
    simp [smQenc, CryptoVerification.E2E.Costed.smQenc, unliftVal,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedBaseKeysKi.Internal.unliftVal]

set_option maxHeartbeats 400000 in
private theorem extSmStepC_noCorr_eval {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (nInst qTot k' : ℕ)
    (drvV : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)).denote)
    (sqL : (((_root_.CryptoGames.Party × Plain ℓ × Option (BitVec 512)) ⊕
        (_root_.CryptoGames.Party × Plain ℓ × Plain ℓ × Option (BitVec 512))) ⊕
        (_root_.CryptoGames.Party × Bytes)) ⊕ (_root_.CryptoGames.Party × Bytes)) :
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    let argV : (liftTy (Pt := Pt) (.prod .nat (.prod
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        CryptoVerification.E2E.Costed.smQT))).denote :=
      (k', (drvV, smQenc (St := GhostState Bytes) (.inl sqL)))
    let extBody := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.extSmStepC (S := S) (ℓ := ℓ) (Pt := Pt)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (Γ := [.prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
          CryptoVerification.E2E.Costed.smQT)])
        nInst qTot qTot (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
      ((lowerPrefixOpC ℓ Pt MP w hw0 extBody).eval (.cons argV .nil))).IsQueryBoundP
        (isCorrSessDomain (P := P_hon)) 0 := by
  intro P_hon argV extBody
  let Φ₁ : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon)
      (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))).denote → Prop :=
    fun m => m.IsQueryBoundP (isCorrSessDomain (P := P_hon)) 0
  have hBind0 : ∀ {β : Type} (m₀ : OracleComp (unifSpec + specAnsPred _ P_hon) β) k,
      m₀.IsQueryBoundP isSessDomain 0 → (∀ x, Φ₁ (k x)) → Φ₁ (m₀ >>= k) := by
    intro β m₀ k hm0 hk
    have hmCr : m₀.IsQueryBoundP (isCorrSessDomain (P := P_hon)) 0 :=
      isQueryBoundP_mono_pred hm0 (fun q hq => by
        rcases q with _ | (_ | (_ | _)) <;> simp [isCorrSessDomain, isSessDomain] at hq ⊢) le_rfl
    exact (isQueryBoundP_bind hmCr (fun x _ => hk x)).mono (by omega)
  have hRetZero : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))}
      (e : Expr (KO ℓ MP) Γ' _) (ρ' : Env Γ'),
      Φ₁ (simulateQ (restrictAnsPred P_hon) ((lowerPrefixOpC ℓ Pt MP w hw0 (.ret e)).eval ρ')) :=
    fun e ρ' => (hNoSessImpl_helper (liftE_noSessQ MP hw0 e ρ')).2
  change Φ₁ _
  dsimp only [extBody, Computational.Proofs.E2E.Dsl.StartAndExtSm.extSmStepC,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.letV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseOptV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp]
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl]
  dsimp only [Comp.eval, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Expr.eval, Expr.v0, env_get_zero, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk]
  rw [pure_bind]
  refine lowerPrefixOpC_ite_closed MP hw0 Φ₁ hBind0 _ _ _ _ (hRetZero _ _) ?_
  refine lowerPrefixOpC_caseOpt_closed MP hw0 Φ₁ hBind0 _ _ _ _ (hRetZero _ _) fun dVal => ?_
  refine lowerPrefixOpC_caseOpt_closed MP hw0 Φ₁ hBind0 _ _ _ _ (hRetZero _ _) fun imVal => ?_
  refine lowerPrefixOpC_ite_closed MP hw0 Φ₁ hBind0 _ _ _ _ (hRetZero _ _) ?_
  let ΓF : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    [Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ,
      Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ,
      .prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        CryptoVerification.E2E.Costed.smQT),
      .prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        CryptoVerification.E2E.Costed.smQT)]
  have hQFilt : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (Γ := ΓF)
        (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt)
          (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero))))))) = true :=
    qFree_of_isPure_loc (SessG ℓ) _
      (isPure_liftE2E_aux _ (exprOps_isInl_filterSmQueryE_loc
        (Γ := ΓF) (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))
        (by dsimp [ExprOps]) (by dsimp [ExprOps]) (by dsimp [ExprOps])))
  rw [lowerPrefixOpC_caseOpt_of_qFree _ _ _ _ _ _ _ _ hQFilt]
  dsimp only [Comp.eval]
  have hArgEta : (argV.1, argV.2.1, argV.2.2) = argV := rfl
  rw [hArgEta]
  cases hFilt : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (Γ := ΓF)
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt)
        (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero))))))).eval _ with
  | none => exact hRetZero _ _
  | some sq' =>
      have hNotCr : ∀ b : Bool, sq' ≠ .inr (.inr (.inr (.inr b))) := by
        intro b hEqCr
        let ρE : Env [Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ,
            Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ,
            .prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
              CryptoVerification.E2E.Costed.smQT),
            .prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
              CryptoVerification.E2E.Costed.smQT)] :=
          .cons (unliftVal (Pt := Pt) imVal)
            (.cons (unliftVal (Pt := Pt) dVal)
              (.cons (unliftVal (Pt := Pt) argV) (.cons (unliftVal (Pt := Pt) argV) .nil)))
        have hLiftρ : Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftEnv (Pt := Pt) ρE =
            .cons imVal (.cons dVal (.cons argV (.cons argV .nil))) := by
          simp only [ρE, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftEnv,
            liftVal_unliftVal]
        have hEvE := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr_eval (Pt := Pt)
          (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt)
            (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
            (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))) ρE
        rw [hLiftρ, hFilt] at hEvE
        have hSqE : (Expr.snd (.snd (.var (.succ (.succ .zero)))) :
            Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
              _ CryptoVerification.E2E.Costed.smQT).eval ρE =
            CryptoVerification.E2E.Costed.smQenc (St := GhostState Bytes) (.inl sqL) := by
          dsimp only [ρE, Expr.eval, env_get_zero, env_get_succ]
          dsimp only [argV]
          rw [unliftVal_prod_snd, unliftVal_prod_snd]; dsimp only
          exact unliftVal_smQenc_eq (.inl sqL)
        have hNo := filterSmQueryE_eval_nonCorr (S := S) (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero))))) ρE sqL hSqE b
        cases hF : (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt)
            (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
            (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))).eval ρE with
        | none => rw [hF] at hEvE; cases hEvE
        | some sqE' =>
            rw [hF] at hEvE
            have hSqEq : liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.smQT) sqE' = sq' := by
              cases hEvE; rfl
            rw [hEqCr] at hSqEq
            rcases sqE' with tr' | (ch' | (dl' | (ij' | cr')))
            · cases hSqEq
            · cases hSqEq
            · cases hSqEq
            · cases hSqEq
            · have hCrEq : cr' = b := by cases hSqEq; rfl
              subst hCrEq; exact hNo hF
      rw [lowerPrefixOpC_bind]
      simp only [Comp.eval, simulateQ_bind]
      refine (isQueryBoundP_bind (n := 0) (m := 0) ?_ (fun _ _ => hRetZero _ _)).mono (by omega)
      dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.forwardExtSmC,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseSumV,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp,
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp,
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castExpr,
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionTag,
        Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
        Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
      rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
      dsimp only [Comp.eval, Expr.eval, env_get_zero]
      rcases sq' with tr' | (ch' | (dl' | (ij' | cr')))
      · exact lowerPrefixOpC_queryBind_noCorr MP hw0 _root_.ReductionDsl.E2ESessionTag.tr _ _
          (by simp [isCorrSessDomain, modelE, Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid]) _ rfl
      · rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
        dsimp only [Comp.eval, Expr.eval, env_get_zero]
        exact lowerPrefixOpC_queryBind_noCorr MP hw0 _root_.ReductionDsl.E2ESessionTag.ch _ _
          (by simp [isCorrSessDomain, modelE, Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid]) _ rfl
      · rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl,
          lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
        dsimp only [Comp.eval, Expr.eval, env_get_zero]
        exact lowerPrefixOpC_queryBind_noCorr MP hw0 _root_.ReductionDsl.E2ESessionTag.dl _ _
          (by simp [isCorrSessDomain, modelE, Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid]) _ rfl
      · rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl,
          lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl,
          lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
        dsimp only [Comp.eval, Expr.eval, env_get_zero]
        exact lowerPrefixOpC_queryBind_noCorr MP hw0 _root_.ReductionDsl.E2ESessionTag.ij _ _
          (by simp [isCorrSessDomain, modelE, Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid]) _ rfl
      · exact False.elim (hNotCr cr' rfl)

private theorem liftE_pair_var0_fst {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {e2 : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b}
    {x : a.denote} {ρ : Env Γ} {p : (Ty.prod a b).denote}
    (hp : p ∈ support ((liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))
      (.pair (.var .zero) e2)).eval (.cons x ρ))) :
    p.1 = x :=
  liftE_pair_fst_of_qFree MP hw0 (.var .zero) e2 rfl (.cons x ρ) p hp

set_option maxHeartbeats 400000 in
private theorem extSmStepC_corr_eval {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (nInst qTot k' : ℕ) (initCorr : Bool)
    (drvV : (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)).denote)
    (party : _root_.CryptoGames.Party) :
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    let argV : (liftTy (Pt := Pt) (.prod .nat (.prod
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        CryptoVerification.E2E.Costed.smQT))).denote :=
      (k', (drvV, smQenc (St := GhostState Bytes) (.inr party)))
    let extBody := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.extSmStepC (S := S) (ℓ := ℓ) (Pt := Pt)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (Γ := [.prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
          CryptoVerification.E2E.Costed.smQT)])
        nInst qTot qTot (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
    let mExt := simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
      ((lowerPrefixOpC ℓ Pt MP w hw0 extBody).eval (.cons argV .nil))
    mExt.IsQueryBoundP isNonCorrSessDomain 0 ∧
    ∀ q ∈ support (trackCorrFlag (P := P_hon) initCorr mExt),
      q.2 = if q.1.1.2.2.isSome then true else initCorr := by
  intro P_hon argV extBody mExt
  let Φ₂ : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon)
      (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
        (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))).denote → Prop :=
    fun m =>
      m.IsQueryBoundP isNonCorrSessDomain 0 ∧
      ∀ q ∈ support (trackCorrFlag (P := P_hon) initCorr m),
        q.2 = if q.1.1.2.2.isSome then true else initCorr
  have hBind0 : ∀ {β : Type} (m₀ : OracleComp (unifSpec + specAnsPred _ P_hon) β) k,
      m₀.IsQueryBoundP isSessDomain 0 → (∀ x, Φ₂ (k x)) → Φ₂ (m₀ >>= k) := by
    intro β m₀ k hm0 hk
    have hmNC : m₀.IsQueryBoundP isNonCorrSessDomain 0 :=
      isQueryBoundP_mono_pred hm0 (fun q hq => by
        rcases q with _ | (_ | (_ | _)) <;> simp [isNonCorrSessDomain, isSessDomain] at hq ⊢) le_rfl
    have hmCr : m₀.IsQueryBoundP (isCorrSessDomain (P := P_hon)) 0 :=
      isQueryBoundP_mono_pred hm0 (fun q hq => by
        rcases q with _ | (_ | (_ | _)) <;> simp [isCorrSessDomain, isSessDomain] at hq ⊢) le_rfl
    refine ⟨(isQueryBoundP_bind hmNC (fun x _ => (hk x).1)).mono (by omega), fun q hq => ?_⟩
    rw [trackCorrFlag_bind, trackCorrFlag_eq_init_of_noCorr initCorr hmCr, bind_map_left,
      mem_support_bind_iff] at hq
    obtain ⟨x, _, hqx⟩ := hq
    exact (hk x).2 q hqx
  have hRetNone : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))}
      (e2 : Expr (KO ℓ MP) Γ' _) (ρ' : Env Γ'),
      Φ₂ (simulateQ (restrictAnsPred P_hon)
        ((lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.pair (.pair .none (.pair .none .none)) e2))).eval ρ')) := by
    intro Γ' e2 ρ'
    obtain ⟨hNC0, hCr0⟩ := hNoSessImpl_helper (liftE_noSessQ MP hw0 (.pair (.pair .none (.pair .none .none)) e2) ρ')
    refine ⟨by exact hNC0, fun q hq => ?_⟩
    change q ∈ support (trackCorrFlag initCorr (simulateQ (restrictAnsPred P_hon)
      ((liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))
        (.pair (.pair .none (.pair .none .none)) e2)).eval ρ'))) at hq
    rw [trackCorrFlag_eq_init_of_noCorr initCorr hCr0, support_map, Set.mem_image] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    have hrRaw := mem_support_of_mem_support_simulateQ _ _ hr
    have hFst := liftE_pair_fst_of_qFree MP hw0 (.pair .none (.pair .none .none)) e2 rfl ρ' r hrRaw
    rw [hFst]; rfl
  change Φ₂ mExt
  dsimp only [mExt, extBody, Computational.Proofs.E2E.Dsl.StartAndExtSm.extSmStepC,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.letV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseOptV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp]
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl]
  dsimp only [Comp.eval, Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar,
    Expr.eval, Expr.v0, env_get_zero, Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk]
  rw [pure_bind]
  refine lowerPrefixOpC_ite_closed MP hw0 Φ₂ hBind0 _ _ _ _ (hRetNone _ _) ?_
  refine lowerPrefixOpC_caseOpt_closed MP hw0 Φ₂ hBind0 _ _ _ _ (hRetNone _ _) fun dVal => ?_
  refine lowerPrefixOpC_caseOpt_closed MP hw0 Φ₂ hBind0 _ _ _ _ (hRetNone _ _) fun imVal => ?_
  refine lowerPrefixOpC_ite_closed MP hw0 Φ₂ hBind0 _ _ _ _ (hRetNone _ _) ?_
  let ΓF : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ)) :=
    [Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ,
      Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ,
      .prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        CryptoVerification.E2E.Costed.smQT),
      .prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
        CryptoVerification.E2E.Costed.smQT)]
  have hQFilt : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP)
      (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (Γ := ΓF)
        (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt)
          (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero))))))) = true :=
    qFree_of_isPure_loc (SessG ℓ) _
      (isPure_liftE2E_aux _ (exprOps_isInl_filterSmQueryE_loc
        (Γ := ΓF) (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))
        (by dsimp [ExprOps]) (by dsimp [ExprOps]) (by dsimp [ExprOps])))
  rw [lowerPrefixOpC_caseOpt_of_qFree _ _ _ _ _ _ _ _ hQFilt]
  dsimp only [Comp.eval]
  have hArgEta : (argV.1, argV.2.1, argV.2.2) = argV := rfl
  rw [hArgEta]
  have hFiltCr : (Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr (Pt := Pt) (Γ := ΓF)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero))))))).eval
        (.cons imVal (.cons dVal (.cons argV (.cons argV .nil)))) =
      some (.inr (.inr (.inr (.inr (_root_.ReductionDsl.partyToBool party))))) := by
    let ρE : Env [Computational.Proofs.E2E.Dsl.M3Interfaces.e2eInstMetaTy S ℓ,
        Computational.Proofs.E2E.Dsl.M3Interfaces.e2eModelInstTy S ℓ,
        .prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
          CryptoVerification.E2E.Costed.smQT),
        .prod .nat (.prod (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ)
          CryptoVerification.E2E.Costed.smQT)] :=
      .cons (unliftVal (Pt := Pt) imVal)
        (.cons (unliftVal (Pt := Pt) dVal)
          (.cons (unliftVal (Pt := Pt) argV) (.cons (unliftVal (Pt := Pt) argV) .nil)))
    have hLiftρ : Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftEnv (Pt := Pt) ρE =
        .cons imVal (.cons dVal (.cons argV (.cons argV .nil))) := by
      simp only [ρE, Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftEnv,
        liftVal_unliftVal]
    have hEvE := Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr_eval (Pt := Pt)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))) ρE
    rw [hLiftρ] at hEvE
    have hSqE : (Expr.snd (.snd (.var (.succ (.succ .zero)))) :
        Expr (CryptoVerification.E2E.Costed.e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          _ CryptoVerification.E2E.Costed.smQT).eval ρE =
        CryptoVerification.E2E.Costed.smQenc (St := GhostState Bytes) (.inr party) := by
      dsimp only [ρE, Expr.eval, env_get_zero, env_get_succ]
      dsimp only [argV, Prod.snd]
      rw [unliftVal_prod_snd, unliftVal_prod_snd]; dsimp only
      change unliftVal (liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.smQT) (CryptoVerification.E2E.Costed.smQenc (St := GhostState Bytes) (.inr party))) = _
      exact unliftVal_liftVal (Pt := Pt) (t := CryptoVerification.E2E.Costed.smQT)
        (CryptoVerification.E2E.Costed.smQenc (St := GhostState Bytes) (.inr party))
    have hF : (Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE (S := S) (Pt := Pt)
        (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (.var (.succ .zero)) (.var .zero) (.snd (.snd (.var (.succ (.succ .zero)))))).eval ρE =
        some (.inr (.inr (.inr (.inr (_root_.ReductionDsl.partyToBool party))))) := by
      unfold Computational.Proofs.E2E.Dsl.StartAndExtSm.filterSmQueryE
      dsimp only [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eLet,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.eCaseSum,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
        Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk, Expr.eval, env_get_zero, env_get_succ]
      dsimp only [Expr.eval] at hSqE; rw [hSqE]; rfl
    rw [hEvE, hF]; rfl
  rw [hFiltCr]
  rw [lowerPrefixOpC_bind]
  simp only [Comp.eval, simulateQ_bind]
  dsimp only [Computational.Proofs.E2E.Dsl.StartAndExtSm.forwardExtSmC,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.caseSumV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.bindV,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v,
    Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext.wk,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionComp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castComp,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.castExpr,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftSessionTag,
    Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux.liftE2EExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftVar]
  rw [lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl,
    lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl,
    lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl,
    lowerPrefixOpC_caseSum_of_qFree _ _ _ _ _ _ _ _ rfl]
  dsimp only [Comp.eval, Expr.eval, env_get_zero]
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl]
  dsimp only [Comp.eval, Expr.eval, env_get_zero]
  rw [simulateQ_bind]
  simp only [simulateQ_pure, bind_assoc, pure_bind]
  rw [simulateQ_lowerPrefixOpC_crQuery_var0 MP hw0 (_root_.ReductionDsl.partyToBool party), bind_map_left]
  refine ⟨?_, fun q hq => ?_⟩
  · rw [isQueryBoundP_query_bind_iff]
    refine ⟨Or.inl (by simp [isNonCorrSessDomain]), fun a => ?_⟩
    exact (hNoSessImpl_helper (liftE_noSessQ MP hw0 (.pair (.var .zero) _) _)).1
  · rw [trackCorrFlag_bind, trackCorrFlag_query_corr, bind_assoc, mem_support_bind_iff] at hq
    obtain ⟨a, _, hq2⟩ := hq
    rw [pure_bind] at hq2; dsimp only at hq2
    change q ∈ support (trackCorrFlag (if a.val.isSome then true else initCorr) (simulateQ (restrictAnsPred P_hon)
      ((liftE (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)) _).eval _))) at hq2
    rw [trackCorrFlag_eq_init_of_noCorr _ (hNoSessImpl_helper (liftE_noSessQ MP hw0 _ _)).2,
      support_map, Set.mem_image] at hq2
    obtain ⟨r, hr, rfl⟩ := hq2
    have hrRaw := mem_support_of_mem_support_simulateQ _ _ hr
    have hFst := liftE_pair_var0_fst MP hw0 hrRaw
    rw [hFst]

set_option maxHeartbeats 400000 in
/-- **Stage-2 Forward-Secrecy & `trackCorrFlag` step theorem on `R.handlePostP`**:
Given `k < nInst`, `nInst + 1 ≤ 2^(w-2)`, and `HndlAdvResBounded`'s corruption check on `gq`:
1. Either `corr k = false` OR `R.handlePostP` makes `0` non-`corr` `SessGA` queries (discharging the
   FS-guard non-abort premise of `hndlPrefixWrap_honest_phases`!).
2. For every `p ∈ support (trackCorrFlag (corr k) (evalRAMPhase R.handlePostP ...))`,
   `p.2 = (targetCorrNext corr gq (ws.game.decR gq p.1.1)) k`! -/
private theorem r_handlePost_fs_trackCorr {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hk_lt : k < min qStart (min (min b.q_on b.q_total) S.N_send_tot))
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (m' : ℕ) (gq : (BhG S ℓ).Domain)
    (snap0 : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (corr : ℕ → Bool)
    (hLen : (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n)
    (hm : m' < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hI2 : hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m' + 1) snap0 s)
    (hR2 : hndlPrefixReach2 S ℓ qep n b qStart qs (m' + 1) s)
    (hCorrOk : targetCorrOk corr gq) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    let mR := simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game gq) snap0 (BitCodec.encode gq))
    (corr k = false ∨ mR.IsQueryBoundP isNonCorrSessDomain 0) ∧
    ∀ p ∈ support (trackCorrFlag (P := P_hon) (corr k) mR),
      p.2 = (targetCorrNext corr gq (ws.game.decR gq p.1.1)) k := by
  intro R ws P_hon mR
  let hw0 := hwPos hWin
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let impl := restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon ∘ₛ e.impl
  have hAnsIn := (support_wireEval_mprimSessHonestBoth_loc (qep := qep) (n := n) (MP := MP)
    hWin hLaw hPtW hP hSpqr).1
  have hCoup := phaseOKG_coup w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) _ _ _ _ _ _ _ _ _
    (pack.hCoupPost m' gq snap0 s hLen hm hI2 hR2) impl hAnsIn
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hCoup
  let snap0R : RAMSnapshot R.r := snap0
  have hLHS : mR = simulateQ impl (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0))
      w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) snap0R
      (BitCodec.encode gq)) := by
    change simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game gq) snap0R (BitCodec.encode gq)) = _
    rw [evalRAMPhase_transport e]; simp [impl, QueryImpl.simulateQ_compose]
  have hRHS : simulateQ impl (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil))) =
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (Rp'.handlePost.eval (.cons s (.cons (Cd.qenc gq) .nil))) := by
    simp only [impl, QueryImpl.simulateQ_compose]
    rw [wireIso_prefixWireBij_impl_eq_wireBridge MP hw0, wireBridge_sound]
  -- Reduce both goals across `hCoup` to `mRp := simulateQ (restrictAnsPred P_hon) (Rp'.handlePost.eval ...)`
  let mRp := simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
    (Rp'.handlePost.eval (.cons s (.cons (Cd.qenc gq) .nil)))
  suffices hGoal :
      (corr k = false ∨ mRp.IsQueryBoundP isNonCorrSessDomain 0) ∧
      ∀ p ∈ support (trackCorrFlag (P := P_hon) (corr k) mRp),
        p.2 = (targetCorrNext corr gq (Cd.rdec gq p.1.1)) k by
    refine ⟨?_, fun p hp => ?_⟩
    · rcases hGoal.1 with hF | hQB
      · exact Or.inl hF
      · right
        let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := _root_.MainSecurity.OracleRangeCodec.codec
        have hCoupR : Coup
            (fun p q => p.1 = BitCodec.encode (ws.game.decR gq p.1) ∧
              ws.game.decR gq p.1 = q.1 ∧ hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m' p.2 q.2)
            (OptionT.lift (simulateQ impl (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0))
              w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) snap0R
              (BitCodec.encode gq))))
            (OptionT.lift (simulateQ impl ((fun p => (Cd.rdec gq p.1, p.2)) <$>
              wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil))))) := hCoup
        rw [hLHS, isQueryBoundP_of_coup_lift_loc hCoupR, simulateQ_map,
          OracleComp.isQueryBoundP_map_iff, hRHS]
        exact hQB
    · rw [hLHS] at hp
      let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := _root_.MainSecurity.OracleRangeCodec.codec
      have hCoupR : Coup
          (fun p q => p.1 = BitCodec.encode (ws.game.decR gq p.1) ∧
            ws.game.decR gq p.1 = q.1 ∧ hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m' p.2 q.2)
          (OptionT.lift (simulateQ impl (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0))
            w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) snap0R
            (BitCodec.encode gq))))
          (OptionT.lift (simulateQ impl ((fun p => (Cd.rdec gq p.1, p.2)) <$>
            wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil))))) := hCoup
      have hCTr := coup_trackCorrFlag (corr k) hCoupR
      obtain ⟨q, hq, hRel, hCEq⟩ := exists_right_of_coup_lift hCTr hp
      rw [simulateQ_map, trackCorrFlag_map, hRHS, support_map, Set.mem_image] at hq
      obtain ⟨⟨v, c'⟩, hvc, hEqQ⟩ := hq
      cases hEqQ
      have hDec : ws.game.decR gq p.1.1 = Cd.rdec gq v.1 := hRel.2.1
      rw [hCEq, hDec]
      exact hGoal.2 (v, c') hvc
  -- Strip `hndlPrefixRedGuarded` + `guardPurePrefixRed2` + `compUnInl` + `Comp.inlR` without casts
  refine hndlPrefixRedGuarded_handlePost_F S ℓ MP qep w hw0 b qStart qDR qInst k (Cd.qenc gq)
    (fun σ m =>
      let mC := simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon) m
      (corr k = false ∨ mC.IsQueryBoundP isNonCorrSessDomain 0) ∧
      ∀ p ∈ support (trackCorrFlag (P := P_hon) (corr k) mC),
        p.2 = (targetCorrNext corr gq (Cd.rdec gq p.1.1)) k)
    (fun _ => by
      simp only [simulateQ_pure, trackCorrFlag_pure]
      refine ⟨Or.inr (OracleComp.isQueryBoundP_pure _ _ 0), fun p hp => ?_⟩
      rw [support_pure, Set.mem_singleton_iff] at hp; subst hp
      rcases gq with _ | ⟨_, _ | _⟩ <;> rfl)
    (fun s₀ => ?_) s
  dsimp only
  let PostP : OracleComp (unifSpec + (MPrimG ℓ Pt + SessG ℓ))
      ((e2eTargetGameCodec S ℓ Pt).R.prod (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
        (haltedPrefixSubs S ℓ MP b qStart))).denote → Prop :=
    fun m =>
      (corr k = false ∨
        (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon) m).IsQueryBoundP
          isNonCorrSessDomain 0) ∧
      ∀ p ∈ support (trackCorrFlag (P := P_hon) (corr k)
          (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon) m)),
        p.2 = (targetCorrNext corr gq (Cd.rdec gq p.1.1)) k
  have hCloseZeroC : ∀ {Γ₀ : List (Ty (atomicSig ℓ Pt))}
      {c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (e2eSessionTargetIface ℓ Pt) Γ₀
        ((e2eTargetGameCodec S ℓ Pt).R.prod (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
          (haltedPrefixSubs S ℓ MP b qStart)))}
      {ρ : Env Γ₀},
      c.queries (fun _ => 1) (fun _ => 0) = 0 →
      (∀ r : ((e2eTargetGameCodec S ℓ Pt).R.prod (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy
          (haltedPrefixSubs S ℓ MP b qStart))).denote,
        (targetCorrNext corr gq (Cd.rdec gq r.1)) k = corr k) →
      PostP ((lowerPrefixOpC ℓ Pt MP w hw0 c).eval ρ) := by
    intro Γ₀ c ρ hq hTC
    obtain ⟨hNC0, hCr0⟩ := hNoSessImpl_helper (lowerPrefixOpC_noSessQ_of_queries_zero MP hw0 c ρ hq)
    refine ⟨Or.inr hNC0, fun p hp => ?_⟩
    rw [trackCorrFlag_eq_init_of_noCorr (corr k) hCr0, support_map, Set.mem_image] at hp
    obtain ⟨r, _, rfl⟩ := hp
    exact (hTC r).symm
  have hMinK : min k nInst = k := Nat.min_eq_left (le_of_lt hk_lt)
  change PostP ((lowerPrefixOpC ℓ Pt MP w hw0
    (prefixHandlePostHalted (haltedPrefixSubs S ℓ MP b qStart)
      (onlineClampedBudget b) qStart qInst qep
      (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))))).eval
    (.cons s₀ (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)))
  dsimp only [prefixHandlePostHalted]
  rcases gq with (kq | ctl) | ⟨i, sq⟩
  · have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq)) =
        .inl (.inl (_root_.ReductionDsl.keyIndQenc kq)) := by
      rw [e2eTargetGameCodecSat_qenc_inl]
    rw [hqEq, lowerPrefixOpC_caseSum_v1_eval]
    dsimp only
    rw [lowerPrefixOpC_caseSum_v0_eval]
    dsimp only
    refine hCloseZeroC ?_ (fun _ => rfl)
    exact Computational.Proofs.E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC_queries
      (haltedPrefixSubs S ℓ MP b qStart) _ _ _ _
  · cases ctl with
    | startDR sid =>
        have hqEq : (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr (.startDR sid))) =
            .inl (.inr (_root_.ReductionDsl.sidV sid)) := by
          rw [e2eTargetGameCodecSat_qenc_inl]; rfl
        rw [hqEq, lowerPrefixOpC_caseSum_v1_eval]
        dsimp only
        rw [lowerPrefixOpC_caseSum_v0_eval]
        dsimp only
        refine hCloseZeroC ?_ (fun _ => rfl)
        simp only [Comp.queries,
          (haltedPrefixSubs S ℓ MP b qStart).localStartHaltedC_queries,
          Nat.add_zero]
  · by_cases hik : i = k
    · subst hik
      have hSatK : min i (2 ^ (w - 2)) = i := Nat.min_eq_left (by omega)
      rw [e2eTargetGameCodecSat_qenc_inr, hSatK, lowerPrefixOpC_caseSum_v1_eval]
      dsimp only
      rw [lowerPrefixOpC_ite_eqN_eval_pos MP hw0]
      swap; · rfl
      swap; · rfl
      swap; · exact hMinK.symm
      rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree _ _ _ _ _ _ rfl]
      dsimp only [PostP, Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ]
      simp only [simulateQ_bind, simulateQ_pure]
      rw [haltedPrefixSubs_extSmStepC_eval S ℓ MP w hw0 b qStart]
      swap; · rfl
      swap; · rfl
      swap; · rfl
      dsimp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
      let postFn : (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
            (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))).denote →
          ((e2eTargetGameCodecSat S ℓ Pt w).R.prod
            (Computational.Proofs.E2E.Dsl.PrefixRedHalted.drvHaltedTy (haltedPrefixSubs S ℓ MP b qStart))).denote :=
        fun p => (Sum.inr p.1, (p.2, s₀.2))
      rcases sq with sqL | party
      · have hPostNoCorr : ∀ (m : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))).denote),
            m.IsQueryBoundP (isCorrSessDomain (P := P_hon)) 0 →
            (corr i = false ∨
              (m >>= fun p => pure (postFn p)).IsQueryBoundP isNonCorrSessDomain 0) ∧
            ∀ p ∈ support (trackCorrFlag (P := P_hon) (corr i) (m >>= fun p => pure (postFn p))),
              p.2 = (targetCorrNext corr (.inr ⟨i, .inl sqL⟩) (Cd.rdec (.inr ⟨i, .inl sqL⟩) p.1.1)) i := by
          intro m hNoCr
          have hMapEq : (m >>= fun p => pure (postFn p)) = postFn <$> m := by
            rw [map_eq_bind_pure_comp]; rfl
          refine ⟨Or.inl hCorrOk, fun p hp => ?_⟩
          rw [hMapEq, trackCorrFlag_map, trackCorrFlag_eq_init_of_noCorr (corr i) hNoCr,
            Functor.map_map, support_map, Set.mem_image] at hp
          obtain ⟨_, _, rfl⟩ := hp; rfl
        exact hPostNoCorr _ (extSmStepC_noCorr_eval S ℓ MP w hw0 nInst b_on.q_total (min i nInst) s₀.1 sqL)
      · have hPostCorr : ∀ (m : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
              (Computational.Proofs.E2E.Dsl.E2EStateRepr.e2eDrvStateTy S ℓ))).denote),
            (m.IsQueryBoundP isNonCorrSessDomain 0 ∧
              ∀ q ∈ support (trackCorrFlag (P := P_hon) (corr i) m),
                q.2 = if q.1.1.2.2.isSome then true else corr i) →
            (corr i = false ∨
              (m >>= fun p => pure (postFn p)).IsQueryBoundP isNonCorrSessDomain 0) ∧
            ∀ p ∈ support (trackCorrFlag (P := P_hon) (corr i) (m >>= fun p => pure (postFn p))),
              p.2 = (targetCorrNext corr (.inr ⟨i, .inr party⟩) (Cd.rdec (.inr ⟨i, .inr party⟩) p.1.1)) i := by
          intro m hCr
          have hMapEq : (m >>= fun p => pure (postFn p)) = postFn <$> m := by
            rw [map_eq_bind_pure_comp]; rfl
          refine ⟨Or.inr ?_, fun p hp => ?_⟩
          · rw [hMapEq, HndlPrefixFsGuardExec.isQueryBoundP_map_iff]; exact hCr.1
          · rw [hMapEq, trackCorrFlag_map, support_map, Set.mem_image] at hp
            obtain ⟨q, hq, rfl⟩ := hp
            have hq2 := hCr.2 q hq
            have hTarget : (targetCorrNext corr (.inr ⟨i, .inr party⟩)
                (Cd.rdec (.inr ⟨i, .inr party⟩) (Sum.inr q.1.1))) i =
                if q.1.1.2.2.isSome then true else corr i := by
              change (targetCorrNext corr (.inr ⟨i, .inr party⟩) (q.1.1.2.2.map id)) i = _
              cases q.1.1.2.2 <;> simp [targetCorrNext]
            exact hq2.trans hTarget.symm
        exact hPostCorr _ (extSmStepC_corr_eval S ℓ MP w hw0 nInst b_on.q_total (min i nInst) (corr i) s₀.1 party)
    · have hNeSat : min i (2 ^ (w - 2)) ≠ min k nInst := by
        rw [hMinK]
        intro hEq
        by_cases hi : i ≤ 2 ^ (w - 2)
        · rw [Nat.min_eq_left hi] at hEq; exact hik hEq
        · rw [Nat.min_eq_right (by omega)] at hEq; omega
      rw [e2eTargetGameCodecSat_qenc_inr, lowerPrefixOpC_caseSum_v1_eval]
      dsimp only
      rw [lowerPrefixOpC_ite_eqN_eval_neg MP hw0]
      swap; · rfl
      swap; · rfl
      swap; · exact hNeSat
      refine hCloseZeroC ?_ (fun r => ?_)
      · simp only [Comp.queries,
          (haltedPrefixSubs S ℓ MP b qStart).haltedStepLocalSmC_queries,
          Nat.add_zero]
      · cases sq with
        | inl _ => rfl
        | inr _ =>
            cases Cd.rdec (.inr ⟨i, .inr _⟩) r.1 with
            | none => rfl
            | some _ => dsimp only [targetCorrNext]; rw [Function.update_of_ne (Ne.symm hik)]

private theorem support_simMPrim_subset_gsupp {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_b : ModelPrimBundle ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP_mp : CryptoWellFormedPrimitivesδ (mpArgsOfBundle MP_b).P)
    (hSpqr_mp : SpqrOutBounded (mpArgsOfBundle MP_b).P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt (mpArgsOfBundle MP_b) w (hwPos hWin)) Γ t)
    (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ support (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
      (simulateQ ((mpArgsOfBundle MP_b).sim (SessG ℓ)) (cm.eval ρ)))) :
    v ∈ gsupp (prefixLiftIface ℓ Pt (mpArgsOfBundle MP_b) w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n (mpArgsOfBundle MP_b) hWin hLaw hPtW hP_mp hSpqr_mp).A
      (wireEval cm ρ) := by
  have hPtLe : ∀ x : Pt, (BitCodec.encode x).length ≤ 512 :=
    let ⟨kw, hkw, hEq⟩ := hPtW; fun x => (hEq x).le.trans hkw
  let hP : CryptoWellFormedPrimitivesδ MP_b.P := hP_mp
  let hSpqr : SpqrOutBounded MP_b.P := hSpqr_mp
  let MP := mpArgsOfBundle MP_b
  let hw0 := hwPos hWin
  let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let impl := restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
  have hEq : simulateQ (evalMPrimHonest hPtLe MP_b hP hSpqr) (simulateQ impl (wireEval cm ρ)) =
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (MP.sim (SessG ℓ)) (cm.eval ρ)) := by
    dsimp only [impl]
    rw [QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose (evalMPrimHonest _ _ _ _),
      evalMPrimHonest_compose_restrictAnsPred hPtLe MP_b hP hSpqr,
      QueryImpl.simulateQ_compose, simMPrimAdv_eq_mpSim MP_b,
      wireIso_prefixWireBij_impl_eq_wireBridge MP hw0, wireBridge_sound]
  rw [← hEq] at hv
  have hv1 := mem_support_of_mem_support_simulateQ _ _ hv
  exact ((support_wireEval_mprimSessHonestBoth_loc (qep := qep) (n := n) (MP := MP)
    hWin hLaw hPtW hP_mp hSpqr_mp).2 (wireEval cm ρ) v hv1).1

private theorem coup_simMPrim_of_phaseOKG_and_pred {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_b : ModelPrimBundle ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP_mp : CryptoWellFormedPrimitivesδ (mpArgsOfBundle MP_b).P)
    (hSpqr_mp : SpqrOutBounded (mpArgsOfBundle MP_b).P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt (mpArgsOfBundle MP_b) w (hwPos hWin)) Γ t}
    {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    {Q : β → Prop}
    (hPhase : Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _)
      (prefixLiftQueryCodecSpecInst ℓ qep w n (mpArgsOfBundle MP_b) hWin hLaw hPtW hP_mp hSpqr_mp).A
      p fuel snap bs cm ρ m Rel)
    (hAll : ∀ z ∈ gsupp (prefixLiftIface ℓ Pt (mpArgsOfBundle MP_b) w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n (mpArgsOfBundle MP_b) hWin hLaw hPtW hP_mp hSpqr_mp).A
      (wireEval cm ρ), Q (m z)) :
    Coup (fun pr q => Rel pr q ∧ Q q)
      (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ ((mpArgsOfBundle MP_b).sim (SessG ℓ)) (cm.eval ρ)))) := by
  refine coup_strengthen_right (coup_simMPrim_of_phaseOKG hWin hLaw hPtW hP_mp hSpqr_mp hPhase) ?_
  intro q hq
  rw [support_map, Set.mem_image] at hq
  rcases hq with ⟨v, hv, rfl⟩
  exact hAll v (support_simMPrim_subset_gsupp hWin hLaw hPtW hP_mp hSpqr_mp cm ρ hv)

private theorem coup_simMPrim_of_phaseOK_and_pred {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP_b : ModelPrimBundle ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP_mp : CryptoWellFormedPrimitivesδ (mpArgsOfBundle MP_b).P)
    (hSpqr_mp : SpqrOutBounded (mpArgsOfBundle MP_b).P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt (mpArgsOfBundle MP_b) w (hwPos hWin)) Γ t}
    {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    {Q : β → Prop}
    (hPhase : Computational.Proofs.WordRAM.Compile.Transducer.PhaseOK w RAMMacros.none
      (@sEnc (atomicSig ℓ Pt) _)
      (prefixLiftQueryCodecSpecInst ℓ qep w n (mpArgsOfBundle MP_b) hWin hLaw hPtW hP_mp hSpqr_mp).A
      p fuel snap bs cm ρ m Rel)
    (hAll : ∀ z ∈ gsupp (prefixLiftIface ℓ Pt (mpArgsOfBundle MP_b) w (hwPos hWin))
      (prefixLiftQueryCodecSpecInst ℓ qep w n (mpArgsOfBundle MP_b) hWin hLaw hPtW hP_mp hSpqr_mp).A
      (wireEval cm ρ), Q (m z)) :
    Coup (fun pr q => Rel pr q ∧ Q q)
      (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none p fuel snap bs))))
      (OptionT.lift (m <$> simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ ((mpArgsOfBundle MP_b).sim (SessG ℓ)) (cm.eval ρ)))) := by
  refine coup_strengthen_right (coup_simMPrim_of_phaseOK hWin hLaw hPtW hP_mp hSpqr_mp hPhase) ?_
  intro q hq
  rw [support_map, Set.mem_image] at hq
  rcases hq with ⟨v, hv, rfl⟩
  exact hAll v (support_simMPrim_subset_gsupp hWin hLaw hPtW hP_mp hSpqr_mp cm ρ hv)

private theorem hndlBhGoodAns_of_tight {w : ℕ} {S : Setup} {ℓ : ℕ} {b : QueryBudget} {qStart : ℕ}
    {q : (BhG S ℓ).Domain} {a : (BhG S ℓ).Range q}
    (h : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) q a ∧ BhAnsWordWFSat w S ℓ q a) :
    hndlBhGoodAns w S ℓ b qStart q a :=
  ⟨h.1.trans (Nat.add_le_add_left (bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart q) _), h.2⟩

private theorem hndlBhGoodAns_revealDhSecrets {w : ℕ} {S : Setup} {ℓ : ℕ} {b : QueryBudget}
    {qStart : ℕ} {a : (BhG S ℓ).Range (.inl (.inl .revealDhSecrets))}
    (hLen : (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
      (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets))) a).length ≤
      hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets))) :
    hndlBhGoodAns w S ℓ b qStart (.inl (.inl .revealDhSecrets)) a := by
  refine ⟨?_, trivial⟩
  unfold ShortAnsAt
  rw [bhGA_encode_sigma_eq S ℓ (.inl (.inl .revealDhSecrets)) a, List.length_append]
  exact Nat.add_le_add_left hLen _

/-- Restricted Stage-1 loop on `RAMSnapshot numRegs` operating directly on
`simulateQ (restrictAnsPred P_bh) oa` (handling `.revealDhSecrets` via `revDhPreProg` and all
other queries via `R.handlePreP`). -/
private noncomputable def runProjStage1Res {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    OracleComp (unifSpec + specAnsPred (BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) Bool →
      ℕ → RAMSnapshot numRegs →
      OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (PrefixCtx × RAMTransducerMid (specAnsPred (BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) Bool numRegs) :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let ws := prefixWire S ℓ Pt
  let nIO := sessionIOBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let P_bh := hndlBhGoodAns w S ℓ b qStart
  let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
  fun X fuel snap =>
    OracleComp.construct
      (fun bOut => fun _ s =>
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD s [bOut]) >>=
        fun pr => pure (ws.cCh.decodeOut pr.1, .done bOut pr.2))
      (fun q mx r => fun f s =>
        match q with
        | .inl u =>
            liftM (OracleSpec.query (spec := unifSpec +
              specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) (.inl u)) >>=
              fun v => r v f s
        | .inr gq =>
            match f with
            | 0 =>
                simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD s
                    [false]) >>=
                fun pr => pure (ws.cCh.decodeOut pr.1, .done false pr.2)
            | f' + 1 =>
                simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                  (if isRevealDhSecretsQ gq then
                    evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                      (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
                      (stepFuel w R.tPre R.tPreK ws.game gq) s (BitCodec.encode gq)
                  else
                    evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                      R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) s (BitCodec.encode gq)) >>=
                fun pr =>
                  match pr.1 with
                  | true :: chBits =>
                      pure (ws.cCh.decodeOut chBits, .paused gq pr.2 mx)
                  | false :: respBits =>
                      @dite _ (P_bh gq (ws.game.decR gq respBits))
                        (Classical.propDecidable _)
                        (fun h => r ⟨ws.game.decR gq respBits, h⟩ f' pr.2)
                        (fun _ => pure (ws.cCh.decodeOut [], .done false pr.2))
                  | [] =>
                      pure (ws.cCh.decodeOut [], .done false pr.2))
      X fuel snap

private noncomputable def eval1ProjRes {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k qTot : ℕ)
    (X : OracleComp (unifSpec + specAnsPred (BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) Bool) :
    OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (PrefixCtx × RAMTransducerMid (specAnsPred (BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) Bool numRegs) :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
      (RAMSnapshot.empty numRegs) []) >>= fun pr =>
  runProjStage1Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k X qTot pr.2

/-- Restricted Stage-2 loop on `RAMSnapshot numRegs` operating directly on
`simulateQ (restrictAnsPred P_bh) oa` (handling `.revealDhSecrets` via `revDhPostProg` and all
other queries via `R.handlePostP`). -/
private noncomputable def runProjStage2Res {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    OracleComp (unifSpec + specAnsPred (BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) Bool →
      ℕ → RAMSnapshot numRegs →
      OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (Bool × RAMSnapshot numRegs) :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let ws := prefixWire S ℓ Pt
  let nIO := sessionIOBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let P_bh := hndlBhGoodAns w S ℓ b qStart
  let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
  fun X fuel snap =>
    OracleComp.construct
      (fun bOut => fun _ s => pure (bOut, s))
      (fun q _ r => fun f s =>
        match q with
        | .inl u =>
            liftM (OracleSpec.query (spec := unifSpec +
              specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon) (.inl u)) >>=
              fun v => r v f s
        | .inr gq =>
            match f with
            | 0 => pure (false, s)
            | f' + 1 =>
                simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                  (if isRevealDhSecretsQ gq then
                    evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                      (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
                      (stepFuel w R.tPost R.tPostK ws.game gq) s (BitCodec.encode gq)
                  else
                    evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                      R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) s (BitCodec.encode gq)) >>=
                fun pr =>
                  @dite _ (P_bh gq (ws.game.decR gq pr.1))
                    (Classical.propDecidable _)
                    (fun h => r ⟨ws.game.decR gq pr.1, h⟩ f' pr.2)
                    (fun _ => pure (false, pr.2)))
      X fuel snap

private noncomputable def eval2ProjRes {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k qTot : ℕ) (flip : Bool)
    (m : RAMTransducerMid (specAnsPred (BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) Bool numRegs) :
    OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) Bool :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let ws := prefixWire S ℓ Pt
  let P_bh := hndlBhGoodAns w S ℓ b qStart
  let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
  match m with
  | .done bOut snap =>
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin snap
          [bOut, flip]) >>= fun pr =>
      pure (ws.cOut.decodeOut pr.1)
  | .paused gq snap cont =>
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes snap
          [flip]) >>= fun pr1 =>
      @dite _ (P_bh gq (ws.game.decR gq pr1.1))
        (Classical.propDecidable _)
        (fun h =>
          runProjStage2Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
            (cont ⟨ws.game.decR gq pr1.1, h⟩) qTot pr1.2 >>= fun pr2 =>
          simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin pr2.2
              [pr2.1, flip]) >>= fun pr3 =>
          pure (ws.cOut.decodeOut pr3.1))
        (fun _ => pure false)

/-- Projecting a Stage-1 computation via `stageOneAsProbComp` commutes with
`simulateQ (restrictAnsPred (SessHonestAns ℓ))`. -/
private def stageOneOfRes {ℓ : ℕ} :
    QueryImpl (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) ProbComp :=
  fun q => match q with
    | .inl u => liftM (OracleSpec.query (spec := unifSpec) u)
    | .inr sq => pure ⟨sessNoneDflt ℓ sq, sessNoneDflt_honest ℓ sq⟩

private theorem sessNoneDflt_eq_bhModelSmDefault (ℓ : ℕ) (sq : (SessGA ℓ).Domain) :
    sessNoneDflt ℓ sq = bhModelSmDefault sq := by
  rcases sq with (((_ | _) | _) | _) | _ <;> rfl

private theorem stageOneOfRes_compose_restrictAnsPred {ℓ : ℕ} :
    stageOneOfRes (ℓ := ℓ) ∘ₛ restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ) =
      QueryImpl.ofLift unifSpec ProbComp +
        (fun q => pure (bhModelSmDefault q) : QueryImpl (SessGA ℓ) ProbComp) := by
  funext t
  rcases t with u | sq
  · simp only [QueryImpl.compose, restrictAnsPred, QueryImpl.add_apply_inl,
      QueryImpl.ofLift_apply]
    rw [simulateQ_query_loc]; rfl
  · simp only [QueryImpl.compose, restrictAnsPred, QueryImpl.add_apply_inr,
      simulateQ_map, simulateQ_query_loc, stageOneOfRes, map_pure]
    exact congrArg pure (sessNoneDflt_eq_bhModelSmDefault ℓ sq)

private theorem stageOneAsProbComp_eq_stageOneOfRes {ℓ : ℕ} {α : Type}
    (c : OracleComp (unifSpec + SessGA ℓ) α) :
    stageOneAsProbComp c =
      simulateQ (stageOneOfRes (ℓ := ℓ))
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) c) := by
  unfold stageOneAsProbComp
  rw [← QueryImpl.simulateQ_compose, stageOneOfRes_compose_restrictAnsPred]

/-- Right-inverse to `simulateQ (restrictAnsPred (SessHonestAns ℓ))` on `SessAdv ℓ`: coerces any
unexpected out-of-predicate response to `sessNoneDflt ℓ q`, leaving honest paths unchanged. -/
private noncomputable def unRestrictSessImpl {ℓ : ℕ} :
    QueryImpl (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ))
      (OracleComp (unifSpec + SessGA ℓ)) :=
  fun q => match q with
    | .inl u => OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inl u)
    | .inr sq =>
        (fun a =>
          @dite _ (SessHonestAns ℓ sq a) (Classical.propDecidable _)
            (fun h => (⟨a, h⟩ : { r : (SessGA ℓ).Range sq // SessHonestAns ℓ sq r }))
            (fun _ => ⟨sessNoneDflt ℓ sq, sessNoneDflt_honest ℓ sq⟩)) <$>
          (OracleSpec.query (spec := unifSpec + SessGA ℓ) (.inr sq))

private noncomputable def unRestrictSess {ℓ : ℕ}
    (X : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) Bool) :
    OracleComp (unifSpec + SessGA ℓ) Bool :=
  simulateQ (unRestrictSessImpl (ℓ := ℓ)) X

private theorem simulateQ_restrictAnsPred_unRestrictSess {ℓ : ℕ}
    (X : OracleComp (unifSpec + specAnsPred (SessGA ℓ) (SessHonestAns ℓ)) Bool) :
    simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) (unRestrictSess X) = X := by
  unfold unRestrictSess
  induction X using OracleComp.inductionOn with
  | pure b => simp
  | query_bind q mx ih =>
      rcases q with u | sq
      · simp only [simulateQ_bind, simulateQ_spec_query, unRestrictSessImpl, restrictAnsPred]
        exact bind_congr ih
      · simp only [simulateQ_bind, simulateQ_spec_query, unRestrictSessImpl, simulateQ_map,
          restrictAnsPred, Functor.map_map]
        have hFun : (fun a : { r : (SessGA ℓ).Range sq // SessHonestAns ℓ sq r } =>
            @dite _ (SessHonestAns ℓ sq a.1) (Classical.propDecidable _)
              (fun h => (⟨a.1, h⟩ : { r : (SessGA ℓ).Range sq // SessHonestAns ℓ sq r }))
              (fun _ => ⟨sessNoneDflt ℓ sq, sessNoneDflt_honest ℓ sq⟩)) = id := by
          funext a; exact dite_pos_cls a.2
        rw [hFun, id_map]
        exact bind_congr ih

/-- Register-matched wrapper around `proj12` so `evalRAMPhase` on `hndlPrefixWrapTransducer`
and `proj12Wrap` share the exact syntactic register count `Rw.r` at `implicit` transparency. -/
private def proj12Wrap {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (s : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    RAMSnapshot numRegs :=
  proj12 s

set_option maxHeartbeats 800000 in
/-- Stage-2 loop factorization + invariant preservation for `hndlPrefixWrapTransducer`. -/
private theorem hndlPrefixWrap_factor_loop2 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (hk_lt : k < min qStart (min (min b.q_on b.q_total) S.N_send_tot))
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (corr : ℕ → Bool) (m : ℕ)
    (snap : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hm : m ≤ b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hBR : HndlAdvResBounded (hndlBhGoodAns w S ℓ b qStart) (sessionIOBound ℓ qep n) corr m
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) oa))
    (hI2 : hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m (proj12Wrap snap) s)
    (hR2 : hndlPrefixReach2 S ℓ qep n b qStart qs m s)
    (hMem : ∀ a ∈ snap.touched, a < pack.S_R)
    (hDF : RAMDataFits w snap.data)
    (hs7 : snap.data.regs s7 = if corr k then 1 else 0) :
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let P_bh := hndlBhGoodAns w S ℓ b qStart
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
            (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
            (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
          runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut oa m snap) =
      runProjStage2Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
        (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) m (proj12Wrap snap) ∧
    ∀ p ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut oa m snap)),
      ∃ m' ≤ qTot, ∃ s',
        hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m' (proj12Wrap p.2) s' ∧
        hndlPrefixReach2 S ℓ qep n b qStart qs m' s' ∧
        (∀ a ∈ p.2.touched, a < pack.S_R) := by
  intro qTot Rw ws P_bh P_hon
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hw0 : 0 < w := hwPos hWin
  have hHonSub : ∀ q a, P_hon q a → ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal q a :=
    mprimSessHonestBoth_imp_short S
  have hLay : LayoutOK (compNatFB nIO) (compNatHB nIO) 2 60 := by
    unfold LayoutOK compNatFB compNatHB; omega
  have hFitNIO : Fits w nIO :=
    lt_trans (by have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega) pack.hFitsSR
  have hHonPh := hndlPrefixWrap_honest_phases S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ
    b qStart qs k flip pack hSR_bank hNE hnDhIO
  induction oa using OracleComp.inductionOn generalizing corr m snap s with
  | pure bOut =>
      refine ⟨by simp [runRAMHandleLoop, runProjStage2Res, Prod.map], fun p hp => ?_⟩
      simp only [runRAMHandleLoop, OracleComp.construct_pure, simulateQ_pure, support_pure,
        Set.mem_singleton_iff] at hp
      subst hp; exact ⟨m, hm, s, hI2, hR2, hMem⟩
  | query_bind q mx ih =>
      rcases q with u | gq
      · have hBR' := hndlAdvResBounded_unpack_inl hBR
        refine ⟨?_, fun p hp => ?_⟩
        · dsimp only [runRAMHandleLoop, runProjStage2Res]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            OracleComp.construct_query_bind, construct_query_bind_spec, map_bind]
          exact bind_congr fun r => (ih r corr m snap s hm (hBR' r) hI2 hR2 hMem hDF hs7).1
        · dsimp only [runRAMHandleLoop] at hp
          rw [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_query_loc,
            mem_support_bind_iff] at hp
          rcases hp with ⟨r, _, hpr⟩
          exact (ih r corr m snap s hm (hBR' r) hI2 hR2 hMem hDF hs7).2 p hpr
      · obtain ⟨hPos, hLen, hCorrOk, hBR'⟩ := hndlAdvResBounded_unpack_inr hBR
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hs7Le : snap.data.regs s7 ≤ 1 := by rw [hs7]; cases corr k <;> decide
        have hStep :
            simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                  (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                  (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq)) =
            simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (if isRevealDhSecretsQ gq then
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
                  (stepFuel w R.tPost R.tPostK ws.game gq) (proj12Wrap snap) (BitCodec.encode gq)
              else
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) (proj12Wrap snap) (BitCodec.encode gq)) ∧
            ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq))),
              P_bh gq (ws.game.decR gq pr.1) ∧
              RAMDataFits w pr.2.data ∧
              pr.2.data.regs s7 = (if (targetCorrNext corr gq (ws.game.decR gq pr.1)) k then 1 else 0) ∧
              ∃ s',
                hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m' (proj12Wrap pr.2) s' ∧
                hndlPrefixReach2 S ℓ qep n b qStart qs m' s' ∧
                (∀ a ∈ pr.2.touched, a < pack.S_R) := by
          by_cases hRev : gq = .inl (.inl .revealDhSecrets)
          · subst hRev
            obtain ⟨snap', hEvW, hEvRev, hInv', hMem', hDF', hs7'⟩ :=
              (hHonPh.2.2.2.2.2 m' snap s (.inl (.inl .revealDhSecrets)) (by omega) hI2 hR2 hMem hLen hDF hs7Le).1 rfl
            have hSpecRev := revDhPostProg_spec (MPrimGA ℓ Pt + SessGA ℓ) hWin b qStart nIO
              (compNatFB nIO) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
              (qTot + qTot + 1) pack.S_R (stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)))
              ansChal hNE (by omega) hI2 hR2.2 hMem (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR
              hnDhIO pack.hDelta_ge pack.hHmax_le pack.hFuelA2_ge
            have hGood : P_bh (.inl (.inl .revealDhSecrets))
                (ws.game.decR (.inl (.inl .revealDhSecrets))
                  (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
                    (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
                    (extractDhSecretsResp S ℓ Pt nDh s))) := by
              dsimp only [ws, prefixWire, nDh]; rw [hSpecRev.2.1]; exact hndlBhGoodAns_revealDhSecrets hSpecRev.1
            have hEvW' : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
                (stepFuel w Rw.tPost Rw.tPostK ws.game (.inl (.inl .revealDhSecrets))) snap
                (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG S ℓ).Domain)) =
                pure (BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s), snap') := hEvW
            have hEvRev' : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
                (stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets))) (proj12Wrap snap)
                (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG S ℓ).Domain)) =
                pure (BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s), proj12Wrap snap') := hEvRev
            refine ⟨by simp only [isRevealDhSecretsQ_revDh, ↓reduceIte, hEvW', hEvRev', simulateQ_pure, map_pure, Prod.map, id], fun pr hpr => ?_⟩
            rw [hEvW', simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpr
            subst hpr
            exact ⟨hGood, hDF', hs7'.trans hs7, s, hInv', hndlPrefixReach2_step_down hR2, hMem'⟩
          · simp only [isRevealDhSecretsQ_eq_false hRev, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hNoNC, hTrCorr⟩ := r_handlePost_fs_trackCorr S ℓ MP qep w n hWin hLaw hPtW hP hSpqr
              b qStart qs k hk_lt hwInst pack m' gq (proj12Wrap snap) s corr hLen (by omega) hI2 hR2 hCorrOk
            obtain ⟨hSupW, hTrackW⟩ :=
              (hHonPh.2.2.2.2.2 m' snap s gq (by omega) hI2 hR2 hMem hLen hDF hs7Le).2 hRev
            let oaR : OracleComp (unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (List Bool × RAMSnapshot numRegs) :=
              simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) (proj12Wrap snap) (BitCodec.encode gq))
            have hEqTrack : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                ((fun pr => ((pr.1, proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                    (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                    (b := b) (qStart := qStart) (qs := qs) (k := k) pr.2), decide (pr.2.data.regs s7 = 1))) <$>
                  evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                    Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq)) =
                trackCorrFlag (P := P_hon) (corr k) oaR :=
              hTrackW (corr k) hs7 hNoNC
            have hEqP : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                    (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                    (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
                  evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                    Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq)) =
                oaR := by
              have hFst := congrArg (fun m => Prod.fst <$> m) hEqTrack
              rw [fst_map_trackCorrFlag, simulateQ_map, Functor.map_map] at hFst
              rw [simulateQ_map]
              exact hFst
            refine ⟨hEqP, fun pr hpr => ?_⟩
            obtain ⟨snap₀', hpr₀, _, _, hDF', hs7Le'⟩ := hSupW pr hpr
            have hprTr : ((pr.1, proj12Wrap pr.2), decide (pr.2.data.regs s7 = 1)) ∈
                support (trackCorrFlag (P := P_hon) (corr k) oaR) := by
              rw [← hEqTrack, simulateQ_map, support_map]
              exact Set.mem_image_of_mem _ hpr
            have hDecS7 : decide (pr.2.data.regs s7 = 1) = (targetCorrNext corr gq (ws.game.decR gq pr.1)) k :=
              hTrCorr _ hprTr
            have hs7' : pr.2.data.regs s7 =
                if (targetCorrNext corr gq (ws.game.decR gq pr.1)) k then 1 else 0 := by
              rw [← hDecS7]
              have : pr.2.data.regs s7 = 0 ∨ pr.2.data.regs s7 = 1 := by omega
              rcases this with h | h <;> simp [h]
            have hprR0 : (pr.1, proj12Wrap pr.2) ∈ support
                (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                    (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                    (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
                  simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                      Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq))) := by
              rw [support_map]; exact Set.mem_image_of_mem _ hpr
            rw [← simulateQ_map, hEqP] at hprR0
            have hprR : (pr.1, proj12Wrap pr.2) ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) (proj12Wrap snap) (BitCodec.encode gq))) := hprR0
            obtain ⟨v, hvG, hvH, _, hDec, hI2'⟩ := support_evalRAMPhase_of_phaseOKG_loc hWin hLaw hPtW hP hSpqr
              (pack.hCoupPost m' gq (proj12Wrap snap) s hLen (by omega) hI2 hR2) _ hprR
            have hHonAns := pack.hPostHonAns m' gq s hLen (by omega) hR2 v hvH
            have hGood : P_bh gq (ws.game.decR gq pr.1) := by
              rw [hDec]; exact hndlBhGoodAns_of_tight hHonAns
            have hprAt := support_restrictAnsPred_mono hHonSub _ _ hprR
            obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hPost m' (proj12Wrap snap) s gq (by omega) hI2 hR2 hMem hLen
            have hMem' : ∀ a ∈ pr.2.touched, a < pack.S_R := (post_of_stepAt_evalRAMPhase hH hprAt).1
            exact ⟨hGood, hDF', hs7', v.2, hI2', pack.hReach.2.2.2.2 m' gq s hLen (by omega) hR2 v hvG, hMem'⟩
        refine ⟨?_, fun p hp => ?_⟩
        · dsimp only [runRAMHandleLoop, runProjStage2Res]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
            OracleComp.construct_query_bind, construct_query_bind_spec]
          have hL : (simulateQ (restrictAnsPred P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
                (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq)) >>= fun pr =>
              simulateQ (restrictAnsPred P_hon)
                (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
                  (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                  (mx (ws.game.decR gq pr.1)) m' pr.2) >>= fun x =>
              pure (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                (b := b) (qStart := qStart) (qs := qs) (k := k)) x)) =
            ((Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
              simulateQ (restrictAnsPred P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
                  (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq))) >>= fun pr =>
              @dite _ (P_bh gq (ws.game.decR gq pr.1)) (Classical.propDecidable _)
                (fun h => runProjStage2Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
                  (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx (ws.game.decR gq pr.1))) m' pr.2)
                (fun _ => pure (false, pr.2))) := by
            rw [bind_map_left]
            refine bind_congr_of_forall_mem_support _ fun pr hpr => ?_
            obtain ⟨hGood, hDF', hs7', s', hI2', hR2', hMem'⟩ := hStep.2 pr hpr
            dsimp only [Prod.map, id]
            rw [dite_pos_cls hGood]
            have hIH := (ih (ws.game.decR gq pr.1) (targetCorrNext corr gq (ws.game.decR gq pr.1))
              m' pr.2 s' (by omega)
              (by simpa using hBR' ⟨ws.game.decR gq pr.1, hGood⟩) hI2' hR2' hMem' hDF' hs7').1
            simpa only [runRAMHandleLoop, runProjStage2Res, map_eq_bind_pure_comp, simulateQ_bind,
              simulateQ_pure, Function.comp, Prod.map, id] using hIH
          change (simulateQ (restrictAnsPred P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
                (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq)) >>= fun pr =>
              simulateQ (restrictAnsPred P_hon)
                (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
                  (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                  (mx (ws.game.decR gq pr.1)) m' pr.2) >>= fun x =>
              pure (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                (b := b) (qStart := qStart) (qs := qs) (k := k)) x)) = _
          rw [hL, ← simulateQ_map, hStep.1]; rfl
        · dsimp only [runRAMHandleLoop] at hp
          rw [OracleComp.construct_query_bind, simulateQ_bind, mem_support_bind_iff] at hp
          rcases hp with ⟨pr, hpr, hp'⟩
          obtain ⟨hGood, hDF', hs7', s', hI2', hR2', hMem'⟩ := hStep.2 pr hpr
          exact (ih (ws.game.decR gq pr.1) (targetCorrNext corr gq (ws.game.decR gq pr.1))
            m' pr.2 s' (by omega)
            (by simpa using hBR' ⟨ws.game.decR gq pr.1, hGood⟩) hI2' hR2' hMem' hDF' hs7').2 p hp'

set_option maxHeartbeats 1200000 in
/-- Stage-1 loop factorization + mid-state invariants for `hndlPrefixWrapTransducer`. -/
private theorem hndlPrefixWrap_factor_loop1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (corr : ℕ → Bool) (m : ℕ)
    (snap : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hm : m ≤ b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hBR : HndlAdvResBounded (hndlBhGoodAns w S ℓ b qStart) (sessionIOBound ℓ qep n) corr m
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) oa))
    (hk_corr : k < min qStart (min (min b.q_on b.q_total) S.N_send_tot) → corr k = false)
    (hI1 : hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m (proj12Wrap snap) s)
    (hR1 : hndlPrefixReach1 S ℓ qep n b qStart qs k m s)
    (hMem : ∀ a ∈ snap.touched, a < pack.S_R)
    (hDF : RAMDataFits w snap.data)
    (hs7 : snap.data.regs s7 = 0) :
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let P_bh := hndlBhGoodAns w S ℓ b qStart
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (Prod.map id (midToRes P_bh (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w)
            (n := n) (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
            (b := b) (qStart := qStart) (qs := qs) (k := k))) <$>
          runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
            ws.game ws.cCh ws.cAOut oa m snap) =
      runProjStage1Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
        (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) m (proj12Wrap snap) ∧
    ∀ o ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
          Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
          ws.game ws.cCh ws.cAOut oa m snap)),
      match o.2 with
      | .done _ sn =>
          ∃ s', hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot (proj12Wrap sn) s' ∧
            hndlPrefixReach2 S ℓ qep n b qStart qs qTot s' ∧ (∀ a ∈ sn.touched, a < pack.S_R)
      | .paused gq sn cont =>
          k < min qStart (min (min b.q_on b.q_total) S.N_send_tot) ∧
          (∃ sid, gq = .inl (.inr (.startDR sid))) ∧ (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n ∧
          (∀ a ∈ sn.touched, a < pack.S_R) ∧
          RAMDataFits w sn.data ∧ sn.data.regs s7 = 0 ∧
          (∃ pv s', hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq (proj12Wrap sn) pv s' ∧
            hndlPrefixReachP S ℓ qep n b qStart qs gq pv s') ∧
          ∃ corrP : ℕ → Bool, corrP k = false ∧
            ∀ a : { r : (BhG S ℓ).Range gq // P_bh gq r },
              HndlAdvResBounded P_bh (sessionIOBound ℓ qep n) corrP qTot
                (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (cont a.1)) := by
  intro qTot Rw ws P_bh P_hon
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hw0 : 0 < w := hwPos hWin
  have hHonSub : ∀ q a, P_hon q a → ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal q a :=
    mprimSessHonestBoth_imp_short S
  have hLay : LayoutOK (compNatFB nIO) (compNatHB nIO) 2 60 := by
    unfold LayoutOK compNatFB compNatHB; omega
  have hFitNIO : Fits w nIO :=
    lt_trans (by have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega) pack.hFitsSR
  have hHonPh := hndlPrefixWrap_honest_phases S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ
    b qStart qs k flip pack hSR_bank hNE hnDhIO
  induction oa using OracleComp.inductionOn generalizing corr m snap s with
  | pure bOut =>
      have hEqCD : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
              (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
              (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.chDoneP Rw.tCD snap [bOut]) =
          simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD
              (proj12Wrap snap) [bOut]) := (hHonPh.2.1 m snap s bOut hm hI1 hR1 hMem).1
      refine ⟨?_, fun o ho => ?_⟩
      · dsimp only [runRAMStage1Loop, runProjStage1Res]
        simp only [simulateQ_pure, OracleComp.construct_pure, map_bind, map_pure,
          simulateQ_bind, simulateQ_pure, Prod.map, id, midToRes]
        have hL : (simulateQ (restrictAnsPred P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.chDoneP Rw.tCD snap [bOut]) >>=
            fun x => pure (ws.cCh.decodeOut x.1,
              (RAMTransducerMid.done bOut (proj12Wrap x.2) :
                RAMTransducerMid (specAnsPred (BhG S ℓ) P_bh) Bool numRegs))) =
          ((Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
              (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
              (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
            simulateQ (restrictAnsPred P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.chDoneP Rw.tCD snap [bOut])) >>=
            fun pr => pure (ws.cCh.decodeOut pr.1,
              (RAMTransducerMid.done bOut pr.2 :
                RAMTransducerMid (specAnsPred (BhG S ℓ) P_bh) Bool numRegs))) := by
          rw [bind_map_left]; rfl
        change (simulateQ (restrictAnsPred P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.chDoneP Rw.tCD snap [bOut]) >>=
            fun x => pure (ws.cCh.decodeOut x.1,
              (RAMTransducerMid.done bOut (proj12Wrap x.2) :
                RAMTransducerMid (specAnsPred (BhG S ℓ) P_bh) Bool numRegs))) = _
        rw [hL, ← simulateQ_map, hEqCD]; rfl
      · dsimp only [runRAMStage1Loop] at ho
        simp only [OracleComp.construct_pure, simulateQ_bind, simulateQ_pure,
          mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
        rcases ho with ⟨pr, hpr, rfl⟩
        have hEncB : ws.cAOut.encode bOut = [bOut] := rfl
        rw [hEncB] at hpr
        have hprR0 : (pr.1, proj12Wrap pr.2) ∈ support
            (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
              simulateQ (restrictAnsPred P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.chDoneP Rw.tCD
                  snap [bOut])) := by
          rw [support_map]; exact Set.mem_image_of_mem _ hpr
        rw [← simulateQ_map, hEqCD] at hprR0
        have hprR : (pr.1, proj12Wrap pr.2) ∈ support (simulateQ (restrictAnsPred P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD
              (proj12Wrap snap) [bOut])) := hprR0
        obtain ⟨v, hvG, _, _, hI2'⟩ := support_evalRAMPhase_of_phaseOKG_loc hWin hLaw hPtW hP hSpqr
          (pack.hCoupCD m (proj12Wrap snap) s bOut hm hI1 hR1) _ hprR
        have hprAt := support_restrictAnsPred_mono hHonSub _ _ hprR
        obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hCD m (proj12Wrap snap) s bOut hm hI1 hR1 hMem
        exact ⟨s, hI2', pack.hReach.2.2.1 m s bOut hm hR1 v hvG, (post_of_stepAt_evalRAMPhase hH hprAt).1⟩
  | query_bind q mx ih =>
      rcases q with u | gq
      · have hBR' := hndlAdvResBounded_unpack_inl hBR
        refine ⟨?_, fun o ho => ?_⟩
        · dsimp only [runRAMStage1Loop, runProjStage1Res]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            OracleComp.construct_query_bind, construct_query_bind_spec, map_bind]
          exact bind_congr fun r => (ih r corr m snap s hm (hBR' r) hk_corr hI1 hR1 hMem hDF hs7).1
        · dsimp only [runRAMStage1Loop] at ho
          rw [OracleComp.construct_query_bind, simulateQ_bind, simulateQ_query_loc,
            mem_support_bind_iff] at ho
          rcases ho with ⟨r, _, hor⟩
          exact (ih r corr m snap s hm (hBR' r) hk_corr hI1 hR1 hMem hDF hs7).2 o hor
      · obtain ⟨hPos, hLen, _, hBR'⟩ := hndlAdvResBounded_unpack_inr hBR
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hStep :
            simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                  (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                  (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap (BitCodec.encode gq)) =
            simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (if isRevealDhSecretsQ gq then
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
                  (stepFuel w R.tPre R.tPreK ws.game gq) (proj12Wrap snap) (BitCodec.encode gq)
              else
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) (proj12Wrap snap) (BitCodec.encode gq)) ∧
            ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap (BitCodec.encode gq))),
              RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = 0 ∧
              match pr.1 with
              | true :: _ =>
                  k < min qStart (min (min b.q_on b.q_total) S.N_send_tot) ∧
                  (∃ sid, gq = .inl (.inr (.startDR sid))) ∧ (∀ a ∈ pr.2.touched, a < pack.S_R) ∧
                  ∃ pv s', hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq (proj12Wrap pr.2) pv s' ∧
                    hndlPrefixReachP S ℓ qep n b qStart qs gq pv s'
              | false :: respBits =>
                  P_bh gq (ws.game.decR gq respBits) ∧
                  (k < min qStart (min (min b.q_on b.q_total) S.N_send_tot) →
                    (targetCorrNext corr gq (ws.game.decR gq respBits)) k = false) ∧
                  (∀ a ∈ pr.2.touched, a < pack.S_R) ∧
                  ∃ s', hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m' (proj12Wrap pr.2) s' ∧
                    hndlPrefixReach1 S ℓ qep n b qStart qs k m' s'
              | [] => False := by
          by_cases hRev : gq = .inl (.inl .revealDhSecrets)
          · subst hRev
            obtain ⟨snap', hEvW, hEvRev, hInv', hMem', hDF', hs7'⟩ :=
              (hHonPh.2.2.2.2.1 m' snap s (.inl (.inl .revealDhSecrets)) (by omega) hI1 hR1 hMem hLen hDF).1 rfl
            have hInvN : InvN w (aEnc ℓ Pt) (compNatHB nIO)
                (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k) (qTot + qTot + 1)
                (PrefixExecSigmaTy S ℓ Pt) ((m' + qTot + 1) + 1) (proj12Wrap snap) s :=
              (show (m' + 1) + (qTot + 1) = (m' + qTot + 1) + 1 by omega) ▸ hI1
            have hSpecRev := revDhPreProg_spec (MPrimGA ℓ Pt + SessGA ℓ) hWin b qStart nIO
              (compNatFB nIO) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
              (qTot + qTot + 1) pack.S_R (stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)))
              ansChal hNE (by omega) hInvN hR1.2 hMem (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR
              hnDhIO pack.hDelta_ge pack.hHmax_le pack.hFuelA1_ge
            have hGood : P_bh (.inl (.inl .revealDhSecrets))
                (ws.game.decR (.inl (.inl .revealDhSecrets))
                  (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
                    (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
                    (extractDhSecretsResp S ℓ Pt nDh s))) := by
              dsimp only [ws, prefixWire, nDh]; rw [hSpecRev.2.1]; exact hndlBhGoodAns_revealDhSecrets hSpecRev.1
            have hEvW' : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP
                (stepFuel w Rw.tPre Rw.tPreK ws.game (.inl (.inl .revealDhSecrets))) snap
                (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG S ℓ).Domain)) =
                pure (false :: BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s), snap') := hEvW
            have hEvRev' : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
                (stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets))) (proj12Wrap snap)
                (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG S ℓ).Domain)) =
                pure (false :: BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s), proj12Wrap snap') := hEvRev
            refine ⟨by simp only [isRevealDhSecretsQ_revDh, ↓reduceIte, hEvW', hEvRev', simulateQ_pure, map_pure, Prod.map, id], fun pr hpr => ?_⟩
            rw [hEvW', simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpr
            subst hpr
            exact ⟨hDF', hs7'.trans hs7, hGood, hk_corr, hMem', s, hInv', hndlPrefixReach1_step_down hR1⟩
          · simp only [isRevealDhSecretsQ_eq_false hRev, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hEqP0, hSupPre⟩ :=
              (hHonPh.2.2.2.2.1 m' snap s gq (by omega) hI1 hR1 hMem hLen hDF).2 hRev
            have hEqP : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                    (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                    (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
                  evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                    Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap (BitCodec.encode gq)) =
                simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                    R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) (proj12Wrap snap) (BitCodec.encode gq)) :=
              hEqP0
            refine ⟨hEqP, fun pr hpr => ?_⟩
            obtain ⟨hDF', hs7'⟩ := hSupPre pr hpr
            have hprR0 : (pr.1, proj12Wrap pr.2) ∈ support
                (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                    (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                    (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
                  simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                      Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap (BitCodec.encode gq))) := by
              rw [support_map]; exact Set.mem_image_of_mem _ hpr
            rw [← simulateQ_map, hEqP] at hprR0
            have hprR : (pr.1, proj12Wrap pr.2) ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) (proj12Wrap snap) (BitCodec.encode gq))) := hprR0
            obtain ⟨v, hvG, _, hRel⟩ := support_evalRAMPhase_of_phaseOKG_loc hWin hLaw hPtW hP hSpqr
              (pack.hCoupPre m' gq (proj12Wrap snap) s hLen (by omega) hI1 hR1) _ hprR
            have hprAt := support_restrictAnsPred_mono hHonSub _ _ hprR
            obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hPre m' (proj12Wrap snap) s gq (by omega) hI1 hR1 hMem hLen
            have hMem' : ∀ a ∈ pr.2.touched, a < pack.S_R := (post_of_stepAt_evalRAMPhase hH hprAt).1
            refine ⟨hDF', hs7'.trans hs7, ?_⟩
            rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
            · obtain ⟨respBits, hp1, _, hDec, hTight, hI1'⟩ := hRel
              dsimp only at hp1 hDec hTight hI1'
              rw [hp1]
              have hGood : P_bh gq (ws.game.decR gq respBits) := by
                rw [hDec]; exact hndlBhGoodAns_of_tight hTight
              have hkCorrNext : k < min qStart (min (min b.q_on b.q_total) S.N_send_tot) →
                  (targetCorrNext corr gq (ws.game.decR gq respBits)) k = false := fun hkLt =>
                hkCorrNext_of_pre_gsupp S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
                  hkLt hwInst s (hR1.1.1.2.2 hkLt) gq corr (hk_corr hkLt) respBits r s' hDec hvG
              exact ⟨hGood, hkCorrNext, hMem', s', hI1', (pack.hReach.2.1 m' gq s hLen (by omega) hR1).1 r s' hvG⟩
            · obtain ⟨hPau, chBits, hp1, _, hIP'⟩ := hRel
              dsimp only at hp1 hIP'
              rw [hp1]
              have hkLt : k < min qStart (min (min b.q_on b.q_total) S.N_send_tot) := by
                by_contra hGe
                exact r_handlePre_noPause_of_ge S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
                  (Nat.not_lt.mp hGe) s gq ch pv s' hvG
              exact ⟨hkLt, hPau, hMem', pv, s', hIP', (pack.hReach.2.1 m' gq s hLen (by omega) hR1).2 ch pv s' hvG⟩
        refine ⟨?_, fun o ho => ?_⟩
        · dsimp only [runRAMStage1Loop, runProjStage1Res]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
            OracleComp.construct_query_bind, construct_query_bind_spec]
          let p12 := proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
            (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
            (b := b) (qStart := qStart) (qs := qs) (k := k)
          have hL : (simulateQ (restrictAnsPred P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP
                (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap (BitCodec.encode gq)) >>= fun pr =>
              simulateQ (restrictAnsPred P_hon)
                (match pr.1 with
                 | true :: chBits => pure (ws.cCh.decodeOut chBits, RAMTransducerMid.paused gq pr.2 mx)
                 | false :: respBits =>
                     runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                       Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
                       ws.game ws.cCh ws.cAOut (mx (ws.game.decR gq respBits)) m' pr.2
                 | [] =>
                     runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                       Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
                       ws.game ws.cCh ws.cAOut (mx (ws.game.decR gq [])) m' pr.2) >>= fun x =>
              pure (Prod.map id (midToRes P_bh p12) x)) =
            ((Prod.map id p12 <$>
              simulateQ (restrictAnsPred P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP
                  (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap (BitCodec.encode gq))) >>= fun pr =>
              match pr.1 with
              | true :: chBits =>
                  pure (ws.cCh.decodeOut chBits, RAMTransducerMid.paused gq pr.2
                    (fun a => simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1)))
              | false :: respBits =>
                  @dite _ (P_bh gq (ws.game.decR gq respBits)) (Classical.propDecidable _)
                    (fun h => runProjStage1Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
                      (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx (ws.game.decR gq respBits))) m' pr.2)
                    (fun _ => pure (ws.cCh.decodeOut [], RAMTransducerMid.done false pr.2))
              | [] => pure (ws.cCh.decodeOut [], RAMTransducerMid.done false pr.2)) := by
            rw [bind_map_left]
            refine bind_congr_of_forall_mem_support _ fun pr hpr => ?_
            obtain ⟨hDF', hs7', hPr⟩ := hStep.2 pr hpr
            dsimp only [Prod.map, id]
            cases hOut : pr.1 with
            | nil => rw [hOut] at hPr; exact False.elim hPr
            | cons hd tl =>
                rw [hOut] at hPr
                cases hd with
                | true =>
                    simp only [simulateQ_pure, pure_bind, midToRes]
                | false =>
                    obtain ⟨hGood, hkCorr', hMem', s', hI1', hR1'⟩ := hPr
                    dsimp only
                    rw [dite_pos_cls hGood]
                    have hIH := (ih (ws.game.decR gq tl) (targetCorrNext corr gq (ws.game.decR gq tl))
                      m' pr.2 s' (by omega)
                      (by simpa using hBR' ⟨ws.game.decR gq tl, hGood⟩) hkCorr' hI1' hR1' hMem' hDF' hs7').1
                    rw [simulateQ_map, map_eq_bind_pure_comp] at hIH
                    exact hIH
          change (simulateQ (restrictAnsPred P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP
                (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap (BitCodec.encode gq)) >>= fun pr =>
              simulateQ (restrictAnsPred P_hon)
                (match pr.1 with
                 | true :: chBits => pure (ws.cCh.decodeOut chBits, RAMTransducerMid.paused gq pr.2 mx)
                 | false :: respBits =>
                     runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                       Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
                       ws.game ws.cCh ws.cAOut (mx (ws.game.decR gq respBits)) m' pr.2
                 | [] =>
                     runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                       Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
                       ws.game ws.cCh ws.cAOut (mx (ws.game.decR gq [])) m' pr.2) >>= fun x =>
              pure (Prod.map id (midToRes P_bh p12) x)) = _
          rw [hL, ← simulateQ_map, hStep.1]; rfl
        · dsimp only [runRAMStage1Loop] at ho
          rw [OracleComp.construct_query_bind, simulateQ_bind, mem_support_bind_iff] at ho
          rcases ho with ⟨pr, hpr, ho'⟩
          obtain ⟨hDF', hs7', hPr⟩ := hStep.2 pr hpr
          cases hOut : pr.1 with
          | nil => rw [hOut] at hPr; exact False.elim hPr
          | cons hd tl =>
              rw [hOut] at hPr ho'
              cases hd with
              | true =>
                  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at ho'
                  subst ho'
                  obtain ⟨hkLt, hPau, hMem', pv, s', hIP', hRP'⟩ := hPr
                  rcases hPau with ⟨sid, hGqEq⟩
                  refine ⟨hkLt, ⟨sid, hGqEq⟩, hLen, hMem', hDF', hs7', ⟨pv, s', hIP', hRP'⟩,
                    corr, hk_corr hkLt, fun a => ?_⟩
                  have hTC : targetCorrNext corr gq a.1 = corr := by subst hGqEq; rfl
                  rw [← hTC]
                  exact hndlAdvResBounded_mono (m₁ := m') (by omega) (by simpa using hBR' a)
              | false =>
                  obtain ⟨hGood, hkCorr', hMem', s', hI1', hR1'⟩ := hPr
                  exact (ih (ws.game.decR gq tl) (targetCorrNext corr gq (ws.game.decR gq tl))
                    m' pr.2 s' (by omega)
                    (by simpa using hBR' ⟨ws.game.decR gq tl, hGood⟩) hkCorr' hI1' hR1' hMem' hDF' hs7').2 o ho'

set_option maxHeartbeats 800000 in
/-- **Unified Step 4a + Step 5 (`hndlPrefixWrap_factor_res`):**
For ANY `B : OracleComp (unifSpec + BhG S ℓ) Bool` whose `hndlBhGoodAns`-restricted tree satisfies
`HndlAdvResBounded ... (fun _ => false)`, `Rw_hndl.{eval1Kernel, eval2Kernel}` factors **identically** (`=`) under
`restrictAnsPred (MPrimSessHonestBoth ℓ)` onto `eval1ProjRes` / `eval2ProjRes` of
`simulateQ (restrictAnsPred (hndlBhGoodAns ...)) B`!
In particular, applying this to `B_raw` and rewriting via `hEqARaw : eqOnAnsPred ... B_A B_raw`
immediately replaces `B_raw` with `B_A` across both Stage 1 and Stage 2 with zero extra fold! -/
private theorem hndlPrefixWrap_factor_res {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (B : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBRes : HndlAdvResBounded (hndlBhGoodAns w S ℓ b qStart) (sessionIOBound ℓ qep n) (fun _ => false)
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) B)) :
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let P_bh := hndlBhGoodAns w S ℓ b qStart
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (Prod.map id (midToRes P_bh (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w)
            (n := n) (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
            (b := b) (qStart := qStart) (qs := qs) (k := k))) <$>
          Rw.eval1Kernel w RAMMacros.none ws (fun _ => B) () qTot) =
      eval1ProjRes S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k qTot
        (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B) ∧
    ∀ o ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B) () qTot)),
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (Rw.eval2Kernel w RAMMacros.none ws o.2 flip qTot) =
        eval2ProjRes S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k qTot flip
          (midToRes P_bh (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w)
            (n := n) (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
            (b := b) (qStart := qStart) (qs := qs) (k := k)) o.2) := by
  intro qTot Rw ws P_bh P_hon
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let nAns := sessionGameAnsBound ℓ qep n
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hHonSub : ∀ q a, P_hon q a → ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal q a :=
    mprimSessHonestBoth_imp_short S
  have hHonPh := hndlPrefixWrap_honest_phases S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ
    b qStart qs k flip pack hSR_bank hNE hnDhIO
  have hInitEq : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
      (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
          (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
          (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
        evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
          (RAMSnapshot.empty Rw.r) []) =
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) []) := hHonPh.1.1
  have hInitSup : ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
        (RAMSnapshot.empty Rw.r) [])),
      RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = 0 ∧
      (∀ a ∈ pr.2.touched, a < pack.S_R) ∧
      ∃ s₀, hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k qTot (proj12Wrap pr.2) s₀ ∧
        hndlPrefixReach1 S ℓ qep n b qStart qs k qTot s₀ := by
    intro pr hpr
    obtain ⟨hDF₀, hs7₀⟩ := hHonPh.1.2 pr hpr
    have hprR0 : (pr.1, proj12Wrap pr.2) ∈ support
        (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
            (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
            (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
          simulateQ (restrictAnsPred P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
              (RAMSnapshot.empty Rw.r) [])) := by
      rw [support_map]; exact Set.mem_image_of_mem _ hpr
    rw [← simulateQ_map, hInitEq] at hprR0
    have hprAt := support_restrictAnsPred_mono hHonSub _ _ hprR0
    obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hInit
    obtain ⟨hMem₀, hEx₀⟩ := post_of_stepAt_evalRAMPhase hH hprAt
    exact ⟨hDF₀, hs7₀, hMem₀, hEx₀⟩
  have hEncUnit : (MainSecurity.nativeWire ()).encode () = [] := rfl
  have hEncBool : ∀ x : Bool, (MainSecurity.nativeWire false).encode x = [x] := fun _ => rfl
  refine ⟨?_, fun o ho => ?_⟩
  · unfold TwoStageRAMTransducer.eval1Kernel eval1ProjRes
    dsimp only [ws, prefixWire]
    rw [hEncUnit, map_bind, simulateQ_bind]
    have hL : (simulateQ (restrictAnsPred P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
          (RAMSnapshot.empty Rw.r) []) >>= fun pr =>
        runProjStage1Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B) qTot (proj12Wrap pr.2)) =
      ((Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
          (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
          (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
        simulateQ (restrictAnsPred P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
            (RAMSnapshot.empty Rw.r) [])) >>= fun pr =>
        runProjStage1Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B) qTot pr.2) := by
      rw [bind_map_left]; rfl
    have hStepEq : (simulateQ (restrictAnsPred P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
          (RAMSnapshot.empty Rw.r) []) >>= fun pr =>
        simulateQ (restrictAnsPred P_hon)
          (Prod.map id (midToRes P_bh (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w)
              (n := n) (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
              (b := b) (qStart := qStart) (qs := qs) (k := k))) <$>
            runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
              ws.game ws.cCh ws.cAOut B qTot pr.2)) =
      (simulateQ (restrictAnsPred P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
          (RAMSnapshot.empty Rw.r) []) >>= fun pr =>
        runProjStage1Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B) qTot (proj12Wrap pr.2)) := by
      refine bind_congr_of_forall_mem_support _ fun pr hpr => ?_
      obtain ⟨hDF₀, hs7₀, hMem₀, s₀, hI1₀, hR1₀⟩ := hInitSup pr hpr
      exact (hndlPrefixWrap_factor_loop1 S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ b qStart qs k flip
        hwInst pack hSR_bank hNE hnDhIO B (fun _ => false) qTot pr.2 s₀ le_rfl hBRes (fun _ => rfl)
        hI1₀ hR1₀ hMem₀ hDF₀ hs7₀).1
    change (simulateQ (restrictAnsPred P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
          (RAMSnapshot.empty Rw.r) []) >>= fun pr =>
        simulateQ (restrictAnsPred P_hon)
          (Prod.map id (midToRes P_bh (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w)
              (n := n) (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
              (b := b) (qStart := qStart) (qs := qs) (k := k))) <$>
            runRAMStage1Loop (W_chal₁ := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game) Rw.chDoneP Rw.tCD
              ws.game ws.cCh ws.cAOut B qTot pr.2)) = _
    rw [hStepEq, hL, ← simulateQ_map, hInitEq]; rfl
  · unfold TwoStageRAMTransducer.eval1Kernel at ho
    dsimp only [ws, prefixWire] at ho
    rw [hEncUnit, simulateQ_bind, mem_support_bind_iff] at ho
    rcases ho with ⟨pr₀, hpr₀, ho1⟩
    obtain ⟨hDF₀, hs7₀, hMem₀, s₀, hI1₀, hR1₀⟩ := hInitSup pr₀ hpr₀
    have hMid := (hndlPrefixWrap_factor_loop1 S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ b qStart qs k flip
      hwInst pack hSR_bank hNE hnDhIO B (fun _ => false) qTot pr₀.2 s₀ le_rfl hBRes (fun _ => rfl)
      hI1₀ hR1₀ hMem₀ hDF₀ hs7₀).2 o ho1
    cases hm : o.2 with
    | done bOut sn =>
        rw [hm] at hMid
        obtain ⟨s', hI2', hR2', hMem'⟩ := hMid
        dsimp only [TwoStageRAMTransducer.eval2Kernel, eval2ProjRes, midToRes, ws, prefixWire]
        rw [hEncBool, hEncBool, simulateQ_bind]
        have hEqFin : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
              evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
                sn [bOut, flip]) =
            simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin
                (proj12Wrap sn) [bOut, flip]) := hHonPh.2.2.2.1 qTot sn s' bOut le_rfl hI2' hR2' hMem'
        have hL : (simulateQ (restrictAnsPred P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
              sn [bOut, flip]) >>= fun x => pure (ws.cOut.decodeOut x.1)) =
          ((Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
              (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
              (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
            simulateQ (restrictAnsPred P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
                sn [bOut, flip])) >>= fun pr => pure (ws.cOut.decodeOut pr.1)) := by
          rw [bind_map_left]; rfl
        change (simulateQ (restrictAnsPred P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
              sn [bOut, flip]) >>= fun x => pure (ws.cOut.decodeOut x.1)) = _
        rw [hL, ← simulateQ_map, hEqFin]; rfl
    | paused gq sn cont =>
        rw [hm] at hMid
        obtain ⟨hkLt, hPau, hLen, hMem', hDF', hs7', ⟨pv, s', hIP', hRP'⟩, corrP, hCorrPk, hBRcont⟩ := hMid
        obtain ⟨hEqRes0, hResSup⟩ := hHonPh.2.2.1 gq sn pv s' hPau hLen hIP' hRP' hMem'
        have hEqRes : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
              evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
                sn [flip]) =
            simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes
                (proj12Wrap sn) [flip]) := hEqRes0
        dsimp only [TwoStageRAMTransducer.eval2Kernel, eval2ProjRes, midToRes, ws, prefixWire]
        rw [hEncBool]
        simp only [simulateQ_bind]
        have hCont : ∀ pr1 ∈ support (simulateQ (restrictAnsPred P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
              sn [flip])),
            (simulateQ (restrictAnsPred P_hon)
              (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                (cont (ws.game.decR gq pr1.1)) qTot pr1.2) >>= fun pr2 =>
              simulateQ (restrictAnsPred P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
                  pr2.2 [pr2.1, flip]) >>= fun pr3 => pure (ws.cOut.decodeOut pr3.1)) =
            (@dite _ (P_bh gq (ws.game.decR gq pr1.1)) (Classical.propDecidable _)
              (fun h =>
                runProjStage2Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
                  (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (cont (ws.game.decR gq pr1.1)))
                  qTot (proj12Wrap pr1.2) >>= fun pr2 =>
                simulateQ (restrictAnsPred P_hon)
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin
                    pr2.2 [pr2.1, flip]) >>= fun pr3 => pure (ws.cOut.decodeOut pr3.1))
              (fun _ => pure false)) := by
          intro pr1 hpr1
          obtain ⟨hDF1, hs7_1⟩ := hResSup hDF' pr1 hpr1
          have hpr1R0 : (pr1.1, proj12Wrap pr1.2) ∈ support
              (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                  (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                  (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
                simulateQ (restrictAnsPred P_hon)
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
                    sn [flip])) := by
            rw [support_map]; exact Set.mem_image_of_mem _ hpr1
          rw [← simulateQ_map, hEqRes] at hpr1R0
          obtain ⟨v1, hR2_1, _, hDec1, hTight1, hI2_1⟩ :=
            support_evalRAMPhase_of_phaseOKG_and_pred_loc hWin hLaw hPtW hP hSpqr
              (pack.hCoupRes (proj12Wrap sn) pv s' gq flip hPau hLen hIP' hRP')
              (pack.hReach.2.2.2.1 gq pv s' flip hPau hLen hRP') _ hpr1R0
          have hGood1 : P_bh gq (ws.game.decR gq pr1.1) := by
            rw [hDec1]; exact hndlBhGoodAns_of_tight hTight1
          have hpr1At := support_restrictAnsPred_mono hHonSub _ _ hpr1R0
          obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hRes gq (proj12Wrap sn) pv s' flip hPau hLen hIP' hRP' hMem'
          have hMem1 : ∀ a ∈ pr1.2.touched, a < pack.S_R := (post_of_stepAt_evalRAMPhase hH hpr1At).1
          rw [dite_pos_cls hGood1]
          have hL2 := hndlPrefixWrap_factor_loop2 S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ b qStart qs k flip
            hkLt hwInst pack hSR_bank hNE hnDhIO (cont (ws.game.decR gq pr1.1)) corrP qTot pr1.2 v1.2 le_rfl
            (hBRcont ⟨ws.game.decR gq pr1.1, hGood1⟩) hI2_1 hR2_1 hMem1 hDF1
            (by rw [hs7_1, hs7', hCorrPk]; rfl)
          have hF2 : (simulateQ (restrictAnsPred P_hon)
              (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                (cont (ws.game.decR gq pr1.1)) qTot pr1.2) >>= fun pr2 =>
              simulateQ (restrictAnsPred P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
                  pr2.2 [pr2.1, flip]) >>= fun pr3 => pure (ws.cOut.decodeOut pr3.1)) =
            ((Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
              simulateQ (restrictAnsPred P_hon)
                (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                  (cont (ws.game.decR gq pr1.1)) qTot pr1.2)) >>= fun pr2 =>
              simulateQ (restrictAnsPred P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin
                  pr2.2 [pr2.1, flip]) >>= fun pr3 => pure (ws.cOut.decodeOut pr3.1)) := by
            rw [bind_map_left]
            refine bind_congr_of_forall_mem_support _ fun pr2 hpr2 => ?_
            obtain ⟨m₂, hm₂, s₂, hI2_2, hR2_2, hMem2⟩ := hL2.2 pr2 hpr2
            dsimp only [Prod.map, id]
            have hEqFin2 : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                    (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                    (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
                  evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
                    pr2.2 [pr2.1, flip]) =
                simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin
                    (proj12Wrap pr2.2) [pr2.1, flip]) := hHonPh.2.2.2.1 m₂ pr2.2 s₂ pr2.1 hm₂ hI2_2 hR2_2 hMem2
            have hLF2 : (simulateQ (restrictAnsPred P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
                  pr2.2 [pr2.1, flip]) >>= fun pr3 => pure (ws.cOut.decodeOut pr3.1)) =
              ((Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
                  (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
                  (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
                simulateQ (restrictAnsPred P_hon)
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
                    pr2.2 [pr2.1, flip])) >>= fun pr3 => pure (ws.cOut.decodeOut pr3.1)) := by
              rw [bind_map_left]; rfl
            rw [hLF2, ← simulateQ_map, hEqFin2]; rfl
          rw [hF2, ← simulateQ_map, hL2.1]
        have hStepRes : (simulateQ (restrictAnsPred P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
              sn [flip]) >>= fun pr1 =>
            simulateQ (restrictAnsPred P_hon)
              (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                (cont (ws.game.decR gq pr1.1)) qTot pr1.2) >>= fun pr2 =>
            simulateQ (restrictAnsPred P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
                pr2.2 [pr2.1, flip]) >>= fun pr3 => pure (ws.cOut.decodeOut pr3.1)) =
          ((Prod.map id (proj12Wrap (S := S) (ℓ := ℓ) (MP := MP) (qep := qep) (w := w) (n := n)
              (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP) (hSpqr := hSpqr)
              (b := b) (qStart := qStart) (qs := qs) (k := k)) <$>
            simulateQ (restrictAnsPred P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
                sn [flip])) >>= fun pr1 =>
            @dite _ (P_bh gq (ws.game.decR gq pr1.1)) (Classical.propDecidable _)
              (fun h =>
                runProjStage2Res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
                  (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (cont (ws.game.decR gq pr1.1)))
                  qTot pr1.2 >>= fun pr2 =>
                simulateQ (restrictAnsPred P_hon)
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin
                    pr2.2 [pr2.1, flip]) >>= fun pr3 => pure (ws.cOut.decodeOut pr3.1))
              (fun _ => pure false)) := by
          rw [bind_map_left]
          exact bind_congr_of_forall_mem_support _ fun pr1 hpr1 => hCont pr1 hpr1
        change (simulateQ (restrictAnsPred P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
              sn [flip]) >>= fun pr1 =>
            simulateQ (restrictAnsPred P_hon)
              (runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                Rw.handlePostP (stepFuel w Rw.tPost Rw.tPostK ws.game) ws.game ws.cAOut
                (cont (ws.game.decR gq pr1.1)) qTot pr1.2) >>= fun pr2 =>
            simulateQ (restrictAnsPred P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
                pr2.2 [pr2.1, flip]) >>= fun pr3 => pure (ws.cOut.decodeOut pr3.1)) = _
        rw [hStepRes, ← simulateQ_map, hEqRes]; rfl

/-- Zero-`whnf` phase lift equalities for `hndlPrefixRedGuarded` on `init`, `chDone`, `resume`, and
`finish` (using `hndlPrefixRedGuarded_*_congr` + `hndlPrefixRedGuarded_finish_eval` without ever
unfolding `castRed2Finish`). -/
private theorem hndlPrefixRedGuarded_lift_phases {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let f := e2eSessionReSampFn ℓ Pt w hw0
    let Rp' := hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_rs := reSampR2 f
      (hndlPrefixRedSemanticGuarded S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst k)
    (∀ ρ : Env [.unit], simulateQ (MP.sim (SessG ℓ)) (Rp'.init.eval ρ) = R_rs.init.eval ρ) ∧
    (∀ ρ : Env [PrefixExecSigmaTy S ℓ Pt, .bool],
      simulateQ (MP.sim (SessG ℓ)) (Rp'.chDone.eval ρ) = R_rs.chDone.eval ρ) ∧
    (∀ ρ : Env [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool],
      simulateQ (MP.sim (SessG ℓ)) (Rp'.resume.eval ρ) = R_rs.resume.eval ρ) ∧
    (∀ ρ : Env [PrefixExecSigmaTy S ℓ Pt, .bool, .bool],
      simulateQ (MP.sim (SessG ℓ)) (Rp'.finish.eval ρ) = R_rs.finish.eval ρ) := by
  intro f Rp' R_rs
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let R0_sat := Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.withCodec2Sat w
    (reSampR2 f R_orig)
  obtain ⟨hInitL, _, hCDL, hResL, _, _⟩ :=
    simulateQ_liftPureRed2_phases (W := SessG ℓ) (I := reSampI (e2eSessionTargetIface ℓ Pt) f)
      MP R0_sat
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ρ
    have hTrans := hndlPrefixRedGuarded_init_congr S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ c => ∀ (hσ : σ = R_orig.σ),
        simulateQ (MP.sim (SessG ℓ))
          ((hσ ▸ c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) [.unit]
            (.prod .unit R_orig.σ)).eval ρ) = (reSampC f R_orig.init).eval ρ)
    have hOnG : ∀ (hσ : (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
          S ℓ MP qep w hw0 b qStart qDR qInst k).σ = R_orig.σ),
        simulateQ (MP.sim (SessG ℓ))
          ((hσ ▸ (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
            S ℓ MP qep w hw0 b qStart qDR qInst k).init :
            Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) [.unit]
              (.prod .unit R_orig.σ)).eval ρ) = (reSampC f R_orig.init).eval ρ := by
      intro hσ
      have hσ_eq : hσ = rfl := Subsingleton.elim _ _
      subst hσ_eq
      dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.guardPurePrefixRed2,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.haltedPurePrefixRed2Sat]
      exact hInitL ρ
    exact (hTrans.mpr hOnG) rfl
  · intro ρ
    have hTrans := hndlPrefixRedGuarded_chDone_congr S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ c => ∀ (hσ : σ = R_orig.σ) (ρ' : Env [R_orig.σ, .bool]),
        simulateQ (MP.sim (SessG ℓ))
          ((hσ ▸ c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
            [R_orig.σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt))).eval ρ') =
          (reSampC f R_orig.chDone).eval ρ')
    have hOnG : ∀ (hσ : (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
          S ℓ MP qep w hw0 b qStart qDR qInst k).σ = R_orig.σ) (ρ' : Env [R_orig.σ, .bool]),
        simulateQ (MP.sim (SessG ℓ))
          ((hσ ▸ (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
            S ℓ MP qep w hw0 b qStart qDR qInst k).chDone :
            Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
              [R_orig.σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt))).eval ρ') =
          (reSampC f R_orig.chDone).eval ρ' := by
      intro hσ ρ'
      have hσ_eq : hσ = rfl := Subsingleton.elim _ _
      subst hσ_eq
      dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.guardPurePrefixRed2,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.haltedPurePrefixRed2Sat]
      exact hCDL ρ'
    exact (hTrans.mpr hOnG) rfl ρ
  · intro ρ
    have hTrans := hndlPrefixRedGuarded_resume_congr S ℓ MP qep w hw0 b qStart qDR qInst k
      (fun σ π c => ∀ (hσ : σ = R_orig.σ) (hπ : π = R_orig.π) (ρ' : Env [R_orig.σ, R_orig.π, .bool]),
        simulateQ (MP.sim (SessG ℓ))
          ((hσ ▸ hπ ▸ c : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
            [R_orig.σ, R_orig.π, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R_orig.σ)).eval ρ') =
          (reSampC f R_orig.resume).eval ρ')
    have hOnG : ∀ (hσ : (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
          S ℓ MP qep w hw0 b qStart qDR qInst k).σ = R_orig.σ)
        (hπ : (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
          S ℓ MP qep w hw0 b qStart qDR qInst k).π = R_orig.π)
        (ρ' : Env [R_orig.σ, R_orig.π, .bool]),
        simulateQ (MP.sim (SessG ℓ))
          ((hσ ▸ hπ ▸ (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded
            S ℓ MP qep w hw0 b qStart qDR qInst k).resume :
            Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
              [R_orig.σ, R_orig.π, .bool] (.prod (e2eTargetGameCodecSat S ℓ Pt w).R R_orig.σ)).eval ρ') =
          (reSampC f R_orig.resume).eval ρ' := by
      intro hσ hπ ρ'
      have hσ_eq : hσ = rfl := Subsingleton.elim _ _
      have hπ_eq : hπ = rfl := Subsingleton.elim _ _
      subst hσ_eq; subst hπ_eq
      dsimp only [Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.haltedPurePrefixRed2Guarded,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.guardPurePrefixRed2,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.haltedPurePrefixRed2Sat]
      exact hResL ρ'
    exact (hTrans.mpr hOnG) rfl rfl ρ
  · intro ρ
    rw [hndlPrefixRedGuarded_finish_eval]
    have hA := Computational.Proofs.ReductionDsl.OpQueryE2EBij.sim_ansOK_raw (SessG ℓ) MP
      (reSampI (e2eSessionTargetIface ℓ Pt) f)
    exact (congrArg (simulateQ (MP.sim (SessG ℓ)))
      (Comp.inlR_eval (Rt := e2eRest ℓ Pt (SessG ℓ)) _ ρ)).trans
      (Computational.Proofs.ReductionDsl.OpQuery.simulateQ_liftC_eval hA _ ρ)

private theorem simulateQ_evalMPrimHonest_restrictAnsPred {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ : ℕ} (hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP_b : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP_b.P) (hSpqr : SpqrOutBounded MP_b.P)
    {α : Type} (c : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α) :
    simulateQ (evalMPrimHonest hPtLe MP_b hP hSpqr)
      (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ)) c) =
    simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
      (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ)) c) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    evalMPrimHonest_compose_restrictAnsPred hPtLe MP_b hP hSpqr]

private theorem runFuel_pure_loc {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ}
    {C : _root_.ReductionDsl.GameCodec S G} {σ : Ty S} {α : Type}
    (handle : Comp O I [σ, C.Q] (.prod C.R σ)) (d : α)
    (a : α) (fuel : ℕ) (s : σ.denote) :
    _root_.ReductionDsl.runFuel (C := C) handle d (pure a) fuel s = pure (a, s) := by
  simp [_root_.ReductionDsl.runFuel]

private theorem runFuel_query_bind_inl_loc {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ}
    {C : _root_.ReductionDsl.GameCodec S G} {σ : Ty S} {α : Type}
    (handle : Comp O I [σ, C.Q] (.prod C.R σ)) (d : α)
    (u : unifSpec.Domain) (mx : unifSpec.Range u → OracleComp (unifSpec + G) α)
    (fuel : ℕ) (s : σ.denote) :
    _root_.ReductionDsl.runFuel (C := C) handle d
      ((liftM (OracleSpec.query (spec := unifSpec + G) (.inl u)) : OracleComp (unifSpec + G) _) >>= mx) fuel s =
    (I.fwdU u >>= fun v => _root_.ReductionDsl.runFuel (C := C) handle d (mx v) fuel s) := by
  unfold _root_.ReductionDsl.runFuel
  exact congrFun (congrFun (construct_query_bind_spec (spec := unifSpec + G)
    (β := ℕ → σ.denote → OracleComp T (α × σ.denote)) _ _ (Sum.inl u) mx) fuel) s

private theorem runFuel_query_bind_inr_succ_loc {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ}
    {C : _root_.ReductionDsl.GameCodec S G} {σ : Ty S} {α : Type}
    (handle : Comp O I [σ, C.Q] (.prod C.R σ)) (d : α)
    (gq : G.Domain) (mx : G.Range gq → OracleComp (unifSpec + G) α)
    (m' : ℕ) (s : σ.denote) :
    _root_.ReductionDsl.runFuel (C := C) handle d
      ((liftM (OracleSpec.query (spec := unifSpec + G) (.inr gq)) : OracleComp (unifSpec + G) _) >>= mx) (m' + 1) s =
    (handle.eval (.cons s (.cons (C.qenc gq) .nil)) >>= fun p =>
      _root_.ReductionDsl.runFuel (C := C) handle d (mx (C.rdec gq p.1)) m' p.2) := by
  unfold _root_.ReductionDsl.runFuel
  exact congrFun (congrFun (construct_query_bind_spec (spec := unifSpec + G)
    (β := ℕ → σ.denote → OracleComp T (α × σ.denote)) _ _ (Sum.inr gq) mx) (m' + 1)) s

set_option maxHeartbeats 800000 in
/-- Stage-2 loop coupling (`runProjStage2Res` ↔ `runFuel R_rs.handlePost`). -/
private theorem hndlPrefixWrap_proj_coup_loop2 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_b : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP_mp : CryptoWellFormedPrimitivesδ (mpArgsOfBundle MP_b).P)
    (hSpqr_mp : SpqrOutBounded (mpArgsOfBundle MP_b).P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (pack : HndlPrefixCompiledPack S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (corr : ℕ → Bool) (m : ℕ)
    (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hm : m ≤ b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hBR : HndlAdvResBounded (hndlBhGoodAns w S ℓ b qStart) (sessionIOBound ℓ qep n) corr m
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) oa))
    (hI2 : hndlPrefixInv2 S ℓ (mpArgsOfBundle MP_b) qep w n hWin b qStart qs k m snap s)
    (hR2 : hndlPrefixReach2 S ℓ qep n b qStart qs m s)
    (hMem : ∀ a ∈ snap.touched, a < pack.S_R) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
      let ⟨_, hkw, hEq⟩ := hPtW; fun x => (hEq x).le.trans hkw
    let hP : CryptoWellFormedPrimitivesδ MP_b.P := hP_mp
    let hSpqr : SpqrOutBounded MP_b.P := hSpqr_mp
    let evM := evalMPrimHonest hPtLe MP_b hP hSpqr
    let P_bh := hndlBhGoodAns w S ℓ b qStart
    let R_rs := reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
      (hndlPrefixRedSemanticGuarded S ℓ MP_b.P MP_b.sP.C MP_b.sP.K qep MP_b.sP.decT MP_b.sP.encT
        b qStart qDR qInst k)
    let hPost_rs : Comp (atomicE2EOps ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT)
        (reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w (hwPos hWin)))
        [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
        (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt)) := R_rs.handlePost
    Coup
      (fun (p : Bool × RAMSnapshot numRegs) (q : Bool × (PrefixExecSigmaTy S ℓ Pt).denote) =>
        p.1 = q.1 ∧ ∃ m' ≤ qTot,
          hndlPrefixInv2 S ℓ (mpArgsOfBundle MP_b) qep w n hWin b qStart qs k m' p.2 q.2 ∧
          hndlPrefixReach2 S ℓ qep n b qStart qs m' q.2)
      (OptionT.lift (simulateQ evM
        (runProjStage2Res S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) m snap)))
      (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (_root_.ReductionDsl.runFuel (C := e2eTargetGameCodec S ℓ Pt) hPost_rs false oa m s))) := by
  intro qDR qInst qTot hPtLe hP hSpqr evM P_bh R_rs hPost_rs
  let R := hndlPrefixTransducer S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k
  let ws := prefixWire S ℓ Pt
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  let hw0 := hwPos hWin
  let Rp' := hndlPrefixRedGuarded S ℓ (mpArgsOfBundle MP_b) qep w hw0 b qStart qDR qInst k
  have hHonSub : ∀ q a, MPrimSessHonestBoth ℓ q a → ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal q a :=
    mprimSessHonestBoth_imp_short S
  have hLay : LayoutOK (compNatFB nIO) (compNatHB nIO) 2 60 := by
    unfold LayoutOK compNatFB compNatHB; omega
  have hFitNIO : Fits w nIO :=
    lt_trans (by have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega) pack.hFitsSR
  induction oa using OracleComp.inductionOn generalizing corr m snap s with
  | pure bOut =>
      rw [runFuel_pure_loc]
      simp only [runProjStage2Res, OracleComp.construct_pure,
        simulateQ_pure, OptionT.lift_pure]
      exact Coup.pure ⟨rfl, m, hm, hI2, hR2⟩
  | query_bind q mx ih =>
      rcases q with u | gq
      · have hBR' := hndlAdvResBounded_unpack_inl hBR
        rw [runFuel_query_bind_inl_loc]
        dsimp only [runProjStage2Res]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          construct_query_bind_spec, OptionT.lift_bind]
        have hU : Coup (· = ·)
            (OptionT.lift (evM (.inl u)))
            (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
              ((reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)).fwdU u))) := by
          dsimp only [evM, evalMPrimHonest, restrictAnsPred, reSampI, e2eSessionTargetIface]
          exact Coup.refl _
        exact hU.bind fun v₁ v₂ hv => by
          subst hv; exact ih v₁ corr m snap s hm (hBR' v₁) hI2 hR2 hMem
      · obtain ⟨hPos, hLen, _, hBR'⟩ := hndlAdvResBounded_unpack_inr hBR
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [runFuel_query_bind_inr_succ_loc]
        dsimp only [runProjStage2Res]
        simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
          map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
          construct_query_bind_spec, OptionT.lift_bind]
        by_cases hRev : gq = .inl (.inl .revealDhSecrets)
        · subst hRev
          simp only [isRevealDhSecretsQ_revDh, ↓reduceIte]
          have hSpecRev := revDhPostProg_spec (MPrimGA ℓ Pt + SessGA ℓ) hWin b qStart nIO
            (compNatFB nIO) (compNatHB nIO) (hndlPrefixDelta S ℓ (mpArgsOfBundle MP_b) qep w n hWin b qStart qs k)
            (qTot + qTot + 1) pack.S_R (stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)))
            ansChal hNE (by omega) hI2 hR2.2 hMem (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR
            hnDhIO pack.hDelta_ge pack.hHmax_le pack.hFuelA2_ge
          obtain ⟨snap', hEvRev, hI2', hMem'⟩ := hSpecRev.2.2.2.1
          have hGood : P_bh (.inl (.inl .revealDhSecrets))
              (ws.game.decR (.inl (.inl .revealDhSecrets))
                (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
                  (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
                  (extractDhSecretsResp S ℓ Pt nDh s))) := by
            dsimp only [ws, prefixWire, nDh]; rw [hSpecRev.2.1]; exact hndlBhGoodAns_revealDhSecrets hSpecRev.1
          have hRsRev : R_rs.handlePost.eval
              (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)) =
              pure ((dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh).eval
                (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)), s) := by
            let q0 := (e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))
            change (if (isRevealDhSecretsE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT
                        (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = true
                    then pure ((dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh).eval
                          (.cons s (.cons q0 .nil)), s)
                    else _) = _
            have hT : (isRevealDhSecretsE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT
                (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = true := by
              rw [isRevealDhSecretsE2EE_eval]; rfl
            rw [hT]; rfl
          have hEvRev' : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
              (stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets))) snap
              (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG S ℓ).Domain)) =
              pure (BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s), snap') := hEvRev
          have hDecEq : ws.game.decR (.inl (.inl .revealDhSecrets))
              (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
                (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
                (extractDhSecretsResp S ℓ Pt nDh s)) =
              (e2eTargetGameCodec S ℓ Pt).rdec (.inl (.inl .revealDhSecrets))
                ((dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh).eval
                  (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil))) :=
            (hSpecRev.2.1).trans
              (rdec_dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh s
                ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets)))).symm
          let ansRev := ws.game.decR (.inl (.inl .revealDhSecrets))
              (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
                (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
                (extractDhSecretsResp S ℓ Pt nDh s))
          refine coup_of_eq_both ?_ ?_ (ih ansRev corr m' snap' s (by omega)
            (by simpa [ansRev, targetCorrNext] using hBR' ⟨ansRev, hGood⟩) hI2' (hndlPrefixReach2_step_down hR2) hMem')
          · have hStepL : OptionT.lift (simulateQ evM
                (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                    (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
                    (stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets))) snap
                    (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG S ℓ).Domain))))) =
                pure (BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s), snap') := by
              rw [hEvRev', simulateQ_pure, simulateQ_pure, OptionT.lift_pure]
            rw [hStepL, pure_bind, dite_pos_cls hGood]; rfl
          · have hStepR : OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                (hPost_rs.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)))) =
                pure ((dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh).eval
                  (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)), s) :=
              (congrArg OptionT.lift
                ((congrArg (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))) hRsRev).trans
                  (simulateQ_pure _ _))).trans (OptionT.lift_pure _)
            rw [hStepR, pure_bind]
            exact congrArg (fun a => OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
              (_root_.ReductionDsl.runFuel (C := e2eTargetGameCodec S ℓ Pt) hPost_rs false (mx a) m' s))) hDecEq.symm
        · simp only [isRevealDhSecretsQ_eq_false hRev, Bool.false_eq_true, ↓reduceIte]
          have hC0 := coup_simMPrim_of_phaseOKG_and_pred hWin hLaw hPtW hP_mp hSpqr_mp
            (pack.hCoupPost m' gq snap s hLen (by omega) hI2 hR2)
            (Q := fun q => hndlPrefixReach2 S ℓ qep n b qStart qs m' q.2)
            (pack.hReach.2.2.2.2 m' gq s hLen (by omega) hR2)
          rw [← simulateQ_evalMPrimHonest_restrictAnsPred hPtLe MP_b hP hSpqr] at hC0
          have hLeftProp : ∀ pr ∈ support (simulateQ evM
              (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                  R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) snap (BitCodec.encode gq)))),
              (∀ a ∈ pr.2.touched, a < pack.S_R) ∧ P_bh gq (ws.game.decR gq pr.1) := by
            intro pr hpr
            have hprH := mem_support_of_mem_support_simulateQ _ _ hpr
            have hprAt := support_restrictAnsPred_mono hHonSub _ _ hprH
            obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hPost m' snap s gq (by omega) hI2 hR2 hMem hLen
            have hMem' := (post_of_stepAt_evalRAMPhase hH hprAt).1
            obtain ⟨v, _, hvH, _, hDec, _⟩ := support_evalRAMPhase_of_phaseOKG_loc hWin hLaw hPtW hP_mp hSpqr_mp
              (pack.hCoupPost m' gq snap s hLen (by omega) hI2 hR2) pr hprH
            exact ⟨hMem', by rw [hDec]; exact hndlBhGoodAns_of_tight (pack.hPostHonAns m' gq s hLen (by omega) hR2 v hvH)⟩
          have hC1 := coup_strengthen_left hC0 hLeftProp
          have hSat := (sat_qenc_eq_std_hndl S ℓ (mpArgsOfBundle MP_b) qep w hw0 b qStart qDR qInst k hwInst s gq
            (instsLenLeHndl_of_reach2 hR2) hRev).2
          rw [hSat] at hC1
          have hC1' : Coup _
              (OptionT.lift (simulateQ evM
                (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                    R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) snap (BitCodec.encode gq)))))
              (OptionT.lift
                ((fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec gq p.1, p.2)) <$>
                  simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                    (R_rs.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc gq) .nil))))) := hC1
          have hBindMap :
              (OptionT.lift
                (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                  (hPost_rs.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc gq) .nil)))) >>=
                fun p => OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                  (_root_.ReductionDsl.runFuel (C := e2eTargetGameCodec S ℓ Pt) hPost_rs false
                    (mx ((e2eTargetGameCodec S ℓ Pt).rdec gq p.1)) m' p.2))) =
              (OptionT.lift
                ((fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec gq p.1, p.2)) <$>
                  simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                    (R_rs.handlePost.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc gq) .nil)))) >>=
                fun q => OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                  (_root_.ReductionDsl.runFuel (C := e2eTargetGameCodec S ℓ Pt) hPost_rs false
                    (mx q.1) m' q.2))) := by
            rw [← OptionT.lift_bind, ← OptionT.lift_bind, bind_map_left]; rfl
          rw [hBindMap]
          refine hC1'.bind fun pr q hRel => ?_
          obtain ⟨⟨hMem', hGood⟩, ⟨_, hDecEq, hI2'⟩, hR2'⟩ := hRel
          rw [dite_pos_cls hGood, hDecEq]
          exact ih q.1 (targetCorrNext corr gq q.1) m' pr.2 q.2 (by omega)
            (by rw [← hDecEq]; simpa using hBR' ⟨ws.game.decR gq pr.1, hGood⟩) hI2' hR2' hMem'

set_option maxHeartbeats 1600000 in
/-- **Step 4b (`hndlPrefixWrap_proj_coup_reSamp`):**
Couples `(eval1ProjRes, eval2ProjRes)` (after evaluating `MPrim` via `evalMPrimHonest`) directly to
`R_rs := reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) hndlPrefixRedSemanticGuarded` on `B_A`:
Stage 1 has a `Coup` whose relation implies **exact `=`** on Stage 2 (`simulateQ evM (eval2ProjRes m₁) =
simulateQ (restrictAnsPred (SessHonestAns ℓ)) (R_rs.eval2 m₂ flip qTot false)`). -/
private theorem hndlPrefixWrap_proj_coup_reSamp {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_b : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP_mp : CryptoWellFormedPrimitivesδ (mpArgsOfBundle MP_b).P)
    (hSpqr_mp : SpqrOutBounded (mpArgsOfBundle MP_b).P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (pack : HndlPrefixCompiledPack S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBRes : HndlAdvResBounded (hndlBhGoodAns w S ℓ b qStart) (sessionIOBound ℓ qep n) (fun _ => false)
      (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart)) B_A)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
      let ⟨_, hkw, hEq⟩ := hPtW; fun x => (hEq x).le.trans hkw
    let hP : CryptoWellFormedPrimitivesδ MP_b.P := hP_mp
    let hSpqr : SpqrOutBounded MP_b.P := hSpqr_mp
    let evM := evalMPrimHonest hPtLe MP_b hP hSpqr
    let P_bh := hndlBhGoodAns w S ℓ b qStart
    let R_rs := reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
      (hndlPrefixRedSemanticGuarded S ℓ MP_b.P MP_b.sP.C MP_b.sP.K qep MP_b.sP.decT MP_b.sP.encT
        b qStart qDR qInst k)
    Coup
      (fun o₁ o₂ =>
        o₁.1 = o₂.1 ∧
        simulateQ evM
          (eval2ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot flip o₁.2) =
        simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (R_rs.eval2 o₂.2 flip qTot false))
      (OptionT.lift (simulateQ (stageOneOfRes (ℓ := ℓ))
        (simulateQ evM (eval1ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_A)))))
      (OptionT.lift (stageOneAsProbComp (R_rs.eval1 (fun _ => B_A) () qTot false))) := by
  intro qDR qInst qTot hPtLe hP hSpqr evM P_bh R_rs
  let R := hndlPrefixTransducer S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k
  let ws := prefixWire S ℓ Pt
  let nIO := sessionIOBound ℓ qep n
  let nAns := sessionGameAnsBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  let hw0 := hwPos hWin
  obtain ⟨hLiftInit, hLiftCD, hLiftRes, hLiftFin⟩ :=
    hndlPrefixRedGuarded_lift_phases S ℓ (mpArgsOfBundle MP_b) qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) k
  have hHonSub : ∀ q a, MPrimSessHonestBoth ℓ q a → ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal q a :=
    mprimSessHonestBoth_imp_short S
  have hLay : LayoutOK (compNatFB nIO) (compNatHB nIO) 2 60 := by
    unfold LayoutOK compNatFB compNatHB; omega
  have hFitNIO : Fits w nIO :=
    lt_trans (by have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega) pack.hFitsSR
  -- Stage-2 exact equality given Stage-1 `MidRel`
  let MidRel : RAMTransducerMid (specAnsPred (BhG S ℓ) P_bh) Bool numRegs →
      _root_.ReductionDsl.Mid (BhG S ℓ) Bool (Option ℕ) (PrefixExecSigmaTy S ℓ Pt).denote PrefixCtx → Prop :=
    fun m₁ m₂ =>
      (∃ bOut snap sOut, m₁ = .done bOut snap ∧ m₂ = .done bOut sOut ∧
        hndlPrefixInv2 S ℓ (mpArgsOfBundle MP_b) qep w n hWin b qStart qs k qTot snap sOut ∧
        hndlPrefixReach2 S ℓ qep n b qStart qs qTot sOut ∧
        (∀ a ∈ snap.touched, a < pack.S_R)) ∨
      (∃ gq snap ch pv sP mx corrP,
        m₁ = .paused gq snap (fun a => simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1)) ∧
        m₂ = .paused gq ch pv sP mx ∧
        (∃ sid, gq = .inl (.inr (.startDR sid))) ∧ (BitCodec.encode gq).length ≤ nIO ∧
        hndlPrefixInvP S ℓ (mpArgsOfBundle MP_b) qep w n hWin b qStart qs k gq snap pv sP ∧
        hndlPrefixReachP S ℓ qep n b qStart qs gq pv sP ∧
        (∀ a ∈ snap.touched, a < pack.S_R) ∧
        ∀ a : { r : (BhG S ℓ).Range gq // P_bh gq r },
          HndlAdvResBounded P_bh nIO corrP qTot
            (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) (mx a.1)))
  have hMidEq : ∀ m₁ m₂, MidRel m₁ m₂ →
      simulateQ evM
        (eval2ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot flip m₁) =
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (R_rs.eval2 m₂ flip qTot false) := by
    intro m₁ m₂ hM
    refine optionT_lift_inj false (Coup.eq ?_)
    rcases hM with ⟨bOut, snap, sOut, rfl, rfl, hI2, hR2, _⟩ |
        ⟨gq, snap, ch, pv, sP, mx, corrP, rfl, rfl, hPau, hLen, hIP, hRP, hMem, hBRmx⟩
    · dsimp only [eval2ProjRes, _root_.ReductionDsl.TwoStageCostedReduction.eval2]
      rw [pure_bind, simulateQ_bind, OptionT.lift_bind]
      have hC := coup_simMPrim_of_phaseOKG hWin hLaw hPtW hP_mp hSpqr_mp
        (pack.hCoupFin qTot snap sOut bOut flip le_rfl hI2 hR2)
      rw [← simulateQ_evalMPrimHonest_restrictAnsPred hPtLe MP_b hP hSpqr, id_map] at hC
      have hC' := coup_eq_right hC
        (congrArg OptionT.lift (congrArg (simulateQ (restrictAnsPred (SessHonestAns ℓ)))
          (hLiftFin (.cons sOut (.cons bOut (.cons flip .nil))))))
      refine coup_of_eq_right
        (bind_pure (OptionT.lift (simulateQ (restrictAnsPred (SessHonestAns ℓ))
          (R_rs.finish.eval (.cons sOut (.cons bOut (.cons flip .nil))))))).symm ?_
      exact hC'.bind fun pr o ho => by simp only [simulateQ_pure, OptionT.lift_pure]; exact Coup.pure ho
    · dsimp only [eval2ProjRes, _root_.ReductionDsl.TwoStageCostedReduction.eval2]
      simp only [simulateQ_bind, OptionT.lift_bind]
      have hCRes0 := coup_simMPrim_of_phaseOKG_and_pred hWin hLaw hPtW hP_mp hSpqr_mp
        (pack.hCoupRes snap pv sP gq flip hPau hLen hIP hRP)
        (Q := fun q => hndlPrefixReach2 S ℓ qep n b qStart qs qTot q.2)
        (pack.hReach.2.2.2.1 gq pv sP flip hPau hLen hRP)
      rw [← simulateQ_evalMPrimHonest_restrictAnsPred hPtLe MP_b hP hSpqr] at hCRes0
      have hLeftRes : ∀ pr ∈ support (simulateQ evM
          (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
              R.resumeP R.tRes snap [flip]))),
          ∀ a ∈ pr.2.touched, a < pack.S_R := by
        intro pr hpr
        have hprAt := support_restrictAnsPred_mono hHonSub _ _ (mem_support_of_mem_support_simulateQ _ _ hpr)
        obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hRes gq snap pv sP flip hPau hLen hIP hRP hMem
        exact (post_of_stepAt_evalRAMPhase hH hprAt).1
      let rMapRes : ((e2eTargetGameCodecSat S ℓ Pt w).R.prod (PrefixExecSigmaTy S ℓ Pt)).denote →
          (BhG S ℓ).Range gq × (PrefixExecSigmaTy S ℓ Pt).denote :=
        fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec gq p.1, p.2)
      have hResEq := congrArg
        (fun m => OptionT.lift (rMapRes <$> simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) m))
        (hLiftRes (.cons sP (.cons pv (.cons flip .nil))))
      have hCRes1 := coup_eq_right (coup_strengthen_left hCRes0 hLeftRes) hResEq
      have hBindRes :
          (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
              (R_rs.resume.eval (.cons sP (.cons pv (.cons flip .nil))))) >>= fun x =>
            OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
              (_root_.ReductionDsl.runFuel (C := e2eTargetGameCodec S ℓ Pt) R_rs.handlePost false
                (mx ((e2eTargetGameCodec S ℓ Pt).rdec gq x.1)) qTot x.2)) >>= fun y =>
            OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
              (R_rs.finish.eval (.cons y.2 (.cons y.1 (.cons flip .nil)))))) =
          (OptionT.lift
            ((fun p => ((e2eTargetGameCodecSat S ℓ Pt w).rdec gq p.1, p.2)) <$>
              simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                (R_rs.resume.eval (.cons sP (.cons pv (.cons flip .nil))))) >>= fun q =>
            OptionT.lift
              (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                (_root_.ReductionDsl.runFuel (C := e2eTargetGameCodec S ℓ Pt) R_rs.handlePost false
                  (mx q.1) qTot q.2) >>= fun y =>
              simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                (R_rs.finish.eval (.cons y.2 (.cons y.1 (.cons flip .nil)))))) := by
        simp only [← OptionT.lift_bind, bind_map_left]; rfl
      refine coup_of_eq_right hBindRes ?_
      refine hCRes1.bind fun pr1 q1 hRel1 => ?_
      obtain ⟨hMem1, ⟨_, hDec1, hTight1, hI2_1⟩, hR2_1⟩ := hRel1
      have hGood1 : P_bh gq (ws.game.decR gq pr1.1) := by
        rw [hDec1]; exact hndlBhGoodAns_of_tight hTight1
      rw [dite_pos_cls hGood1, hDec1]
      simp only [simulateQ_bind, OptionT.lift_bind]
      refine (hndlPrefixWrap_proj_coup_loop2 S ℓ MP_b qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k
        pack hNE hnDhIO hwInst (mx q1.1) corrP qTot pr1.2 q1.2 le_rfl
        (by rw [← hDec1]; simpa using hBRmx ⟨ws.game.decR gq pr1.1, hGood1⟩) hI2_1 hR2_1 hMem1).bind
        fun pr2 q2 hRel2 => ?_
      obtain ⟨hbEq, m₂, hm₂, hI2_2, hR2_2⟩ := hRel2
      rw [hbEq]
      have hCFin := coup_simMPrim_of_phaseOKG hWin hLaw hPtW hP_mp hSpqr_mp
        (pack.hCoupFin m₂ pr2.2 q2.2 q2.1 flip hm₂ hI2_2 hR2_2)
      rw [← simulateQ_evalMPrimHonest_restrictAnsPred hPtLe MP_b hP hSpqr, id_map] at hCFin
      have hCFin' := coup_eq_right hCFin
        (congrArg OptionT.lift (congrArg (simulateQ (restrictAnsPred (SessHonestAns ℓ)))
          (hLiftFin (.cons q2.2 (.cons q2.1 (.cons flip .nil))))))
      refine coup_of_eq_right
        (bind_pure (OptionT.lift (simulateQ (restrictAnsPred (SessHonestAns ℓ))
          (R_rs.finish.eval (.cons q2.2 (.cons q2.1 (.cons flip .nil))))))).symm ?_
      exact hCFin'.bind fun pr3 o ho => by simp only [simulateQ_pure, OptionT.lift_pure]; exact Coup.pure ho
  -- Stage-1 loop coupling (`runProjStage1Res` ↔ `R_rs.run1 >>= finishMid`)
  let finishMid (mid : _root_.ReductionDsl.Mid (BhG S ℓ) Bool R_rs.π.denote R_rs.σ.denote PrefixCtx) :
      OracleComp (unifSpec + SessGA ℓ)
        (PrefixCtx × _root_.ReductionDsl.Mid (BhG S ℓ) Bool R_rs.π.denote R_rs.σ.denote PrefixCtx) :=
    match mid with
    | .done bOut sOut =>
        R_rs.chDone.eval (.cons sOut (.cons bOut .nil)) >>= fun ch => pure (ch, .done bOut sOut)
    | .paused t ch pv sP cont => pure (ch, .paused t ch pv sP cont)
  have hLoop1Coup : ∀ (oa : OracleComp (unifSpec + BhG S ℓ) Bool) (corr : ℕ → Bool) (m : ℕ)
      (snap : RAMSnapshot numRegs) (s : (PrefixExecSigmaTy S ℓ Pt).denote),
      m ≤ qTot →
      HndlAdvResBounded P_bh nIO corr m (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) →
      hndlPrefixInv1 S ℓ (mpArgsOfBundle MP_b) qep w n hWin b qStart qs k m snap s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k m s →
      (∀ a ∈ snap.touched, a < pack.S_R) →
      Coup (fun o₁ o₂ => o₁.1 = o₂.1 ∧ MidRel o₁.2 o₂.2)
        (OptionT.lift (simulateQ evM
          (runProjStage1Res S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k
            (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) oa) m snap)))
        (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (R_rs.run1 false oa m s >>= finishMid))) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure bOut =>
        intro corr m snap s hm _ hI1 hR1 hMem
        dsimp only [runProjStage1Res, _root_.ReductionDsl.TwoStageCostedReduction.run1, finishMid]
        simp only [OracleComp.construct_pure, simulateQ_bind, simulateQ_pure, OptionT.lift_bind]
        have hCCD0 := coup_simMPrim_of_phaseOKG_and_pred hWin hLaw hPtW hP_mp hSpqr_mp
          (pack.hCoupCD m snap s bOut hm hI1 hR1)
          (Q := fun _ => hndlPrefixReach2 S ℓ qep n b qStart qs qTot s)
          (pack.hReach.2.2.1 m s bOut hm hR1)
        rw [← simulateQ_evalMPrimHonest_restrictAnsPred hPtLe MP_b hP hSpqr, id_map] at hCCD0
        have hLeftCD : ∀ pr ∈ support (simulateQ evM
            (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                R.chDoneP R.tCD snap [bOut]))),
            ∀ a ∈ pr.2.touched, a < pack.S_R := by
          intro pr hpr
          have hprAt := support_restrictAnsPred_mono hHonSub _ _ (mem_support_of_mem_support_simulateQ _ _ hpr)
          obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hCD m snap s bOut hm hI1 hR1 hMem
          exact (post_of_stepAt_evalRAMPhase hH hprAt).1
        have hCCD1 := coup_eq_right (coup_strengthen_left hCCD0 hLeftCD)
          (congrArg OptionT.lift (congrArg (simulateQ (restrictAnsPred (SessHonestAns ℓ)))
            (hLiftCD (.cons s (.cons bOut .nil)))))
        have hMapR :
            OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
              (pure (_root_.ReductionDsl.Mid.done bOut s) >>= finishMid)) =
            (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
              (R_rs.chDone.eval (.cons s (.cons bOut .nil)))) >>= fun ch =>
              pure (ch, _root_.ReductionDsl.Mid.done bOut s)) := by
          refine (congrArg (fun m => OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) m))
            (pure_bind (_root_.ReductionDsl.Mid.done bOut s) finishMid)).trans ?_
          dsimp only [finishMid]
          rw [simulateQ_bind, OptionT.lift_bind]
          exact bind_congr fun ch => (congrArg OptionT.lift (simulateQ_pure _ _)).trans (OptionT.lift_pure _)
        refine coup_of_eq_right hMapR ?_
        refine hCCD1.bind fun pr ch hRel => ?_
        obtain ⟨hMem', ⟨hChEq, hI2'⟩, hR2'⟩ := hRel
        simp only [OptionT.lift_pure]
        exact Coup.pure ⟨hChEq, Or.inl ⟨bOut, pr.2, s, rfl, rfl, hI2', hR2', hMem'⟩⟩
    | query_bind q mx ih =>
        intro corr m snap s hm hBR hI1 hR1 hMem
        rcases q with u | gq
        · have hBR' := hndlAdvResBounded_unpack_inl hBR
          dsimp only [runProjStage1Res, _root_.ReductionDsl.TwoStageCostedReduction.run1]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred, bind_assoc,
            OracleComp.construct_query_bind, construct_query_bind_spec, OptionT.lift_bind]
          have hU : Coup (· = ·)
              (OptionT.lift (evM (.inl u)))
              (OptionT.lift (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ) (.inl u))) := by
            dsimp only [evM, evalMPrimHonest, restrictAnsPred]; exact Coup.refl _
          exact hU.bind fun v₁ v₂ hv => by
            subst hv
            exact coup_of_eq_right
              ((OptionT.lift_bind _ _).symm.trans (congrArg OptionT.lift (simulateQ_bind _ _ _).symm))
              (ih v₁ corr m snap s hm (hBR' v₁) hI1 hR1 hMem)
        · obtain ⟨hPos, hLen, _, hBR'⟩ := hndlAdvResBounded_unpack_inr hBR
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          dsimp only [runProjStage1Res, _root_.ReductionDsl.TwoStageCostedReduction.run1]
          simp only [simulateQ_bind, simulateQ_spec_query, restrictAnsPred,
            map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
            OracleComp.construct_query_bind, construct_query_bind_spec, OptionT.lift_bind]
          by_cases hRev : gq = .inl (.inl .revealDhSecrets)
          · subst hRev
            simp only [isRevealDhSecretsQ_revDh, ↓reduceIte]
            have hInvN : InvN w (aEnc ℓ Pt) (compNatHB nIO)
                (hndlPrefixDelta S ℓ (mpArgsOfBundle MP_b) qep w n hWin b qStart qs k) (qTot + qTot + 1)
                (PrefixExecSigmaTy S ℓ Pt) ((m' + qTot + 1) + 1) snap s :=
              (show (m' + 1) + (qTot + 1) = (m' + qTot + 1) + 1 by omega) ▸ hI1
            have hSpecRev := revDhPreProg_spec (MPrimGA ℓ Pt + SessGA ℓ) hWin b qStart nIO
              (compNatFB nIO) (compNatHB nIO) (hndlPrefixDelta S ℓ (mpArgsOfBundle MP_b) qep w n hWin b qStart qs k)
              (qTot + qTot + 1) pack.S_R (stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)))
              ansChal hNE (by omega) hInvN hR1.2 hMem (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR
              hnDhIO pack.hDelta_ge pack.hHmax_le pack.hFuelA1_ge
            obtain ⟨snap', hEvRev, hI1', hMem'⟩ := hSpecRev.2.2.2.1
            have hGood : P_bh (.inl (.inl .revealDhSecrets))
                (ws.game.decR (.inl (.inl .revealDhSecrets))
                  (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
                    (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
                    (extractDhSecretsResp S ℓ Pt nDh s))) := by
              dsimp only [ws, prefixWire, nDh]; rw [hSpecRev.2.1]; exact hndlBhGoodAns_revealDhSecrets hSpecRev.1
            have hRsRev : R_rs.handlePre.eval
                (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)) =
                pure (.inl ((dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh).eval
                  (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)), s)) := by
              let q0 := (e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))
              change (if (isRevealDhSecretsE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT
                          (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = true
                      then pure (Sum.inl ((dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh).eval
                            (.cons s (.cons q0 .nil)), s))
                      else _) = _
              have hT : (isRevealDhSecretsE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT
                  (σ := PrefixExecSigmaTy S ℓ Pt)).eval (.cons s (.cons q0 .nil)) = true := by
                rw [isRevealDhSecretsE2EE_eval]; rfl
              rw [hT]; rfl
            have hEvRev' : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
                (stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets))) snap
                (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG S ℓ).Domain)) =
                pure (false :: BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s), snap') := hEvRev
            have hDecEq : ws.game.decR (.inl (.inl .revealDhSecrets))
                (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
                  (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
                  (extractDhSecretsResp S ℓ Pt nDh s)) =
                (e2eTargetGameCodec S ℓ Pt).rdec (.inl (.inl .revealDhSecrets))
                  ((dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh).eval
                    (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil))) :=
              (hSpecRev.2.1).trans
                (rdec_dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh s
                  ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets)))).symm
            let ansRev := ws.game.decR (.inl (.inl .revealDhSecrets))
                (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
                  (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
                  (extractDhSecretsResp S ℓ Pt nDh s))
            refine coup_of_eq_both ?_ ?_ (ih ansRev corr m' snap' s (by omega)
              (by simpa [ansRev, targetCorrNext] using hBR' ⟨ansRev, hGood⟩) hI1' (hndlPrefixReach1_step_down hR1) hMem')
            · have hStepL : OptionT.lift (simulateQ evM
                  (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                      (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
                      (stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets))) snap
                      (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhG S ℓ).Domain))))) =
                  pure (false :: BitCodec.encode (extractDhSecretsResp S ℓ Pt nDh s), snap') := by
                rw [hEvRev', simulateQ_pure, simulateQ_pure, OptionT.lift_pure]
              rw [hStepL, pure_bind]
              dsimp only
              rw [dite_pos_cls hGood]; rfl
            · have hStepR : OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                  (R_rs.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)))) =
                  pure (.inl ((dhSecretsGameRespE2EE S ℓ MP_b.P MP_b.sP.C MP_b.sP.K MP_b.sP.decT MP_b.sP.encT nDh).eval
                    (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc (.inl (.inl .revealDhSecrets))) .nil)), s)) :=
                (congrArg OptionT.lift
                  ((congrArg (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))) hRsRev).trans
                    (simulateQ_pure _ _))).trans (OptionT.lift_pure _)
              rw [hStepR, pure_bind]
              dsimp only
              rw [← OptionT.lift_bind, ← simulateQ_bind]
              exact congrArg (fun a => OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                (R_rs.run1 false (mx a) m' s >>= finishMid))) hDecEq.symm
          · simp only [isRevealDhSecretsQ_eq_false hRev, Bool.false_eq_true, ↓reduceIte]
            have hC0 := coup_simMPrim_of_phaseOKG_and_pred hWin hLaw hPtW hP_mp hSpqr_mp
              (pack.hCoupPre m' gq snap s hLen (by omega) hI1 hR1)
              (Q := fun res => match res with
                | .inl (_, s') => hndlPrefixReach1 S ℓ qep n b qStart qs k m' s'
                | .inr (_, pv, s') => hndlPrefixReachP S ℓ qep n b qStart qs gq pv s')
              (fun z hz => by
                rcases z with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
                · exact (pack.hReach.2.1 m' gq s hLen (by omega) hR1).1 r s' hz
                · exact (pack.hReach.2.1 m' gq s hLen (by omega) hR1).2 ch pv s' hz)
            rw [← simulateQ_evalMPrimHonest_restrictAnsPred hPtLe MP_b hP hSpqr, id_map] at hC0
            have hLeftPre : ∀ pr ∈ support (simulateQ evM
                (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                    R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) snap (BitCodec.encode gq)))),
                ∀ a ∈ pr.2.touched, a < pack.S_R := by
              intro pr hpr
              have hprAt := support_restrictAnsPred_mono hHonSub _ _ (mem_support_of_mem_support_simulateQ _ _ hpr)
              obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hPre m' snap s gq (by omega) hI1 hR1 hMem hLen
              exact (post_of_stepAt_evalRAMPhase hH hprAt).1
            have hC1 := coup_strengthen_left hC0 hLeftPre
            have hSat := (sat_qenc_eq_std_hndl S ℓ (mpArgsOfBundle MP_b) qep w (hwPos hWin) b qStart
              (∑ i ∈ Finset.range qStart, qs i) ((Finset.range qStart).sup qs) k hwInst s gq
              (instsLenLeHndl_of_reach1 hR1) hRev).1
            rw [hSat] at hC1
            have hC1' : Coup _
                (OptionT.lift (simulateQ evM
                  (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
                    (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
                      R.handlePreP (stepFuel w R.tPre R.tPreK ws.game gq) snap (BitCodec.encode gq)))))
                (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                  (R_rs.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc gq) .nil))))) := hC1
            refine coup_of_eq_right
              (y := OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                  (R_rs.handlePre.eval (.cons s (.cons ((e2eTargetGameCodec S ℓ Pt).qenc gq) .nil)))) >>= fun res =>
                OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                  ((match res with
                    | .inl (v, s') => R_rs.run1 false (mx ((e2eTargetGameCodec S ℓ Pt).rdec gq v)) m' s'
                    | .inr (c, p, s') => pure (_root_.ReductionDsl.Mid.paused gq c p s' mx)) >>= finishMid)))
              (bind_congr fun res => by
                rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
                · rw [← OptionT.lift_bind, ← simulateQ_bind]; rfl
                · rw [← OptionT.lift_bind, ← simulateQ_bind]) ?_
            refine hC1'.bind fun pr res hRel => ?_
            obtain ⟨hMem', hPreRel, hReachRes⟩ := hRel
            rcases res with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
            · obtain ⟨respBits, hp1, _, hDec, hTight, hI1'⟩ := hPreRel
              dsimp only at hp1 hDec hTight hI1' hReachRes
              have hGood : P_bh gq (ws.game.decR gq respBits) := by
                rw [hDec]; exact hndlBhGoodAns_of_tight hTight
              let ansG := ws.game.decR gq respBits
              refine coup_of_eq_both ?_ ?_ (ih ansG (targetCorrNext corr gq ansG) m' pr.2 s' (by omega)
                (by simpa [ansG] using hBR' ⟨ansG, hGood⟩) hI1' hReachRes hMem')
              · rw [hp1]; dsimp only; rw [dite_pos_cls hGood]; rfl
              · exact congrArg (fun a => OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
                  (R_rs.run1 false (mx a) m' s' >>= finishMid))) hDec.symm
            · obtain ⟨hPau, chBits, hp1, hChEq, hIP'⟩ := hPreRel
              dsimp only [finishMid] at hp1 hChEq hIP' hReachRes ⊢
              rw [hp1]
              simp only [simulateQ_pure, pure_bind, OptionT.lift_pure]
              rcases hPau with ⟨sid, hGqEq⟩
              refine Coup.pure ⟨hChEq, Or.inr ⟨gq, pr.2, ch, pv, s', mx, corr, rfl, rfl,
                ⟨sid, hGqEq⟩, hLen, hIP', hReachRes, hMem', fun a => ?_⟩⟩
              have hTC : targetCorrNext corr gq a.1 = corr := by subst hGqEq; rfl
              rw [← hTC]
              exact hndlAdvResBounded_mono (by omega : m' ≤ qTot) (hBR' a)
  -- Assemble Stage 1 + project through `stageOneOfRes`
  have hStage1 :
      Coup (fun o₁ o₂ => o₁.1 = o₂.1 ∧ MidRel o₁.2 o₂.2)
        (OptionT.lift (simulateQ evM
          (eval1ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot
            (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_A))))
        (OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (R_rs.eval1 (fun _ => B_A) () qTot false))) := by
    dsimp only [eval1ProjRes, _root_.ReductionDsl.TwoStageCostedReduction.eval1]
    simp only [simulateQ_bind, OptionT.lift_bind]
    have hCInit0 := coup_simMPrim_of_phaseOK_and_pred hWin hLaw hPtW hP_mp hSpqr_mp
      pack.hCoupInit
      (Q := fun q => hndlPrefixReach1 S ℓ qep n b qStart qs k qTot q.2)
      pack.hReach.1
    rw [← simulateQ_evalMPrimHonest_restrictAnsPred hPtLe MP_b hP hSpqr, id_map] at hCInit0
    have hLeftInit : ∀ pr ∈ support (simulateQ evM
        (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            R.initP R.tInit (RAMSnapshot.empty numRegs) []))),
        ∀ a ∈ pr.2.touched, a < pack.S_R := by
      intro pr hpr
      have hprAt := support_restrictAnsPred_mono hHonSub _ _ (mem_support_of_mem_support_simulateQ _ _ hpr)
      obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hInit
      exact (post_of_stepAt_evalRAMPhase hH hprAt).1
    have hCInit1 := coup_eq_right (coup_strengthen_left hCInit0 hLeftInit)
      (congrArg OptionT.lift (congrArg (simulateQ (restrictAnsPred (SessHonestAns ℓ)))
        (hLiftInit (.cons () .nil))))
    refine hCInit1.bind fun pr q hRel => ?_
    obtain ⟨hMem₀, ⟨_, hI1₀⟩, hR1₀⟩ := hRel
    refine coup_of_eq_right
      (y := OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (R_rs.run1 false B_A qTot q.2 >>= finishMid)))
      ((OptionT.lift_bind _ _).symm.trans
        ((congrArg OptionT.lift (simulateQ_bind _ _ _).symm).trans
          (congrArg (fun m => OptionT.lift (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) m))
            (bind_congr fun a => by cases a <;> rfl))))
      (hLoop1Coup B_A (fun _ => false) qTot pr.2 q.2 le_rfl hBRes hI1₀ hR1₀ hMem₀)
  have hStage1Proj := coup_simulateQ (stageOneOfRes (ℓ := ℓ)) hStage1
  rw [← stageOneAsProbComp_eq_stageOneOfRes] at hStage1Proj
  exact coup_mono hStage1Proj fun o₁ o₂ h => ⟨h.1, hMidEq o₁.2 o₂.2 h.2⟩

end Step4Coupling

/-! ## §5. End-to-End Honest Kernel Coupling Theorem (`hndlPrefixWrap_kernel_coupling_closed`) -/

section KernelCouplingClosed

set_option maxHeartbeats 1200000 in
/-- **Main HNDL Prefix-Wrapper Kernel Coupling & `hSessQB` Theorem (`hndlPrefixWrap_kernel_coupling_closed`):**
For any `B_A` (bounded, Forward-Secrecy guarded `TargetFsGuarded (fun _ => false)`, `nIO`-wire-fitting)
and `B_raw` agreeing with `B_A` under `eqOnAnsPred (hndlBhGoodAns w S ℓ b qStart)`:
1. Every Stage-1 output `y ∈ support oa_k` of `Rw_hndl := hndlPrefixWrapTransducer ...` on `B_raw`
   satisfies `SessHonestAns ℓ`-restricted Stage-2 query bound `qs k` (`hSessQB`).
2. Running `gameRTrackHalted` over Stage 1 + Stage 2 of `Rw_hndl` on `B_raw` is identically
   distributed (`=ᵈ`) to running `gameRTrackHalted` over `bhHndlPrefixRedWithSessionTracked` on `B_A`! -/
theorem hndlPrefixWrap_kernel_coupling_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_b : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ _kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = _kw)
    (hP : CryptoWellFormedPrimitivesδ MP_b.P) (hSpqr : SpqrOutBounded MP_b.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (hk : k < qStart)
    (flip : Bool)
    (hq32 : 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (pack : HndlPrefixCompiledPack S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (hwInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ 2 ^ (w - 2))
    {B_A B_raw : OracleComp (unifSpec + BhG S ℓ) Bool}
    (hB_A : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFs : TargetFsGuarded (fun _ => false) B_A)
    (hFit : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hEqARaw : eqOnAnsPred (spec := BhG S ℓ) (hndlBhGoodAns w S ℓ b qStart) B_A B_raw) :
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let hP_mp : CryptoWellFormedPrimitivesδ (mpArgsOfBundle MP_b).P := hP
    let hSpqr_mp : SpqrOutBounded (mpArgsOfBundle MP_b).P := hSpqr
    let Rw := hndlPrefixWrapTransducer S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k
    let ws := prefixWire S ℓ Pt
    let T := kemFailCoreTracker (St := GhostState Bytes) (Msg := Plain ℓ) (C := Bytes) MP_b.sP.C.F MP_b.sP.K
    let R_sh := bhHndlPrefixRedWithSessionTracked T MP_b.P (pqxdhKeyIndImpl1KeyHndl S MP_b.P)
      MP_b.sP.C MP_b.sP.K qep MP_b.sP.decT MP_b.sP.encT k
    let oa_sh := stageOneAsProbComp (R_sh.eval1 (fun _ => B_A) () qTot false)
    let oa_k := stageOneAsProbComp (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
      (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot))
    let runTrack (idA idB : IdentityKey) (s : BitVec 256) (X : SessAdv ℓ) : ProbComp Bool :=
      Prod.fst <$> gameRTrackHalted sampledSessionPqrOf MP_b.sP.C.F MP_b.sP.K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr MP_b.sP.C (spqrV1SessionUniformCoins MP_b.sP.C.F MP_b.sP.K) idA idB) ℓ s)
        3 qep (configRefuseEarlyBobCorr MP_b.sP.decT MP_b.sP.encT) X
    (∀ y ∈ support oa_k,
      IsQueryBoundP
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)))
        (fun q' => q'.isRight = true) (qs k)) ∧
    (oa_sh >>= fun o => runTrack o.1.idA o.1.idB o.1.spkCoins (R_sh.eval2 o.2 flip qTot false)) =ᵈ
    (oa_k >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2
          (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws o.2 flip qTot))) := by
  intro qTot hP_mp hSpqr_mp Rw ws T R_sh oa_sh oa_k runTrack
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let hw0 := hwPos hWin
  let hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨kw, hkw, hEq⟩ := hPtW; fun x => (hEq x).le.trans hkw
  let evM := evalMPrimHonest hPtLe MP_b hP hSpqr
  let P_bh := hndlBhGoodAns w S ℓ b qStart
  let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
  let p12 := proj12Wrap (S := S) (ℓ := ℓ) (MP := mpArgsOfBundle MP_b) (qep := qep) (w := w) (n := n)
    (hWin := hWin) (hLaw := hLaw) (hPtW := hPtW) (hP := hP_mp) (hSpqr := hSpqr_mp)
    (b := b) (qStart := qStart) (qs := qs) (k := k)
  let R_sem := hndlPrefixRedSemantic S ℓ MP_b.P MP_b.sP.C MP_b.sP.K qep MP_b.sP.decT MP_b.sP.encT
    b qStart qDR qInst k
  let R_g := hndlPrefixRedSemanticGuarded S ℓ MP_b.P MP_b.sP.C MP_b.sP.K qep MP_b.sP.decT MP_b.sP.encT
    b qStart qDR qInst k
  let R_rs := reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_g
  -- Step 1: `R_sh` = `R_sem`
  obtain ⟨hStep1_eq, hMQ_sem⟩ := hndlPrefixRedSemantic_stage12_eq_bhHndl S ℓ MP_b.P MP_b.sP.C MP_b.sP.K
    qep MP_b.sP.decT MP_b.sP.encT hP.toWellFormedPrimitivesδ b qStart qs k hk B_A
    (targetAdvPerInstanceBounded_of_bh hB_A) flip
  -- Step 1.5: `R_g` = `R_sem`
  obtain ⟨hG1, hG2⟩ := hndlPrefixRedSemanticGuarded_eval1_and_eval2_eq S ℓ MP_b.P MP_b.sP.C MP_b.sP.K
    qep MP_b.sP.decT MP_b.sP.encT hP b qStart qDR qInst k qTot (fun _ => B_A) false
  have hStep15_eq :
      (stageOneAsProbComp (R_g.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2 (R_g.eval2 o.2 flip qTot false)) =
      (stageOneAsProbComp (R_sem.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2 (R_sem.eval2 o.2 flip qTot false)) := by
    rw [hG1]
    refine bind_congr_of_forall_mem_support _ fun o ho => ?_
    have hoRaw : o ∈ support (R_sem.eval1 (fun _ => B_A) () qTot false) := by
      unfold stageOneAsProbComp at ho
      exact mem_support_of_mem_support_simulateQ _ _ ho
    rw [hG2 o hoRaw flip]
  have hMQ_g : ∀ o ∈ support (stageOneAsProbComp (R_g.eval1 (fun _ => B_A) () qTot false)),
      MakesAtMostQueries (R_g.eval2 o.2 flip qTot false) (qs k) := fun o ho => by
    rw [hG1] at ho
    have hoRaw : o ∈ support (R_sem.eval1 (fun _ => B_A) () qTot false) := by
      unfold stageOneAsProbComp at ho
      exact mem_support_of_mem_support_simulateQ _ _ ho
    rw [hG2 o hoRaw flip]
    exact hMQ_sem o ho
  -- Step 2: `R_g` =ᵈ `R_rs`
  have hRunTrackCongr : ∀ idA idB s (X₁ X₂ : SessAdv ℓ),
      MakesAtMostQueries X₁ (qs k) → MakesAtMostQueries X₂ (qs k) → AdvEq X₁ X₂ →
      runTrack idA idB s X₁ =ᵈ runTrack idA idB s X₂ := fun idA idB s X₁ X₂ hq₁ hq₂ hAdv => by
    have hDeqOn : deqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ) X₁ X₂ :=
      deqOnAnsPred.of_advEq _ hAdv
    have hHon2 : (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)) X₂).IsQueryBoundP
        (fun q => q matches .inr _) (qs k) := by
      have hLift : X₂.IsQueryBoundP (fun q => liftPred (fun _ => true) q = true) (qs k) :=
        isQueryBoundP_mono_pred hq₂ (by rintro (_ | _) h <;> simp [liftPred] at h ⊢) le_rfl
      have hB := isQueryBoundP_restrictAnsPred_of_deqOnAnsPred (sessHonestAns_nonempty ℓ)
        (deqOnAnsPred.refl (SessHonestAns ℓ) X₂) hLift
      exact isQueryBoundP_mono_pred hB (by rintro (_ | _) h <;> simp [liftPred] at h ⊢) le_rfl
    exact (gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ MP_b.sP.C MP_b.sP.K idA idB qep (qs k)
      hq32 s MP_b.sP.decT MP_b.sP.encT X₁ X₂ hq₁ hHon2 hDeqOn).map Prod.fst
  obtain ⟨hStep2_deq, hMQ_rs⟩ := reSampR2_hndlPrefixRedSemanticGuarded_deq S ℓ MP_b.P MP_b.sP.C MP_b.sP.K
    qep w hw0 MP_b.sP.decT MP_b.sP.encT b qStart qDR qInst k qTot (qs k) B_A flip hMQ_g
    runTrack hRunTrackCongr
  -- Steps 4a + 5: factor `Rw(B_raw)` onto `eval1ProjRes(B_A)` / `eval2ProjRes`
  have hQBTot_A : B_A.IsQueryBoundP (fun q => q.isRight = true) qTot :=
    (advGameBounded_of_bhTargetAdvPerInstanceBounded
      (Pt := Pt) S ℓ b qStart qs (sessionIOBound ℓ qep n) hB_A hFit).1
  have hBRes_A : HndlAdvResBounded P_bh (sessionIOBound ℓ qep n) (fun _ => false) qTot
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_A) :=
    hndlAdvResBounded_of_bounds P_bh (sessionIOBound ℓ qep n) B_A hQBTot_A hFs hFit
  have hBRes_raw : HndlAdvResBounded P_bh (sessionIOBound ℓ qep n) (fun _ => false) qTot
      (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_raw) := by
    rw [← hEqARaw]; exact hBRes_A
  obtain ⟨hFac1_raw, hFac2_raw⟩ := hndlPrefixWrap_factor_res S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW
    hP_mp hSpqr_mp hℓ b qStart qs k flip hwInst pack hSR_bank hNE hnDhIO B_raw hBRes_raw
  rw [← hEqARaw] at hFac1_raw
  -- Transport `oa_k` through `evM` and `stageOneOfRes`
  have hOaK_eq : oa_k = simulateQ (stageOneOfRes (ℓ := ℓ))
      (simulateQ evM (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot))) := by
    dsimp only [oa_k]
    rw [stageOneAsProbComp_eq_stageOneOfRes]
    congr 1
    rw [← QueryImpl.simulateQ_compose, ← evalMPrimHonest_compose_restrictAnsPred hPtLe MP_b hP hSpqr,
      QueryImpl.simulateQ_compose]
  have hOaK_map : Prod.map id (midToRes P_bh p12) <$> oa_k =
      simulateQ (stageOneOfRes (ℓ := ℓ))
        (simulateQ evM (eval1ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot
          (simulateQ (restrictAnsPred (spec := BhG S ℓ) P_bh) B_A))) := by
    rw [hOaK_eq]
    have hM1 : Prod.map id (midToRes P_bh p12) <$>
        simulateQ (stageOneOfRes (ℓ := ℓ))
          (simulateQ evM (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot))) =
        simulateQ (stageOneOfRes (ℓ := ℓ))
          (Prod.map id (midToRes P_bh p12) <$>
            simulateQ evM (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (Rw.eval1Kernel w RAMMacros.none ws (fun _ => B_raw) () qTot))) :=
      (simulateQ_map (stageOneOfRes (ℓ := ℓ)) _ _).symm
    rw [hM1, ← simulateQ_map, ← simulateQ_map, hFac1_raw]
  -- Step 4b: couple `Prod.map id (midToRes P_bh p12) <$> oa_k` ↔ `stageOneAsProbComp (R_rs.eval1 B_A ())`
  have hCoup4 := hndlPrefixWrap_proj_coup_reSamp S ℓ MP_b qep w n hWin hLaw hPtW hP_mp hSpqr_mp
    b qStart qs k flip pack hNE hnDhIO hwInst B_A hBRes_A
  dsimp only at hCoup4
  rw [← hOaK_map] at hCoup4
  -- Helper: Stage-2 restricted equality for every `y ∈ support oa_k`
  have hEv2Res : ∀ y ∈ support oa_k,
      simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
        (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
          (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)) =
      simulateQ evM
        (eval2ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot flip
          (midToRes P_bh p12 y.2)) := by
    intro y hy
    rw [hOaK_eq] at hy
    have hy1 := mem_support_of_mem_support_simulateQ _ _ (mem_support_of_mem_support_simulateQ _ _ hy)
    rw [← QueryImpl.simulateQ_compose, ← evalMPrimHonest_compose_restrictAnsPred hPtLe MP_b hP hSpqr,
      QueryImpl.simulateQ_compose, hFac2_raw y hy1]
  -- Part 1: `hSessQB` on `B_raw`
  have hSessQB : ∀ y ∈ support oa_k,
      IsQueryBoundP
        (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot)))
        (fun q' => q'.isRight = true) (qs k) := by
    intro y hy
    have hyMap : (y.1, midToRes P_bh p12 y.2) ∈ support (Prod.map id (midToRes P_bh p12) <$> oa_k) := by
      rw [support_map]; exact Set.mem_image_of_mem _ hy
    obtain ⟨o₂, ho₂, _, hEq2⟩ := exists_right_of_coup_lift hCoup4 hyMap
    rw [hEv2Res y hy, hEq2]
    have hLift : (R_rs.eval2 o₂.2 flip qTot false).IsQueryBoundP
        (fun q => liftPred (fun _ => true) q = true) (qs k) :=
      isQueryBoundP_mono_pred (hMQ_rs o₂ ho₂) (by rintro (_ | _) h <;> simp [liftPred] at h ⊢) le_rfl
    have hB := isQueryBoundP_restrictAnsPred_of_deqOnAnsPred (sessHonestAns_nonempty ℓ)
      (deqOnAnsPred.refl (SessHonestAns ℓ) _) hLift
    exact isQueryBoundP_mono_pred hB (by rintro (_ | _) h <;> simp [liftPred] at h ⊢) le_rfl
  -- Part 2: `=ᵈ` across Steps 1 + 1.5 + 2 + 4
  have hStep4_deq :
      (stageOneAsProbComp (R_rs.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2 (R_rs.eval2 o.2 flip qTot false)) =ᵈ
      (oa_k >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2
          (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws o.2 flip qTot))) := by
    -- First replace `Rw.eval2Kernel` with `unRestrictSess (simulateQ evM (eval2ProjRes (midToRes ...)))`
    have hDeqSwap :
        (oa_k >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2
            (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
              (Rw.eval2Kernel w RAMMacros.none ws o.2 flip qTot))) =ᵈ
        ((Prod.map id (midToRes P_bh p12) <$> oa_k) >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2
            (unRestrictSess (simulateQ evM
              (eval2ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot flip o.2)))) := by
      rw [bind_map_left]
      let : MeasurableSpace Bool := ⊤
      refine evalDistEq_iff_evalDist_eq.mpr
        (OracleComp.evalDist_bind_congr_of_support oa_k _ _ fun y hy => ?_)
      have hEqU : eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
          (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot))
          (unRestrictSess (simulateQ evM
            (eval2ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot flip
              (midToRes P_bh p12 y.2)))) := by
        unfold eqOnAnsPred
        rw [simulateQ_restrictAnsPred_unRestrictSess, hEv2Res y hy]
      have hq1 : (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (simulateQ (simMPrimAdv ℓ Pt MP_b (SessGA ℓ))
            (Rw.eval2Kernel w RAMMacros.none ws y.2 flip qTot))).IsQueryBoundP
          (fun q => q matches .inr _) (qs k) :=
        isQueryBoundP_mono_pred (hSessQB y hy) (fun q hq => by cases q <;> simp at hq ⊢) le_rfl
      have hq2 : (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (unRestrictSess (simulateQ evM
            (eval2ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot flip
              (midToRes P_bh p12 y.2))))).IsQueryBoundP
          (fun q => q matches .inr _) (qs k) := by
        rw [← hEqU]; exact hq1
      exact ((gameRTrackHalted_deq_of_bothHonest (Pt := Pt) ℓ MP_b.sP.C MP_b.sP.K
        y.1.1 y.1.2.1 qep (qs k) hq32 y.1.2.2 MP_b.sP.decT MP_b.sP.encT _ _ hq1 hq2
        (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_eqOnAnsPred hEqU)).map
        Prod.fst).evalDist_eq
    -- Now couple `R_rs` with `unRestrictSess (simulateQ evM (eval2ProjRes ...))` via `hCoup4`
    have hCoup4' := coup_strengthen_right hCoup4 (fun o₂ ho₂ => hMQ_rs o₂ ho₂)
    have hDeqProj :
        ((Prod.map id (midToRes P_bh p12) <$> oa_k) >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2
            (unRestrictSess (simulateQ evM
              (eval2ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot flip o.2)))) =ᵈ
        (stageOneAsProbComp (R_rs.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
          runTrack o.1.1 o.1.2.1 o.1.2.2 (R_rs.eval2 o.2 flip qTot false)) := by
      refine evalDistEq_bind_of_coup hCoup4' _ _ fun o₁ o₂ hRel => ?_
      obtain ⟨⟨hCtx, hEq2⟩, hMQ₂⟩ := hRel
      rw [hCtx]
      have hEqU : eqOnAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ)
          (R_rs.eval2 o₂.2 flip qTot false)
          (unRestrictSess (simulateQ evM
            (eval2ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot flip o₁.2))) := by
        unfold eqOnAnsPred
        rw [simulateQ_restrictAnsPred_unRestrictSess, hEq2]
      have hHonU : (simulateQ (restrictAnsPred (spec := SessGA ℓ) (SessHonestAns ℓ))
          (unRestrictSess (simulateQ evM
            (eval2ProjRes S ℓ (mpArgsOfBundle MP_b) qep w n hWin hLaw hPtW hP_mp hSpqr_mp b qStart qs k qTot flip o₁.2)))).IsQueryBoundP
          (fun q => q matches .inr _) (qs k) := by
        have hLift : (R_rs.eval2 o₂.2 flip qTot false).IsQueryBoundP
            (fun q => liftPred (fun _ => true) q = true) (qs k) :=
          isQueryBoundP_mono_pred hMQ₂ (by rintro (_ | _) h <;> simp [liftPred] at h ⊢) le_rfl
        have hB := isQueryBoundP_restrictAnsPred_of_deqOnAnsPred (sessHonestAns_nonempty ℓ)
          (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_eqOnAnsPred hEqU)
          hLift
        exact isQueryBoundP_mono_pred hB (by rintro (_ | _) h <;> simp [liftPred] at h ⊢) le_rfl
      exact ((gameRTrackHalted_deq_of_honestBound (Pt := Pt) ℓ MP_b.sP.C MP_b.sP.K
        o₂.1.1 o₂.1.2.1 qep (qs k) hq32 o₂.1.2.2 MP_b.sP.decT MP_b.sP.encT _ _ hMQ₂ hHonU
        (Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsPred.of_eqOnAnsPred hEqU)).map
        Prod.fst).symm
    exact hDeqProj.symm.trans hDeqSwap.symm
  refine ⟨hSessQB, ?_⟩
  have h1 : (oa_sh >>= fun o => runTrack o.1.idA o.1.idB o.1.spkCoins (R_sh.eval2 o.2 flip qTot false)) =ᵈ
      (stageOneAsProbComp (R_sem.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2 (R_sem.eval2 o.2 flip qTot false)) := by
    rw [hStep1_eq runTrack]
  have h15 : (stageOneAsProbComp (R_sem.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2 (R_sem.eval2 o.2 flip qTot false)) =ᵈ
      (stageOneAsProbComp (R_g.eval1 (fun _ => B_A) () qTot false) >>= fun o =>
        runTrack o.1.1 o.1.2.1 o.1.2.2 (R_g.eval2 o.2 flip qTot false)) := by
    rw [hStep15_eq]
  exact h1.trans (h15.trans (hStep2_deq.trans hStep4_deq))

end KernelCouplingClosed

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapCoup
