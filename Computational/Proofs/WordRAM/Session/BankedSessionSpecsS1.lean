/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Base -- proof-setup: allow-public-import S1 base reducers, cost absorptions, and closed spkLeakRedU appear in S1 specs
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.DesComb
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.CompLoops
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SpkCompile
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Linarith

/-!
# Slice `s1` (`#25`–`#29` + `spkLeakRedU`) `SessAdv1Spec` & `SessCoin1Spec` Adapters (`BankedSessionSpecsS1`)

**Not trusted.** Instantiates the 6 Slice `s1` fields of `SessionRedsPhaseSpecs` (`spkLeakRed`,
`spkLeakRedU`, `hop2PrgRedK`, `hop2PrfRedK`, `epoch0Red`, `uniformStartRed`) on
`dynSessionRAMRedsTight` at `bPrim = fun pq => sessAllPrimCap ℓ pq.1` and `sessPhaseTimeStd`:

* **Unconditionally closed (`0` open hypotheses):**
  - `spkLeakRedU`: all runtime phase specs (`hQOutSem` + `hPhases`) closed via
    `dynSpkLeakRedU_s1RuntimePhases`.
  - Register bounds `6 ≤ .r ∧ .r ≤ 256` (`r = 16`), outer-fuel bounds `≤ sessPhaseTimeStd`,
    `RAMPhaseHaltsStepAt` (`memOK := · < bankSz w`), `SessHonestAns (sessRefuseCtCap ℓ) w` on
    `epoch0Red` & `uniformStartRed`, `RAMPhaseCanonQueriesWhere`, `qPrim ≤ c_map`, `qGame` &
    `hQOutSem`, `bPrimWords ≤ 512`, and `finish`-phase `StagePhaseQBound` / `CoinPhaseQBound`
    on `spkLeakRed`, `spkLeakRedU`, `hop2PrgRedK`, and `hop2PrfRedK`.
* **Named open bundles:**
  - `SessionS1StaticBounds`: static `ramProgramBits ≤ 2 ^ 55 ∧ progLen ≤ 2 ^ 42` for the 6 `s1`
    transducers (plugs directly into the shared `dynSessionRAMRedsTight_static`).
  - `SessionS1ExtraWordBounds`: pure DSL `WCost` excess-word bounds (`primCallWords - 512` above
    the 512-word per-call base allowance) on the remaining `s1` reductions.
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (comp_renameM_queries_eq
  liftStaticC_queries_eq patchIdsInComp_queries_eq wCost_zero_of_queries_zero)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN spkHopBudgetN spkLeakRedUBudgetN
  spkSwapHybridCount)
open CryptoVerification.E2E.Abstract (ptPrfAnsBudget sessGameAnsBudget sessionAnsSlack
  sessionGameAnsBound sessionWireMin)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessionRAMReds advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt
  ansBudgetSum evalRAMPhase ramProgramBits restrictAnsAt stepFuel)
open _root_.MainSecurity.RAMBound (nativeWire)
open _root_.ReductionDsl (Comp CostedReduction Env Expr Iface Ops Sig Ty Var atomicSessionOps
  atomicSig coinOnlyIface e2eSessionCodec extractPtPrfBaseIface)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2RInProg (spkHop2PrfProgHaltedReal
  spkHop2PrfProgHaltedTier1 spkHop2PrgProgHaltedReal spkHop2PrgProgHaltedTier1)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (queries_hop2InitPrfTrackC
  queries_hop2StepTrackC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC_queries)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkInitHaltedC_queries)
open Computational.Proofs.Game.PromotedCostedReds.SpkHop2RInDefs (hop2ChallTy prfOracleMode)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl PostLe SampQTbl TEmbed liftC liftRed
  liftC_cost_le postC_get)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso ramPhaseCanonQueriesWhere_of_desSerOK_wireIso
  wireQDom_of_compQFit)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 compileRedB desSerOKG_of_desSerOK
  phaseOKG_of_genOKC wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (SampCodeOK asmExtCodeC
  concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW Repr ValFitsW gsupp numRegs
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComb (Repr_lower_all)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK Repr_valFitsW fits_mono
  pairLoadCode pairLoadCode_exec serPreCode_exec)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC queries_reSampC reSampC reSampI
  reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCHT)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost wCost_of_guarded)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (CoinPhaseQBound CoinPhaseQSpec)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound primCallWords
  stageQBufOKWhere stageQBufOKWhere_true_iff)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (coinQBufOK_of_sessCoinBase
  sessBasePtPrfQueryCodeTight_canonOn sessCoinBaseQueryCodeTight_canonOn
  stageQBufOK_of_sessBasePtPrf)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (PrimQWithin
  phaseOKG_wCost_ramRunPhase_q primQWithin_restrictAnsAt_iff_wCost2
  sessAllPrimCap_le_spkOpCapTight splitQWithin_restrictAnsAt_iff_wCost3
  wCost_evalRAMPhase_wireIso wtStageExtra wtStageGame wtStagePrim)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (AllGameQueriesWhere SessAdv1Spec
  SessCoin1Spec sessAdv1Spec_hQOutSem_of_qGame_le sessPhaseTimeStd sessQueryMaxPtPrf
  sessRefuseCtCap)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Base (asmCompileComp_of_exprPE_HT
  asmCompileComp_of_exprPE_canon compileExpr_hop2ExtCode_okT dynSpkLeakRedU_s1RuntimePhases
  hmax_spkSess_le_bankSz nativeRC_fuel_le_sessPhaseTimeStd queries_le_of_queriesIn
  queries_subadd sessBasePtPrfExtCodeCTight_extOKCHaltOn sessCoinBaseExtCodeCTight_extOKCHaltOn
  shortAnsAt_le_sessBasePtPrfAnsPredTight shortAnsAt_le_sessCoinBaseAnsPredTight
  wCost_zero_of_unit)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey dynInTy elimDynComp
  elimDynComp_queries liftStaticC pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynEpoch0Red dynHop2PrfRedKTier1
  dynHop2PrgRedKTier1 dynPatchInitOnlyRed dynSpkLeakRedTier1 dynUniformStartRed
  elimDynInitOnlyRed mkInitOnlyDynRed patchIdsInComp)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynEpoch0Red_redOps_spqrSplit
  dynHop2PrfRedKTier1_redOps_spqrSplit dynHop2PrgRedKTier1_redOps_spqrSplit
  dynSpkLeakRedTier1_redOps_spqrSplit dynUniformStartRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSpkLeakRedTier1_gameQueries_le
  dynSpkLeakRedTier1_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynEpoch0Red_sessHonestAns
  dynEpoch0Red_size_and_costs dynEpoch0Red_tightRuntime dynEpoch0Red_wOpSamp_le
  dynHop2PrfRedKTier1_runtimeBounds dynHop2PrfRedKTier1_size_and_costs
  dynHop2PrfRedKTier1_totalQueries_le dynHop2PrfRedKTier1_wOpSampNonPtEq_le
  dynHop2PrgRedKTier1_runtimeBounds dynHop2PrgRedKTier1_size_and_costs
  dynHop2PrgRedKTier1_wOpSampNonPtEq_le dynSessionRAMRedsTight
  dynSessionRAMRedsTight_regs_bounds dynSpkLeakRedTier1_size_and_costs
  dynSpkLeakRedTier1_tightRuntime dynUniformStartRed_sessHonestAns
  dynUniformStartRed_size_and_costs dynUniformStartRed_tightRuntime dynUniformStartRed_wOpSamp_le)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos wOpSamp)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb compileRedB_reSampR
  dropSamplePtC dropSamplePtC_cost dropSamplePtC_queries liftC_queries_wBaseQ_eq liftSessBaseRed
  liftSessCoinBaseRed noSamplePt_sessCoinPt_liftC noSamplePt_sessPt_liftC ptStbl ptStblC reSampEC
  sessBaseIface sessBaseReSampFn sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface
  sessCoinBaseReSampFn sessCoinBaseReSampWireBij sessCoinBaseWireBij sessPtIface sessTblC wBaseQ
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (encode_nat_length_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok
  pureOkOpB sessOkOpB sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileComp_sessSpqrExtCode_ok35HT
  nativeRC_finish_touched_lt nativeRC_handle_touched_lt nativeRC_init_touched_lt
  ramPhaseHaltsStepAt_mono_post_sess sessAtomicSampCodeR_ok35HT shortAnsNonemptyAt_ptPrf)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (desSerOKG_nativeRC_finish
  desSerOKG_nativeRC_handle desSerOK_nativeRC_init flatPtCodecCode_desOKT_of_fits
  queriesIn_true_s1 ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso sessGameCodecCode_desOKT_flat
  sessGameCodecCode_desOKT_step_sharp sessGameCodecCode_serNatOKPT_flat
  sessGameCodecCode_serNatOKPT_step sessGameCodecCode_serNatOKPT_step_zero smRBits_pair_encode
  spkSessRespCap_le_sessionGameAnsBound spkSess_bool_tD_le_s1 spkSess_lay_ok_s1
  spkSess_q_tD_le_s1 spkSess_tD_ge3_s1)
open Computational.Proofs.WordRAM.Session.SpkCompile (compileSessBaseAdv compileSessCoinBase
  extractPtPrfBaseWireBij postLe_sessTblC)
open Computational.Proofs.WordRAM.Session.SpkExtCode (blockAt_finN_des blockAt_finN_ser
  blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser nativeRC
  preReSampAtomicSampCode sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit (CompPE Hop2BaseRuntimeBounds
  Hop2CoinRuntimeBounds PtEqTagWit compPE_unqueryPtEqC compileExpr_hop2ExtCode_ok
  compileSessBaseAdv_hop2_eq compileSessCoinBase_hop2_eq cost_unqueryPtEqC_bounds
  hop2Coin_compReq_le hop2Coin_tight_redGenOK1 hop2ExtCode hop2PtPrf_compReq_le
  hop2PtPrf_tight_redGenOK1 mkHop2CoinParamsTight mkHop2PtPrfParamsTight mkPtEqRet
  ptEqTagBase? ptEqTagBase?_qCost ptEqTagCoin? ptEqTagCoin?_qCost queriesIn_unqueryPtEqC
  unqueryPtEqC unqueryPtEqR wOpSampNonPtEq)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (reSamp_liftSessCoinBaseRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (reSamp_liftSessBaseRedPt_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le sessGameCodecCode smRBits
  smRMaxFlatConst smR_decR)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SessBaseTightRuntimeBounds
  SessCoinTightRuntimeBounds SpkFlatInputTy2048 mkSpkSessBaseParamsTight mkSpkSessCoinParamsTight
  sessBasePtPrfAnsPredTight sessBasePtPrfCapTight sessBasePtPrfQueryCodeTight
  sessBasePtPrf_tight_compReq_le sessBasePtPrf_tight_redGenOK1 sessCoinBaseAnsPredTight
  sessCoinBaseCapTight sessCoinBaseQueryCodeTight sessCoinBase_tight_compReq_le
  sessCoinBase_tight_redGenOK1 spkFlatInputTy2048_dynInTy_bv256
  spkFlatInputTy2048_dynInTy_hop2Chall spkFlatInputTy2048_dynInTy_prod_bv256 spkOpCapTight)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compQFit_true compReq_reSampC
  nativeRC_reSampR_eq spkSessDelta spkSessDst spkSessFB spkSessHB spkSessRespCap spkSessTD
  spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Static & Extra-Word Specification Bundles and `SessionS1PhaseSpecs` -/

/-- Static size/length predicate (`ramProgramBits ≤ 2 ^ 55 ∧ progLen ≤ 2 ^ 42`) for a 1-stage
`OracleRAMTransducer` (`SessAdv1Spec` / `SessCoin1Spec`). -/
@[expose] def SessStaticOK (R : OracleRAMTransducer) : Prop :=
  ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP ≤ 2 ^ 55 ∧
  R.initP.length + R.handleP.length + R.finishP.length ≤ 2 ^ 42

/-- Static program-bit and program-length bounds across the 6 Slice `s1` transducers of `D`
(matches `P3b-3`'s `dynSessionRAMRedsTight_static`). -/
structure SessionS1StaticBounds (D : SessionRAMReds) : Prop where
  spkLeakRed : SessStaticOK D.spk.spkLeakRed
  spkLeakRedU : SessStaticOK D.spk.spkLeakRedU
  hop2PrgRedK : ∀ j < spkSwapHybridCount, SessStaticOK (D.spk.hop2PrgRedK j)
  hop2PrfRedK : ∀ j < spkSwapHybridCount, SessStaticOK (D.spk.hop2PrfRedK j)
  epoch0Red : SessStaticOK D.epoch0Red
  uniformStartRed : SessStaticOK D.uniformStartRed


/-- **Slice `s1` (`#25`–`#29` + `spkLeakRedU`) sub-bundle of `SessionRedsPhaseSpecs`** with
field-for-field identical `SessAdv1Spec` / `SessCoin1Spec` types. -/
structure SessionS1PhaseSpecs (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (w n_red qep q : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (D : SessionRAMReds)
    (nAns_sess : ℕ := sessionGameAnsBound ℓ qep n_red)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ := fun pq => sessAllPrimCap ℓ pq.1) : Prop where
  spkLeakRed :
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      (fun _ => nAns_sess) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q (q + 1) (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl D.spk.spkLeakRed (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  spkLeakRedU :
    SessAdv1Spec ℓ Pt (PtPrfG Pt) (PtPrfG Pt)
      ptPrfAnsBudget sessQueryMaxPtPrf
      ptPrfAnsBudget sessQueryMaxPtPrf
      Unit (BitVec 256) (0 : BitVec 256) (.slotAIn 256)
      w n_red (q + 1) (q + 1) (spkLeakRedUBudgetN q)
      (sessPhaseTimeStd ℓ q (q + 1) (spkLeakRedUBudgetN q) n_red)
      primImpl D.spk.spkLeakRedU (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrgRedK : ∀ j < spkSwapHybridCount,
    SessCoin1Spec ℓ Pt (SessG ℓ)
      (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × (BitVec 256 × BitVec 256)))
      w n_red q (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      (D.spk.hop2PrgRedK j) (fun _ => True) (fun _ _ => True) bPrim
  hop2PrfRedK : ∀ j < spkSwapHybridCount,
    SessAdv1Spec ℓ Pt (SessG ℓ) (PtPrfG Pt)
      (fun _ => nAns_sess) n_red
      ptPrfAnsBudget sessQueryMaxPtPrf
      ((IdentityKey × IdentityKey) × BitVec 256) Unit () .unitAIn
      w n_red q q (spkHopBudgetN q qep ℓ)
      (sessPhaseTimeStd ℓ q q (spkHopBudgetN q qep ℓ) n_red)
      primImpl (D.spk.hop2PrfRedK j) (fun _ => True) (fun _ => True) (fun _ _ => True) bPrim
  epoch0Red :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.epoch0Red (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim
  uniformStartRed :
    SessCoin1Spec ℓ Pt (SessG ℓ)
      (fun _ => nAns_sess) n_red
      ((IdentityKey × IdentityKey) × (BitVec 256 × BitVec 256))
      w n_red q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      D.uniformStartRed (fun _ => True) (SessHonestAns (sessRefuseCtCap ℓ) w) bPrim


/-! ## §2. Query-Weight Helpers & Unified `nativeRC` Phase Reducers -/

section PhaseReducers

private theorem compPE_of_compOps {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {P : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t)
    (hc : CompOps P c) : CompPE (fun e => ExprOps P e) c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih => exact ⟨hc.1, ih hc.2⟩
  | consumeFirstM _ _ _ _ ih => exact ⟨hc.1, ih hc.2.1, hc.2.2⟩
  | foldM _ _ _ _ ih => exact ⟨hc.1, hc.2.1, ih hc.2.2⟩

private theorem valFitsW_of_desOK {S : ReductionDsl.Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : MainSecurity.RAMProgram numRegs} {o len HB tD : Nat} {t : ReductionDsl.Ty S}
    {In : List Bool → t.denote → Prop}
    (hD : Computational.Proofs.WordRAM.Compile.Phase.DesOK (spec := spec) w M enc p o len HB tD t In)
    {bs : List Bool} {v : t.denote} (hIn : In bs v) (hOK : InOK w HB bs)
    (h0 : 0 < HB) (hF : Fits w (HB + tD)) : ValFitsW w enc t v := by
  obtain ⟨g, hg⟩ := hD bs v hIn
  let c : MainSecurity.RAMCfg numRegs :=
    { pc := o, data := ⟨fun _ => HB, fun i => (bs.length :: MainSecurity.packBits w bs).getD i 0⟩
      time := 0, queries := 0, touched := ∅ }
  obtain ⟨⟨_, hpost⟩, _⟩ := hg.post c ⟨rfl, fun _ _ => rfl, hOK.2, h0, le_rfl, hF⟩ (g c) (by simp)
  exact Repr_valFitsW w enc _ _ _ t v _ hpost.1

/-- Every per-query arm of `sessGameAnsBudget ℓ qep` is bounded by `sessionGameAnsBound ℓ qep 0`
whenever `ℓ < 10 ^ 6`. -/
theorem sessGameAnsBudget_le_sessionGameAnsBound {ℓ qep : ℕ} (hℓ : ℓ < 10 ^ 6)
    (gq : (SessG ℓ).Domain) :
    sessGameAnsBudget ℓ qep gq ≤ sessionGameAnsBound ℓ qep 0 := by
  have h128 : 128 * ℓ + 2 ^ 27 ≤ 18 * ℓ + 2 ^ 28 := by
    have : 2 ^ 27 = 134217728 := by decide
    have : 2 ^ 28 = 268435456 := by decide
    omega
  rcases gq with (((_ | _) | _) | _) | _ <;>
    (dsimp only [sessGameAnsBudget, sessionGameAnsBound, sessionAnsSlack]; omega)

/-- Per-query tightening of `spkSessRespCap ℓ` to `sessGameAnsBudget ℓ qep gq`:
on `.tr`/`.ch`/`.cr`, `spkSessRespCap ℓ = 128 * ℓ + 2 ^ 27 ≤ sessGameAnsBudget ℓ qep gq`;
on `.dl`/`.ij`, `ValFitsW w` (`w ≤ 192`) bounds `ep, idx < 2 ^ 192` so the encoded `RecvResult`
has length `≤ 8 * ℓ + 780 ≤ sessGameAnsBudget ℓ qep gq`. -/
theorem smRBits_length_le_sessGameAnsBudget {ℓ qep w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (gq : (SessG ℓ).Domain)
    (v : (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) ReductionDsl.GhostStT).denote)
    (hFit : ValFitsW w (aEnc ℓ Pt)
      (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) ReductionDsl.GhostStT) v)
    (hCap : (smRBits gq v).length ≤ spkSessRespCap ℓ) :
    (smRBits gq v).length ≤ sessGameAnsBudget ℓ qep gq := by
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  rcases gq with (((s | ch) | dl) | ij) | cr
  · exact hCap
  · exact hCap
  · dsimp only [smRBits, sessGameAnsBudget]
    have hFit2 := hFit.2.1
    rcases hv2 : v.2.1 with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
    · change 1 ≤ _; omega
    · change 2 ≤ _; omega
    · rw [hv2] at hFit2; obtain ⟨hep, hidx, _⟩ := hFit2
      have lep : (BitCodec.encode ep).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hep h2pow)
      have lidx : (BitCodec.encode idx).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hidx h2pow)
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        simp only [List.length_cons, List.length_append, encode_plain_len ℓ m]; omega
  · dsimp only [smRBits, sessGameAnsBudget]
    have hFit2 := hFit.2.1
    rcases hv2 : v.2.1 with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
    · change 1 ≤ _; omega
    · change 2 ≤ _; omega
    · rw [hv2] at hFit2; obtain ⟨hep, hidx, _⟩ := hFit2
      have lep : (BitCodec.encode ep).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hep h2pow)
      have lidx : (BitCodec.encode idx).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hidx h2pow)
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]; omega
      · change (true :: true :: (BitCodec.encode ep ++ (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        simp only [List.length_cons, List.length_append, encode_plain_len ℓ m]; omega
  · exact hCap.trans (by dsimp only [spkSessRespCap, sessGameAnsBudget]; omega)

section PrivateS1Core

variable {ℓ w n_red qep q c_map : ℕ}
  {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

private def wBasePrimTag [SampleableType Pt] :
    (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)).Tag → ℕ
  | .inr (.inr _) => 0
  | _ => 1

private def wBaseGameTag [SampleableType Pt] :
    (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)).Tag → ℕ
  | .inr (.inr _) => 1
  | _ => 0

omit [BitCodec Pt] in
private theorem mkPtEqRet_queries_zero {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {td tc : Ty (atomicSig ℓ Pt)} (hp : PtEqTagWit td tc) (wt : J.Tag → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    (mkPtEqRet (J := J) hp e).queries wt (fun _ => 0) = 0 := by
  rcases hp with ⟨rfl, rfl⟩; rfl

omit [BitCodec Pt] in
private theorem unqueryPtEqC_queries_eq_of_zero {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (wt : J.Tag → ℕ) (h0 : ∀ g hp, ptEqTag? g = some hp → wt g = 0)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    (unqueryPtEqC ptEqTag? cm).queries wt (fun _ => 0) = cm.queries wt (fun _ => 0) := by
  induction cm with
  | ret _ | sample _ _ => rfl
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases h : ptEqTag? g with
    | none => rfl
    | some hp =>
      rw [mkPtEqRet_queries_zero hp wt e]; dsimp only [Comp.queries]; exact (h0 g hp h).symm
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [unqueryPtEqC, Comp.queries]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [unqueryPtEqC, Comp.queries]; rw [ih]

private def NativeS1HolesOK
    {ι_rs : Type} {T_rs : OracleSpec ι_rs} {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)}
    (A : AnsPred J_rs) (qBufW : ℕ → List Bool → Prop)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_rs)
    (R_fin : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop) : Prop :=
  ∀ (P_wire : ∀ q' : (wireSpec J_rs).Domain, (wireSpec J_rs).Range q' → Prop),
    (∀ g z y, P_wire ⟨g, z⟩ y → A g z y) →
    ∀ x : rIn.denote,
      (∃ XI, CompXB A E EC R_fin.init XI ∧ XI (.cons x .nil) ≤ spkSessXI ℓ q n_red ∧
        GenOKCHT P_wire w RAMMacros.none (aEnc ℓ Pt) A 35
          (compileComp w E EC R_fin.init) (compLen E EC R_fin.init) (compReq E EC R_fin.init)
          XI R_fin.init ∧
        GenCanonC P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35
          (compileComp w E EC R_fin.init) (compLen E EC R_fin.init) (compReq E EC R_fin.init)
          XI R_fin.init) ∧
      (∃ XS, CompXB A E EC R_fin.handle XS ∧
        (∀ fuel gq snap s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ (fuel + 1) snap s →
          Reach x (fuel + 1) s →
          XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ≤ spkSessXS ℓ q n_red) ∧
        GenOKCHT P_wire w RAMMacros.none (aEnc ℓ Pt) A 35
          (compileComp w E EC R_fin.handle) (compLen E EC R_fin.handle)
          (compReq E EC R_fin.handle) XS R_fin.handle ∧
        GenCanonC P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35
          (compileComp w E EC R_fin.handle) (compLen E EC R_fin.handle)
          (compReq E EC R_fin.handle) XS R_fin.handle) ∧
      (∃ XF, CompXB A E EC R_fin.finish XF ∧
        (∀ fuel snap s b, fuel ≤ q →
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ fuel snap s →
          Reach x fuel s →
          XF (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n_red) ∧
        GenOKCHT P_wire w RAMMacros.none (aEnc ℓ Pt) A 35
          (compileComp w E EC R_fin.finish) (compLen E EC R_fin.finish)
          (compReq E EC R_fin.finish) XF R_fin.finish ∧
        GenCanonC P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35
          (compileComp w E EC R_fin.finish) (compLen E EC R_fin.finish)
          (compReq E EC R_fin.finish) XF R_fin.finish)

private structure NativeS1PhaseData
    {ι_rs : Type} {T_rs : OracleSpec ι_rs} {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)}
    (hWin : RAMWordWindow w) (A : AnsPred J_rs) (qBufW : ℕ → List Bool → Prop)
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_rs)
    (R_fin : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (T_ram : OracleRAMTransducer)
    (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop) : Prop where
  hTeq :
    let cc := sessGameCodecCode ℓ Pt spkSessFB w (pos_of_ramWordWindow hWin)
      (spkSessTD ℓ n_red) (spkSessTS ℓ)
    T_ram = compileRedB 35 w E EC R_fin
      (nativeRC E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
        (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red))
  hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) A E EC R_fin
  hHoles : NativeS1HolesOK (w := w) (n_red := n_red) (q := q) A qBufW E EC R_fin Reach
  hLI : LayoutOK spkSessFB (spkSessHB n_red) spkSessDst (compReq E EC R_fin.init)
  hLS : LayoutOK spkSessFB (spkSessHB n_red) spkSessDst (compReq E EC R_fin.handle)
  hLF : LayoutOK spkSessFB (spkSessHB n_red) spkSessDst (compReq E EC R_fin.finish)
  hcI : R_fin.init.cost ≤ 60 * (2 ^ 29 * (q + 1))
  hcS : R_fin.handle.cost ≤ 60 * (2 ^ 29 * (q + 1))
  hcF : R_fin.finish.cost ≤ 60 * (2 ^ 22 * (q + 1))
  hSmR : ∀ x fuel gq s, fuel < q → (BitCodec.encode gq).length ≤ n_red → Reach x (fuel + 1) s →
    ∀ v ∈ gsupp J_rs A (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
    (smRBits gq v.1).length ≤ spkSessRespCap ℓ
  hAnsPred : ∀ x fuel gq s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
    Reach x (fuel + 1) s → ValFitsW w (aEnc ℓ Pt) R_fin.σ s →
    ∀ v ∈ gsupp J_rs A (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
    ansPredIn gq ((e2eSessionCodec ℓ Pt).rdec gq v.1)
  hFitsI : ∀ x, compFitsW w (aEnc ℓ Pt) A R_fin.init (.cons x .nil)
  hFitsS : ∀ x fuel gq s, fuel < q → (BitCodec.encode gq).length ≤ n_red → Reach x (fuel + 1) s →
    compFitsW w (aEnc ℓ Pt) A R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))
  hFitsF : ∀ x fuel s b, fuel ≤ q → Reach x fuel s →
    compFitsW w (aEnc ℓ Pt) A R_fin.finish (.cons s (.cons b .nil))
  hReachI : ∀ x v, v ∈ gsupp J_rs A (wireEval R_fin.init (.cons x .nil)) → Reach x q v.2
  hReachS : ∀ x fuel s, fuel < q → Reach x (fuel + 1) s →
    ∀ gq, (BitCodec.encode gq).length ≤ n_red →
    ∀ v ∈ gsupp J_rs A (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
    Reach x fuel v.2

private theorem wCost_ram_of_phaseOKG
    {ι_rs ι_out : Type} {T_rs : OracleSpec ι_rs} {T_out : OracleSpec ι_out}
    {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (e : WireIso (wireSpec J_rs) T_out) (ansW : T_out.Domain → ℕ)
    (A : AnsPred J_rs) (hPA : ∀ g z y, ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ) ⟨g, z⟩ y → A g z y)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_rs Γ t}
    {env : Env Γ} {P : MainSecurity.RAMProgram numRegs} {tMax : ℕ}
    {snap : RAMSnapshot numRegs} {inBits : List Bool}
    {Post : List Bool × RAMSnapshot numRegs → t.denote → Prop}
    (hPOK : Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG (I := J_rs)
      w RAMMacros.none (aEnc ℓ Pt) A P tMax snap inBits c env id Post)
    (wtOut : T_out.Domain → ℕ) (wtIn : (wireSpec J_rs).Domain → ℕ)
    (hw : ∀ g z, wtOut (e.toQ ⟨g, z⟩) ≤ wtIn ⟨g, z⟩)
    {B : ℕ} (hWC : WCost (fun q' y => A q'.1 q'.2 y) wtIn (wireEval c env) B) :
    WCost (fun q' y => ShortAnsAt T_out ansW q' y) wtOut
      (evalRAMPhase (spec := T_out) w RAMMacros.none P tMax snap inBits) B :=
  wCost_evalRAMPhase_wireIso e ansW wtOut w P tMax snap inBits wtIn hw B
    (phaseOKG_wCost_ramRunPhase_q w (aEnc ℓ Pt) A _ P tMax snap inBits c env id Post hPOK
      (ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ)) (fun g z y _ => hPA g z y)
      (compQFit_true A _ _) wtIn B hWC)

private theorem wCost_ram_q_of_phaseOKG
    {ι_rs ι_out : Type} {T_rs : OracleSpec ι_rs} {T_out : OracleSpec ι_out}
    {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (e : WireIso (wireSpec J_rs) T_out) (ansW : T_out.Domain → ℕ)
    (A : AnsPred J_rs) (hPA : ∀ g z y, ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ) ⟨g, z⟩ y → A g z y)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_rs Γ t}
    {env : Env Γ} {P : MainSecurity.RAMProgram numRegs} {tMax : ℕ}
    {snap : RAMSnapshot numRegs} {inBits : List Bool}
    {Post : List Bool × RAMSnapshot numRegs → t.denote → Prop}
    (hPOK : Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG (I := J_rs)
      w RAMMacros.none (aEnc ℓ Pt) A P tMax snap inBits c env id Post)
    (wtOut : T_out.Domain → ℕ) (wTag : J_rs.Tag → ℕ)
    (hw : ∀ g z, wtOut (e.toQ ⟨g, z⟩) ≤ wTag g) :
    WCost (fun q' y => ShortAnsAt T_out ansW q' y) wtOut
      (evalRAMPhase (spec := T_out) w RAMMacros.none P tMax snap inBits)
      (c.queries wTag (fun _ => 0)) :=
  wCost_ram_of_phaseOKG e ansW A hPA hPOK wtOut (fun q' => wTag q'.1) hw
    (wCost_of_guarded (fun q' y => A q'.1 q'.2 y) (fun _ _ _ _ h => h) _ _
      (wireEval_queriesWithin A (fun _ _ => True) wTag (fun _ => 0) c env (compQFit_true A _ _)))

/-- Unified `nativeRC` 3-phase runtime core shared by both `SessAdv1Spec` and `SessCoin1Spec`. -/
private theorem nativeRC_s1Phases_core
    {ansSess : (SessG ℓ).Domain → ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {ι_rs ι_out : Type} {T_rs : OracleSpec ι_rs} {T_out : OracleSpec ι_out}
    {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    [BitCodec T_out.Domain] [BitCodec (Σ q', T_out.Range q')]
    (e : WireIso (wireSpec J_rs) T_out)
    (ansW : T_out.Domain → ℕ) (hNE : ShortAnsNonemptyAt T_out ansW)
    (A : AnsPred J_rs) (hPA : ∀ g z y, ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ) ⟨g, z⟩ y → A g z y)
    (qBufW : ℕ → List Bool → Prop)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_rs)
    (R_fin : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (T_ram : OracleRAMTransducer)
    (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop)
    (D : NativeS1PhaseData (n_red := n_red) (q := q) hWin A qBufW ansPredIn E EC R_fin T_ram Reach)
    (qI qS qF : ℕ)
    (hQI_tot : R_fin.init.queries (fun _ => 1) (fun _ => 0) ≤ qI)
    (hQS_tot : R_fin.handle.queries (fun _ => 1) (fun _ => 0) ≤ qS)
    (hQF_tot : R_fin.finish.queries (fun _ => 1) (fun _ => 0) ≤ qF)
    (QBI : ∀ {r}, MainSecurity.RAMProgram r → ℕ → rIn.denote → Prop)
    (QBS : ∀ {r}, MainSecurity.RAMProgram r → ℕ → RAMSnapshot r → (SessG ℓ).Domain → Prop)
    (QBF : ∀ {r}, MainSecurity.RAMProgram r → ℕ → RAMSnapshot r → Bool → Prop)
    (hQBI : ∀ (p : MainSecurity.RAMProgram numRegs) (tMax : ℕ) x Post,
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG (I := J_rs)
        w RAMMacros.none (aEnc ℓ Pt) A p tMax
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) R_fin.init (.cons x .nil) id Post → QBI p tMax x)
    (hQBS : ∀ (p : MainSecurity.RAMProgram numRegs) (tMax : ℕ) x fuel snap s gq Post,
      fuel < q → (BitCodec.encode gq).length ≤ n_red → Reach x (fuel + 1) s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG (I := J_rs)
        w RAMMacros.none (aEnc ℓ Pt) A p tMax snap (BitCodec.encode gq)
        R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) id Post → QBS p tMax snap gq)
    (hQBF : ∀ (p : MainSecurity.RAMProgram numRegs) (tMax : ℕ) x fuel snap s b Post,
      fuel ≤ q → Reach x fuel s →
      Computational.Proofs.WordRAM.Compile.CompileSim.PhaseOKG (I := J_rs)
        w RAMMacros.none (aEnc ℓ Pt) A p tMax snap (BitCodec.encode b)
        R_fin.finish (.cons s (.cons b .nil)) id Post → QBF p tMax snap b) :
    T_ram.tStepK = [] ∧
    ∃ Inv0 : rIn.denote → ℕ → RAMSnapshot T_ram.r → Prop,
      T_ram.tInit + q * T_ram.tStep + T_ram.tFin ≤ sessPhaseTimeStd ℓ q q c_map n_red ∧
      ∀ x : rIn.denote, (BitCodec.encode x).length ≤ 4096 →
        (RAMPhaseHaltsStepAt T_out w T_ram.initP T_ram.tInit qI
          (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
          (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv0 x q snap₀)
          (RAMSnapshot.empty T_ram.r) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere T_out w qBufW
           T_ram.initP T_ram.tInit ansW (RAMSnapshot.empty T_ram.r) (BitCodec.encode x) ∧
         QBI T_ram.initP T_ram.tInit x) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T_ram.r),
          Inv0 x (fuel + 1) snap →
          ∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n_red →
            RAMPhaseHaltsStepAt T_out w T_ram.handleP T_ram.tStep qS
              (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' =>
                outBits.length ≤ ansSess gq ∧
                BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ :
                    Σ q', (SessG ℓ).Range q') =
                  BitCodec.encode gq ++ outBits ∧
                ansPredIn gq ((gameOf (SessG ℓ)).decR gq outBits) ∧
                Inv0 x fuel snap')
              snap (BitCodec.encode gq) ∧
            RAMPhaseCanonQueriesWhere T_out w qBufW T_ram.handleP T_ram.tStep ansW snap (BitCodec.encode gq) ∧
            QBS T_ram.handleP T_ram.tStep snap gq) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot T_ram.r),
          Inv0 x fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt T_out w T_ram.finishP T_ram.tFin qF
              (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere T_out w qBufW T_ram.finishP T_ram.tFin ansW snap [b] ∧
            QBF T_ram.finishP T_ram.tFin snap b) := by
  let hw0 := pos_of_ramWordWindow hWin
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n_red) (spkSessTS ℓ)
  let Tr := compileRedB 35 w E EC R_fin
    (nativeRC E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
      (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red))
  have hTeq : T_ram = Tr := D.hTeq
  suffices h : Tr.tStepK = [] ∧
      ∃ Inv0 : rIn.denote → ℕ → RAMSnapshot Tr.r → Prop,
        Tr.tInit + q * Tr.tStep + Tr.tFin ≤ sessPhaseTimeStd ℓ q q c_map n_red ∧
        ∀ x : rIn.denote, (BitCodec.encode x).length ≤ 4096 →
          (RAMPhaseHaltsStepAt T_out w Tr.initP Tr.tInit qI
            (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv0 x q snap₀)
            (RAMSnapshot.empty Tr.r) (BitCodec.encode x) ∧
           RAMPhaseCanonQueriesWhere T_out w qBufW
             Tr.initP Tr.tInit ansW (RAMSnapshot.empty Tr.r) (BitCodec.encode x) ∧
           QBI Tr.initP Tr.tInit x) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot Tr.r),
            Inv0 x (fuel + 1) snap →
            ∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n_red →
              RAMPhaseHaltsStepAt T_out w Tr.handleP Tr.tStep qS
                (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ ansSess gq ∧
                  BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ :
                      Σ q', (SessG ℓ).Range q') =
                    BitCodec.encode gq ++ outBits ∧
                  ansPredIn gq ((gameOf (SessG ℓ)).decR gq outBits) ∧
                  Inv0 x fuel snap')
                snap (BitCodec.encode gq) ∧
              RAMPhaseCanonQueriesWhere T_out w qBufW Tr.handleP Tr.tStep ansW snap (BitCodec.encode gq) ∧
              QBS Tr.handleP Tr.tStep snap gq) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot Tr.r),
            Inv0 x fuel snap →
            ∀ b : Bool,
              RAMPhaseHaltsStepAt T_out w Tr.finishP Tr.tFin qF
                (bankSz w) ansW (fun s => ∀ a ∈ s, a < bankSz w)
                (fun _ _ => True) snap [b] ∧
              RAMPhaseCanonQueriesWhere T_out w qBufW Tr.finishP Tr.tFin ansW snap [b] ∧
              QBF Tr.finishP Tr.tFin snap b) from
    hTeq.symm ▸ h
  have hw192 : w ≤ 192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  let B := Hmax (spkSessHB n_red) (spkSessDelta ℓ q n_red) q + spkSessTS ℓ
  have hBank : B ≤ bankSz w := hmax_spkSess_le_bankSz hWin hℓ hWRAM
  have hWH : Fits w B :=
    lt_of_le_of_lt hBank (by unfold bankSz; exact Nat.pow_lt_pow_right (by decide) (by omega))
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) :=
    fits_mono (by dsimp only [B]; unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) hWH
  have hFitN : Fits w n_red :=
    fits_mono (by dsimp only [B]; unfold Hmax spkSessHB spkSessDelta spkSessTS; omega) hWH
  let rc := nativeRC E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst (spkSessXI ℓ q n_red)
    (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red)
  let P_wire := ShortAnsAt (wireSpec J_rs) (ansW ∘ e.toQ)
  have hΔI : cc.tD + (35 * R_fin.init.cost + spkSessXI ℓ q n_red) ≤ spkSessDelta ℓ q n_red := by
    have := D.hcI; dsimp only [cc, sessGameCodecCode]; unfold spkSessDelta spkSessTD spkSessXI; linarith
  have hΔS : cc.tD + (35 * R_fin.handle.cost + spkSessXS ℓ q n_red) ≤ spkSessDelta ℓ q n_red := by
    have := D.hcS; dsimp only [cc, sessGameCodecCode]; unfold spkSessDelta spkSessTD spkSessXS; linarith
  have hΔF : cc.tD + (35 * R_fin.finish.cost + spkSessXF ℓ q n_red) ≤ spkSessDelta ℓ q n_red := by
    have := D.hcF; dsimp only [cc, sessGameCodecCode]; unfold spkSessDelta spkSessTD spkSessXF; linarith
  have hdstB : spkSessFB + spkSessDst < B := by
    have hHB_le : spkSessHB n_red ≤ B :=
      (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans le_rfl)
    unfold spkSessHB at hHB_le; unfold spkSessFB spkSessDst; linarith
  let Inv0 : rIn.denote → ℕ → RAMSnapshot numRegs → Prop := fun x k snap =>
    k ≤ q ∧ ∃ s : R_fin.σ.denote,
      InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ k snap s ∧
      Reach x k s ∧ ∀ a ∈ snap.touched, a < B
  refine ⟨rfl, Inv0, nativeRC_fuel_le_sessPhaseTimeStd hw0 hℓ E EC R_fin D.hcI D.hcS D.hcF, fun x _ => ?_⟩
  obtain ⟨⟨XI, hXI, hXI_le, hGenI_HT, hCanI⟩, ⟨XS, hXS, hXS_le, hGenS_HT, hCanS⟩,
    ⟨XF, hXF, hXF_le, hGenF_HT, hCanF⟩⟩ := D.hHoles P_wire hPA x
  have hGenI := D.hGen.init hXI; have hGenS := D.hGen.handle hXS; have hGenF := D.hGen.finish hXF
  refine ⟨?_, ?_, ?_⟩
  · -- `init`
    have hblkDI := blockAt_initN_des w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
      (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red)
    rw [hrIn.hdes_eq hw0 1] at hblkDI
    have hDesI0 := flatPtCodecCode_desOKT_of_fits (spec := wireSpec J_rs)
      (tD := spkSessTD ℓ n_red) (tS := spkSessTS ℓ) hw0 hPtEq rIn hrIn.hadm hrIn.hno
      RAMMacros.none (compilePhase w E EC rc.init R_fin.init) 1 (spkSessHB n_red)
      (fun bs v => bs = BitCodec.encode x ∧ v = x)
      (fun bs v ⟨hbs, hv⟩ => by
        rw [hv]; obtain ⟨he1, he2, he3⟩ := hrIn.henc x
        exact ⟨hbs.trans he1, fits_mono (hbs ▸ he2.trans (by linarith)) hCapFit, hbs ▸ he3⟩)
      (spkSess_tD_ge3_s1 ℓ n_red) hblkDI
    have hDesIT : DesOKT (spec := wireSpec J_rs) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC rc.init R_fin.init) 1 (cc.desLen rIn) (spkSessHB n_red) cc.tD rIn
        (fun bs v => bs = BitCodec.encode x ∧ v = x) := by
      dsimp only [cc]; rw [hrIn.hdesLen_eq hw0]; exact hDesI0
    have hInI : InOK w (spkSessHB n_red) (BitCodec.encode x) :=
      inOK_of_len_le (n := 2048) hw0 (hrIn.henc x).2.1 (fits_mono (by linarith) hCapFit)
        (by unfold spkSessHB; omega)
    have hlI := hGenI.1 [1] spkSessDst (1 + cc.desLen rIn + 5)
    have hblkSI := blockAt_initN_ser w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
      (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red) hlI
    have hUnitConst : flatTimeConst (.unit : Ty (atomicSig ℓ Pt)) [] ≤ 20 := by
      dsimp only [flatTimeConst]; decide
    have hUnitTS : ∀ u : Unit,
        2 * (5 + (48 * (BitCodec.encode u).length + flatTimeConst (.unit : Ty (atomicSig ℓ Pt)) []) + 5) ≤
          spkSessTS ℓ := fun u => by
      rw [encode_unit_length]; unfold spkSessTS spkSessRespCap; linarith
    have hSerI := fun lo => sessGameCodecCode_serNatOKPT_flat (spec := wireSpec J_rs) hw0 .unit
      (fun _ _ h => nomatch h) rfl RAMMacros.none (compilePhase w E EC rc.init R_fin.init) _ lo
      (Hmax (spkSessHB n_red) (spkSessDelta ℓ q n_red) q) (fun _ => True) (fun _ => True)
      (fun u _ => hUnitTS u) hblkSI
    have hDSI := desSerOK_nativeRC_init w hw0 RAMMacros.none (aEnc ℓ Pt) E EC R_fin cc spkSessFB
      (spkSessHB n_red) spkSessDst (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red)
      (spkSessXF ℓ q n_red) (spkSessDelta ℓ q n_red) q (35 * R_fin.init.cost + spkSessXI ℓ q n_red)
      hlI (fun bs v => bs = BitCodec.encode x ∧ v = x) (fun _ => ())
      (fun bs u => bs = BitCodec.encode u) hWH D.hLI hΔI hDesIT.1 (hSerI (spkSessHB n_red)).toSerNatOKP
      (fun _ _ _ => rfl) (BitCodec.encode x) x hInI ⟨rfl, rfl⟩
    have hPOKI := phaseOKG_of_genOKC hGenI rc.init le_rfl (RAMSnapshot.empty numRegs)
      (BitCodec.encode x) (.cons x .nil) hXI_le id _ (desSerOKG_of_desSerOK hDSI) (D.hFitsI x)
    have hStep0 := ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso e hw0 (aEnc ℓ Pt) A
      (fun _ _ => True) Tr.initP Tr.tInit qI B (bankSz w) ansW hNE hBank
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) R_fin.init (.cons x .nil) id _
      (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧
        ∃ s : R_fin.σ.denote,
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ q snap₀ s ∧
          Reach x q s)
      hPOKI (compQFit_true A _ _) (fun g z y _ => hPA g z y) hQI_tot
      (fun ho => nativeRC_init_touched_lt (WireIso.refl (wireSpec J_rs)) (ansW ∘ e.toQ)
        E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst (spkSessXI ℓ q n_red)
        (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red) (spkSessDelta ℓ q n_red) q le_rfl hWH D.hLI
        hΔI hDSI hInI ⟨rfl, rfl⟩ hDesIT (fun _ _ => trivial) (hSerI 0) hXI_le hGenI_HT
        (D.hFitsI x) Tr.tInit hdstB ho)
      (fun _ _ v _ hvg hp => ⟨rfl, v.2, hp.2, D.hReachI x v hvg⟩)
    exact ⟨ramPhaseHaltsStepAt_mono_post_sess T_out
        (fun _ _ h => h.1.2.elim fun s hs => ⟨h.1.1, le_rfl, s, hs.1, hs.2, h.2⟩) hStep0,
      ramPhaseCanonQueriesWhere_of_desSerOK_wireIso e ansW w (aEnc ℓ Pt) A
        (fun _ _ => True) qBufW rc.init R_fin.init hCanI le_rfl
        (35 * R_fin.init.cost + spkSessXI ℓ q n_red) Tr.tInit (RAMSnapshot.empty numRegs)
        (BitCodec.encode x) (.cons x .nil) (Nat.add_le_add_left hXI_le _) id _
        (D.hFitsI x) (wireQDom_of_compQFit J_rs R_fin.init _ (compQFit_true A _ _)) hDSI,
      hQBI Tr.initP Tr.tInit x _ hPOKI⟩
  · -- `handle`
    intro fuel snap ⟨hkle, s, hinv, hR, htch⟩ gq _ hgqLen
    have hk : fuel < q := by omega
    have hsFit : ValFitsW w (aEnc ℓ Pt) R_fin.σ s :=
      Repr_valFitsW w (aEnc ℓ Pt) _ _ _ R_fin.σ s _ hinv.2.2
    have hInS : InOK w (spkSessHB n_red) (BitCodec.encode gq) :=
      inOK_of_len_le hw0 hgqLen hFitN (by unfold spkSessHB; omega)
    have hDesST := sessGameCodecCode_desOKT_step_sharp (spec := wireSpec J_rs) hw0 hPtEq
      RAMMacros.none (compilePhase w E EC rc.step R_fin.handle) 0 (spkSessHB n_red)
      (fun bs' vR => ∃ t' : (SessG ℓ).Domain, (BitCodec.encode t').length ≤ n_red ∧
        bs' = BitCodec.encode t' ∧ vR = (e2eSessionCodec ℓ Pt).qenc t')
      (fun bs' vR ⟨t', ht', hbs', hvR⟩ =>
        ⟨t', hbs', hvR, fits_mono (hbs' ▸ ht') hFitN, by rw [hbs']; exact spkSess_q_tD_le_s1 ht' hw192⟩)
      (spkSess_tD_ge3_s1 ℓ n_red)
      (blockAt_stepN_des w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
        (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red))
    have hlS := hGenS.1 [0, 1] spkSessDst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5)
    have hblkSS := blockAt_stepN_ser w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
      (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red) hlS
    have hMaxConst : smRMaxFlatConst ℓ Pt ≤ 1024 := by dsimp only [smRMaxFlatConst, flatTimeConst]; decide
    have hFBlt : spkSessFB + 1 < spkSessHB n_red := by unfold spkSessFB spkSessHB; linarith
    have htS_le : 70 + 2 * (5 + (48 * spkSessRespCap ℓ + smRMaxFlatConst ℓ Pt) + 5) ≤ spkSessTS ℓ := by
      unfold spkSessTS spkSessRespCap; linarith
    have hSerS0 := sessGameCodecCode_serNatOKPT_step_zero (spec := wireSpec J_rs) hw0
      RAMMacros.none (compilePhase w E EC rc.step R_fin.handle) _ (spkSessHB n_red)
      (Hmax (spkSessHB n_red) (spkSessDelta ℓ q n_red) q) (spkSessRespCap ℓ) hFBlt gq htS_le hblkSS
    have hSerSHB := sessGameCodecCode_serNatOKPT_step (spec := wireSpec J_rs) hw0 RAMMacros.none
      (compilePhase w E EC rc.step R_fin.handle) _ (spkSessHB n_red)
      (Hmax (spkSessHB n_red) (spkSessDelta ℓ q n_red) q) (spkSessRespCap ℓ) hFBlt gq htS_le hblkSS
    have hDSS := desSerOKG_nativeRC_handle w RAMMacros.none (aEnc ℓ Pt) A E EC R_fin cc spkSessFB
      (spkSessHB n_red) spkSessDst (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red)
      (spkSessXF ℓ q n_red) (spkSessDelta ℓ q n_red) q (35 * R_fin.handle.cost + spkSessXS ℓ q n_red)
      hlS (fun bs' vR => ∃ t' : (SessG ℓ).Domain, (BitCodec.encode t').length ≤ n_red ∧
        bs' = BitCodec.encode t' ∧ vR = (e2eSessionCodec ℓ Pt).qenc t')
      (smRBits gq) id (fun v => (smRBits gq v).length ≤ spkSessRespCap ℓ)
      (fun bs' v => bs' = smRBits gq v) hWH D.hLS hΔS hDesST.1 fuel hk snap s hinv
      (BitCodec.encode gq) ((e2eSessionCodec ℓ Pt).qenc gq) hInS ⟨gq, hgqLen, rfl, rfl⟩
      (fun v hv => D.hSmR x fuel gq s hk hgqLen hR v hv) hSerSHB.toSerNatOKP (fun _ _ _ h => h)
    have hXS_bound := hXS_le fuel gq snap s hk hgqLen hinv hR
    have hFitsStep := D.hFitsS x fuel gq s hk hgqLen hR
    have hPOKS := phaseOKG_of_genOKC hGenS rc.step le_rfl snap (BitCodec.encode gq)
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) hXS_bound id _ hDSS hFitsStep
    have hStep0 := ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso e hw0 (aEnc ℓ Pt) A
      (fun _ _ => True) Tr.handleP Tr.tStep qS B (bankSz w) ansW hNE hBank snap
      (BitCodec.encode gq) R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) id _
      (fun outBits snap' => outBits.length ≤ ansSess gq ∧
        BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ : Σ q', (SessG ℓ).Range q') =
          BitCodec.encode gq ++ outBits ∧
        ansPredIn gq ((gameOf (SessG ℓ)).decR gq outBits) ∧
        ∃ s' : R_fin.σ.denote,
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_fin.σ fuel snap' s' ∧
          Reach x fuel s')
      hPOKS (compQFit_true A _ _) (fun g z y _ => hPA g z y) hQS_tot
      (fun ho => nativeRC_handle_touched_lt (WireIso.refl (wireSpec J_rs)) (ansW ∘ e.toQ)
        E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst (spkSessXI ℓ q n_red)
        (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red) (spkSessDelta ℓ q n_red) q le_rfl hWH D.hLS
        hΔS hk ⟨hinv, htch⟩ hDSS hInS ⟨gq, hgqLen, rfl, rfl⟩ hDesST
        (fun c hc => by obtain ⟨_, _, e3, _, _, _, e7⟩ := serPreCode_exec c; exact ⟨e3 ▸ hc.1, e7 ▸ e3 ▸ hc.2⟩)
        (fun c hqR hc => by
          obtain ⟨_, _, e3, _, e5⟩ := pairLoadCode_exec spkSessDst c
          exact ⟨by rwa [e3], by rw [e3, e5]; exact Repr_lower_all (Nat.zero_le (spkSessHB n_red)) _ _ _ hqR⟩)
        (fun v hv => D.hSmR x fuel gq s hk hgqLen hR v hv) hSerS0 hXS_bound hGenS_HT hFitsStep
        Tr.tStep hdstB ho)
      (fun outBits _ v _ hvg hp => by
        have hout := hp.1; dsimp only [id] at hout; rw [hout]
        have hqFit := valFitsW_of_desOK hDesST.1 ⟨gq, hgqLen, rfl, rfl⟩ hInS
          (by unfold spkSessHB; omega)
          (fits_mono (by
            dsimp only [B]
            have htdEq : cc.tD = spkSessTD ℓ n_red := rfl
            have hMul : spkSessDelta ℓ q n_red ≤ (q + 2) * spkSessDelta ℓ q n_red :=
              Nat.le_mul_of_pos_left _ (by omega)
            unfold Hmax; omega) hWH)
        have hvFit := (compFitsW_val w (aEnc ℓ Pt) A R_fin.handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))
          ⟨hsFit, hqFit, trivial⟩ hFitsStep v hvg).1
        have hAns : ansPredIn gq ((gameOf (SessG ℓ)).decR gq (smRBits gq v.1)) := by
          rw [smR_decR]; exact D.hAnsPred x fuel gq s hk hgqLen hR hsFit v hvg
        exact ⟨(smRBits_length_le_sessGameAnsBudget (qep := qep) hw192 gq v.1 hvFit
            (D.hSmR x fuel gq s hk hgqLen hR v hvg)).trans (hAnsSess gq),
          smRBits_pair_encode gq v.1, hAns, v.2, hp.2, D.hReachS x fuel s hk hR gq hgqLen v hvg⟩)
    exact ⟨ramPhaseHaltsStepAt_mono_post_sess T_out
        (fun _ _ h => h.1.2.2.2.elim fun s' hs' =>
          ⟨h.1.1, h.1.2.1, h.1.2.2.1, Nat.le_of_lt hk, s', hs'.1, hs'.2, h.2⟩) hStep0,
      ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) A
        (fun _ _ => True) qBufW rc.step R_fin.handle hCanS le_rfl
        (35 * R_fin.handle.cost + spkSessXS ℓ q n_red) Tr.tStep snap (BitCodec.encode gq)
        (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) (Nat.add_le_add_left hXS_bound _)
        id _ hFitsStep (wireQDom_of_compQFit J_rs R_fin.handle _ (compQFit_true A _ _)) hDSS,
      hQBS Tr.handleP Tr.tStep x fuel snap s gq _ hk hgqLen hR hPOKS⟩
  · -- `finish`
    intro fuel snap ⟨hkle, s, hinv, hR, htch⟩ b
    change RAMPhaseHaltsStepAt _ _ _ _ _ _ _ _ _ _ (BitCodec.encode b) ∧
      RAMPhaseCanonQueriesWhere _ _ _ _ _ _ _ (BitCodec.encode b) ∧ _
    have hFit1 : Fits w 1 := fits_mono (by linarith) hCapFit
    have hInF : InOK w (spkSessHB n_red) (BitCodec.encode b) :=
      inOK_of_len_le (n := 1) hw0 (by rw [encode_bool_length]) hFit1 (by unfold spkSessHB; omega)
    have hDesFT := sessGameCodecCode_desOKT_flat (spec := wireSpec J_rs) hw0 hPtEq .bool
      (fun _ _ h => nomatch h) rfl rfl RAMMacros.none (compilePhase w E EC rc.fin R_fin.finish)
      0 (spkSessHB n_red) (fun bs' b' => bs' = BitCodec.encode b')
      (fun bs' b' hb' => by
        have hl : bs'.length = 1 := by rw [hb', encode_bool_length]
        exact ⟨hb', hl ▸ hFit1, by rw [hl]; exact spkSess_bool_tD_le_s1 Pt hw192⟩)
      (spkSess_tD_ge3_s1 ℓ n_red)
      (blockAt_finN_des w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
        (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red))
    have hlF := hGenF.1 [0, 1] spkSessDst (cc.desLen .bool + 5)
    have hblkSF := blockAt_finN_ser w E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst
      (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red) hlF
    have hBoolConst : flatTimeConst (.bool : Ty (atomicSig ℓ Pt)) [] ≤ 20 := by
      dsimp only [flatTimeConst]; decide
    have hBoolTS : ∀ v : Bool,
        2 * (5 + (48 * (BitCodec.encode v).length + flatTimeConst (.bool : Ty (atomicSig ℓ Pt)) []) + 5) ≤
          spkSessTS ℓ := fun v => by
      rw [encode_bool_length]; unfold spkSessTS spkSessRespCap; linarith
    have hSerF := fun lo => sessGameCodecCode_serNatOKPT_flat (spec := wireSpec J_rs) hw0 .bool
      (fun _ _ h => nomatch h) rfl RAMMacros.none (compilePhase w E EC rc.fin R_fin.finish) _ lo
      (Hmax (spkSessHB n_red) (spkSessDelta ℓ q n_red) q) (fun _ => True) (fun _ => True)
      (fun v _ => hBoolTS v) hblkSF
    have hDSF := desSerOKG_nativeRC_finish w RAMMacros.none (aEnc ℓ Pt) A E EC R_fin cc spkSessFB
      (spkSessHB n_red) spkSessDst (spkSessXI ℓ q n_red) (spkSessXS ℓ q n_red)
      (spkSessXF ℓ q n_red) (spkSessDelta ℓ q n_red) q (35 * R_fin.finish.cost + spkSessXF ℓ q n_red)
      hlF (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH D.hLF hΔF hDesFT.1 fuel hkle snap s hinv
      (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) (hSerF (spkSessHB n_red)).toSerNatOKP
      (fun bs' v _ hbs => hbs ▸ nativeWire_decodeOut lawfulBitCodec_bool false v)
    have hXF_bound := hXF_le fuel snap s b hkle hinv hR
    have hFitsFin := D.hFitsF x fuel s b hkle hR
    have hPOKF := phaseOKG_of_genOKC hGenF rc.fin le_rfl snap (BitCodec.encode b)
      (.cons s (.cons b .nil)) hXF_bound id _ hDSF hFitsFin
    have hStep0 := ramPhaseHaltsStepAt_of_phaseOKG_q_wireIso e hw0 (aEnc ℓ Pt) A
      (fun _ _ => True) Tr.finishP Tr.tFin qF B (bankSz w) ansW hNE hBank snap
      (BitCodec.encode b) R_fin.finish (.cons s (.cons b .nil)) id _ (fun _ _ => True)
      hPOKF (compQFit_true A _ _) (fun g z y _ => hPA g z y) hQF_tot
      (fun ho => nativeRC_finish_touched_lt (WireIso.refl (wireSpec J_rs)) (ansW ∘ e.toQ)
        E EC R_fin cc spkSessFB (spkSessHB n_red) spkSessDst (spkSessXI ℓ q n_red)
        (spkSessXS ℓ q n_red) (spkSessXF ℓ q n_red) (spkSessDelta ℓ q n_red) q le_rfl hWH D.hLF
        hΔF hkle ⟨hinv, htch⟩ hDSF hInF rfl hDesFT (fun _ _ => trivial) (hSerF 0) hXF_bound
        hGenF_HT hFitsFin Tr.tFin hdstB ho)
      (fun _ _ _ _ _ _ => trivial)
    exact ⟨ramPhaseHaltsStepAt_mono_post_sess T_out (fun _ _ _ => trivial) hStep0,
      ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) A
        (fun _ _ => True) qBufW rc.fin R_fin.finish hCanF le_rfl
        (35 * R_fin.finish.cost + spkSessXF ℓ q n_red) Tr.tFin snap (BitCodec.encode b)
        (.cons s (.cons b .nil)) (Nat.add_le_add_left hXF_bound _) id _ hFitsFin
        (wireQDom_of_compQFit J_rs R_fin.finish _ (compQFit_true A _ _)) hDSF,
      hQBF Tr.finishP Tr.tFin x fuel snap s b _ hkle hR hPOKF⟩

/-- Shared exported phase/query closure proposition for `SessAdv1Spec` (`spkLeakRed`, `hop2PrfRedK`). -/
@[expose, reducible] def S1Adv1Goal (ℓ w n_red q qOut c_map : ℕ) (ansSess : (SessG ℓ).Domain → ℕ)
    (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec rIn.denote]
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (T_ram : OracleRAMTransducer) : Prop :=
  ((∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A_adv : Unit → OracleComp (unifSpec + SessG ℓ) Bool),
      (∀ a, IsQueryBoundP (A_adv a) (fun q' => q'.isRight = true) q) →
      (∀ a, AllGameQueriesWhere n_red (fun _ => True) (A_adv a)) →
      ∀ (x dIn_x : rIn.denote), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := PtPrfG Pt) ptPrfAnsBudget)
            (simulateQ (simPrimAdv primImpl (PtPrfG Pt))
              (T_ram.evalKernel w RAMMacros.none
                (advWire ℓ Pt (PtPrfG Pt) (gameOf (SessG ℓ)) dIn_x ()) A_adv x q)))
          (fun q' => q'.isRight = true) qOut) ∧
  (∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : PhaseQSpec)
    (Inv : rIn.denote → ℕ → RAMSnapshot T_ram.r → Prop),
    tInit ≤ T_ram.tInit ∧
    (∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n_red →
      tStep ≤ stepFuel w T_ram.tStep T_ram.tStepK (gameOf (SessG ℓ)) gq) ∧
    tFin ≤ T_ram.tFin ∧
    tInit + q * tStep + tFin ≤ sessPhaseTimeStd ℓ q q c_map n_red ∧
    Q_init.qPrim + q * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
    Q_init.qGame ≤ 4 ∧ Q_step.qGame ≤ 2 ∧ Q_fin.qGame ≤ 4 ∧
    Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
    Q_init.wPrimExtra + q * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (q + 1) * (n_red + 1) ∧
    (∀ x : rIn.denote, (BitCodec.encode x).length ≤ 4096 →
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w T_ram.initP tInit Q_init.qTotal
        (bankSz w) (ansBudgetSum bPrim ptPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
        (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv x q snap₀)
        (RAMSnapshot.empty T_ram.r) (BitCodec.encode x) ∧
       RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w
         (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
         T_ram.initP tInit (ansBudgetSum bPrim ptPrfAnsBudget)
         (RAMSnapshot.empty T_ram.r) (BitCodec.encode x) ∧
       StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
         T_ram.initP tInit Q_init (RAMSnapshot.empty T_ram.r) (BitCodec.encode x)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot T_ram.r), Inv x (fuel + 1) snap →
        ∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n_red →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w T_ram.handleP tStep Q_step.qTotal
            (bankSz w) (ansBudgetSum bPrim ptPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ ansSess gq ∧
              BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ :
                  Σ q', (SessG ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
              True ∧ Inv x fuel snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
            T_ram.handleP tStep (ansBudgetSum bPrim ptPrfAnsBudget) snap (BitCodec.encode gq) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
            T_ram.handleP tStep Q_step snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot T_ram.r), Inv x fuel snap → ∀ b : Bool,
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + PtPrfG Pt) w T_ram.finishP tFin Q_fin.qTotal
            (bankSz w) (ansBudgetSum bPrim ptPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun _ _ => True) snap [b] ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + PtPrfG Pt) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True))
            T_ram.finishP tFin (ansBudgetSum bPrim ptPrfAnsBudget) snap [b] ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
            T_ram.finishP tFin Q_fin snap [b])))

/-- Shared exported phase/query closure proposition for `SessCoin1Spec` (`epoch0Red`, `uniformStartRed`, `hop2PrgRedK`). -/
@[expose, reducible] def S1Coin1Goal (ℓ w n_red q c_map : ℕ) (ansSess : (SessG ℓ).Domain → ℕ)
    (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (rIn : Ty (atomicSig ℓ Pt)) [BitCodec rIn.denote]
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) (T_ram : OracleRAMTransducer) : Prop :=
  ∃ (tInit tStep tFin : ℕ) (Q_init Q_step Q_fin : CoinPhaseQSpec)
    (Inv : rIn.denote → ℕ → RAMSnapshot T_ram.r → Prop),
    tInit ≤ T_ram.tInit ∧
    (∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n_red →
      tStep ≤ stepFuel w T_ram.tStep T_ram.tStepK (gameOf (SessG ℓ)) gq) ∧
    tFin ≤ T_ram.tFin ∧
    tInit + q * tStep + tFin ≤ sessPhaseTimeStd ℓ q q c_map n_red ∧
    Q_init.qPrim + q * Q_step.qPrim + Q_fin.qPrim ≤ c_map ∧
    Q_init.bPrimWords ≤ 512 ∧ Q_step.bPrimWords ≤ 512 ∧ Q_fin.bPrimWords ≤ 512 ∧
    Q_init.wPrimExtra + q * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (q + 1) * (n_red + 1) ∧
    (∀ x : rIn.denote, (BitCodec.encode x).length ≤ 4096 →
      (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w T_ram.initP tInit Q_init.qPrim
        (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
        (fun _ snap₀ => Inv x q snap₀) (RAMSnapshot.empty T_ram.r) (BitCodec.encode x) ∧
       RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
         (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
           qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
         T_ram.initP tInit bPrim (RAMSnapshot.empty T_ram.r) (BitCodec.encode x) ∧
       CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
         T_ram.initP tInit Q_init (RAMSnapshot.empty T_ram.r) (BitCodec.encode x)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot T_ram.r), Inv x (fuel + 1) snap →
        ∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n_red →
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w T_ram.handleP tStep Q_step.qPrim
            (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
            (fun outBits snap' =>
              outBits.length ≤ ansSess gq ∧
              BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ :
                  Σ q', (SessG ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
              ansPredIn gq ((gameOf (SessG ℓ)).decR gq outBits) ∧
              Inv x fuel snap')
            snap (BitCodec.encode gq) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
            (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
              qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
            T_ram.handleP tStep bPrim snap (BitCodec.encode gq) ∧
          CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
            T_ram.handleP tStep Q_step snap (BitCodec.encode gq)) ∧
      (∀ (fuel : ℕ) (snap : RAMSnapshot T_ram.r), Inv x fuel snap → ∀ b : Bool,
          RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt) w T_ram.finishP tFin Q_fin.qPrim
            (bankSz w) bPrim (fun s => ∀ a ∈ s, a < bankSz w)
            (fun _ _ => True) snap [b] ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt) w
            (fun rawLen qbs => ∃ pq : (sessPrimSpec ℓ Pt).Domain,
              qbs = BitCodec.encode pq ∧ rawLen = qbs.length)
            T_ram.finishP tFin bPrim snap [b] ∧
          CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim
            T_ram.finishP tFin Q_fin snap [b]))

/-- Shared `SessAdv1Spec` wrapper over `nativeRC_s1Phases_core` (`spkLeakRed`, `hop2PrfRedK j`). -/
private theorem nativeRC_sessAdv1_s1Phases_budget [Inhabited Pt] [SampleableType Pt] {qOut : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (R_fin : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
        (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)))
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (T_ram : OracleRAMTransducer)
    (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    {wExI wExS : ℕ}
    (hwExTot : wExI + q * wExS ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    let _ := BR.domCodec; let _ := BR.pairCodec
    let J_rs := reSampI
      (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f
    let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let EC := reSampEC f (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode)
    let qBufW := stageQBufOKWhere (sessPrimSpec ℓ Pt) (PtPrfG Pt) sessQueryMaxPtPrf (fun _ => True)
    let wP : J_rs.Tag → ℕ := wBasePrimTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
    let wG : J_rs.Tag → ℕ := wBaseGameTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam)
    (NativeS1PhaseData (n_red := n_red) (q := q) hWin A qBufW (fun _ _ => True) E EC R_fin T_ram Reach ∧
     R_fin.init.queries (I := J_rs) wP (fun _ => 0) + q * R_fin.handle.queries (I := J_rs) wP (fun _ => 0) ≤ c_map ∧
     R_fin.init.queries (I := J_rs) wG (fun _ => 0) + q * R_fin.handle.queries (I := J_rs) wG (fun _ => 0) ≤ qOut ∧
     R_fin.init.queries (I := J_rs) wG (fun _ => 0) ≤ 4 ∧
     R_fin.handle.queries (I := J_rs) wG (fun _ => 0) ≤ 2 ∧
     R_fin.finish.queries (fun _ => 1) (fun _ => 0) = 0 ∧
     (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
       (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
       (wireEval R_fin.init (.cons x .nil)) wExI) ∧
     (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → Reach x (k + 1) s →
       WCost (fun q' y => A q'.1 q'.2 y)
         (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
         (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS)) →
    S1Adv1Goal ℓ w n_red q qOut c_map ansSess Pt primImpl rIn bPrim T_ram := by
  intro hw0 f BR _ _ J_rs A EC qBufW wP wG hPack
  let e : WireIso (wireSpec J_rs) (sessPrimSpec ℓ Pt + PtPrfG Pt) := WireIso.ofBij BR
  let ansW : (sessPrimSpec ℓ Pt + PtPrfG Pt).Domain → ℕ := ansBudgetSum bPrim (ptPrfAnsBudget (Pt := Pt))
  obtain ⟨D, hqPrimSum, hqGameSum, hqGameI, hqGameS, hQFin0, hwExI, hwExS⟩ := hPack
  have hNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + PtPrfG Pt) ansW := by
    rintro (pq | gq)
    · obtain ⟨a, ha⟩ := hbPrimNE pq; exact ⟨a, (shortAnsAt_sum_inl_iff _ _ _ _ pq a).2 ha⟩
    · obtain ⟨a, ha⟩ := shortAnsNonemptyAt_ptPrf (Pt := Pt) gq; exact ⟨a, (shortAnsAt_sum_inr_iff _ _ _ _ gq a).2 ha⟩
  have hPA := shortAnsAt_le_sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam hw0 e ansW
    (fun g z => by
      change ansW ((sessBaseWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) (extractPtPrfBaseWireBij ℓ Pt)).toQ g z) ≤ _
      rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩) <;>
        first | contradiction | exact hbPrimCap _ | exact le_rfl |
          (rcases s with _ | _ | (_ | _ | _ | _) <;> first | contradiction | exact hbPrimCap _))
  have hWtPrim : ∀ (g : J_rs.Tag) (z : (J_rs.dom g).denote), wtStagePrim (e.toQ ⟨g, z⟩) ≤ wP g := by
    rintro (⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, h⟩ | (⟨s, hs⟩ | ⟨⟩)) z <;>
      first | contradiction | exact le_rfl |
        (rcases s with _ | _ | (_ | _ | _ | _) <;> first | contradiction | exact le_rfl)
  have hWtGame : ∀ (g : J_rs.Tag) (z : (J_rs.dom g).denote), wtStageGame (e.toQ ⟨g, z⟩) ≤ wG g := by
    rintro (⟨(((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _, h⟩ | (⟨s, hs⟩ | ⟨⟩)) z <;>
      first | contradiction | exact le_rfl |
        (rcases s with _ | _ | (_ | _ | _ | _) <;> first | contradiction | exact le_rfl)
  let Q_init : PhaseQSpec := ⟨R_fin.init.queries wP (fun _ => 0), R_fin.init.queries wG (fun _ => 0), 512, wExI⟩
  let Q_step : PhaseQSpec := ⟨R_fin.handle.queries wP (fun _ => 0), R_fin.handle.queries wG (fun _ => 0), 512, wExS⟩
  let Q_fin : PhaseQSpec := ⟨0, 0, 512, 0⟩
  have hSplit1 : (fun _ : J_rs.Tag => (1 : ℕ)) = (fun g => wP g + wG g) := by
    funext g; rcases g with _ | (_ | _) <;> rfl
  obtain ⟨hStepK, Inv0, hFuelTot, hMain⟩ := nativeRC_s1Phases_core (c_map := c_map) hPtFixed hWin hℓ hAnsSess
    hWRAM e ansW hNE A hPA qBufW hrIn (fun _ _ => True) E EC R_fin T_ram Reach D
    Q_init.qTotal Q_step.qTotal Q_fin.qTotal
    (hSplit1 ▸ queries_subadd wP wG R_fin.init)
    (hSplit1 ▸ queries_subadd wP wG R_fin.handle)
    (by rw [hQFin0]; exact Nat.zero_le _)
    (fun {r} p tMax x => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
      p tMax Q_init (RAMSnapshot.empty r) (BitCodec.encode x))
    (fun {_} p tMax snap gq => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
      p tMax Q_step snap (BitCodec.encode gq))
    (fun {_} p tMax snap b => StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
      p tMax Q_fin snap [b])
    (fun _ _ x _ hPOK => by
      unfold StagePhaseQBound; rw [splitQWithin_restrictAnsAt_iff_wCost3]
      exact ⟨wCost_ram_q_of_phaseOKG e ansW A hPA hPOK wtStagePrim wP hWtPrim,
        wCost_ram_of_phaseOKG e ansW A hPA hPOK (wtStageExtra w bPrim 512)
          (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
          (fun _ _ => le_rfl) (hwExI x),
        wCost_ram_q_of_phaseOKG e ansW A hPA hPOK wtStageGame wG hWtGame⟩)
    (fun _ _ x fuel snap s gq _ hk hgq hR hPOK => by
      unfold StagePhaseQBound; rw [splitQWithin_restrictAnsAt_iff_wCost3]
      exact ⟨wCost_ram_q_of_phaseOKG e ansW A hPA hPOK wtStagePrim wP hWtPrim,
        wCost_ram_of_phaseOKG e ansW A hPA hPOK (wtStageExtra w bPrim 512)
          (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512 (BR.toQ q'.1 q'.2))
          (fun _ _ => le_rfl) (hwExS x fuel gq s hk hgq hR),
        wCost_ram_q_of_phaseOKG e ansW A hPA hPOK wtStageGame wG hWtGame⟩)
    (fun p tMax x fuel snap s b _ _ _ hPOK => by
      change StagePhaseQBound (sessPrimSpec ℓ Pt) (PtPrfG Pt) w bPrim ptPrfAnsBudget
        p tMax Q_fin snap (BitCodec.encode b)
      unfold StagePhaseQBound; rw [splitQWithin_restrictAnsAt_iff_wCost3]
      exact ⟨wCost_ram_of_phaseOKG e ansW A hPA hPOK wtStagePrim (fun q' => wtStagePrim (e.toQ q')) (fun _ _ => le_rfl)
          (wCost_zero_of_queries_zero R_fin.finish hQFin0 (.cons s (.cons b .nil)) _),
        wCost_ram_of_phaseOKG e ansW A hPA hPOK (wtStageExtra w bPrim 512)
          (fun q' => wtStageExtra w bPrim 512 (e.toQ q')) (fun _ _ => le_rfl)
          (wCost_zero_of_queries_zero R_fin.finish hQFin0 (.cons s (.cons b .nil)) _),
        wCost_ram_of_phaseOKG e ansW A hPA hPOK wtStageGame (fun q' => wtStageGame (e.toQ q')) (fun _ _ => le_rfl)
          (wCost_zero_of_queries_zero R_fin.finish hQFin0 (.cons s (.cons b .nil)) _)⟩)
  have hStepFuel : ∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n_red →
      T_ram.tStep ≤ stepFuel w T_ram.tStep T_ram.tStepK (gameOf (SessG ℓ)) gq :=
    fun _ _ _ => by rw [hStepK]; exact le_rfl
  have hQPrimTot : Q_init.qPrim + q * Q_step.qPrim + Q_fin.qPrim ≤ c_map := by dsimp only [Q_init, Q_step, Q_fin]; omega
  have hQGameTot : Q_init.qGame + q * Q_step.qGame + Q_fin.qGame ≤ qOut := by dsimp only [Q_init, Q_step, Q_fin]; omega
  have hWExSum : Q_init.wPrimExtra + q * Q_step.wPrimExtra + Q_fin.wPrimExtra ≤
      64 * c_map + 4 * (q + 1) * (n_red + 1) := by dsimp only [Q_init, Q_step, Q_fin]; omega
  exact ⟨sessAdv1Spec_hQOutSem_of_qGame_le (dA := ()) (R := T_ram)
      (qPredIn := fun _ => True) (ansPredIn := fun _ _ => True)
      (Q_init := Q_init) (Q_step := Q_step) (Q_fin := Q_fin) (Inv := Inv0)
      le_rfl hStepFuel le_rfl hQGameTot
      (fun x hx => by
        obtain ⟨⟨hHI, _, hQI⟩, hStp, hFn⟩ := hMain x hx
        exact ⟨⟨ramPhaseHaltsStepAt_mono_post_sess _ (fun _ _ h => h.2) hHI, hQI⟩,
          fun fuel snap hI gq hqP hgq =>
            ⟨(hStp fuel snap hI gq hqP hgq).1, (hStp fuel snap hI gq hqP hgq).2.2⟩,
          fun fuel snap hI b => ⟨(hFn fuel snap hI b).1, (hFn fuel snap hI b).2.2⟩⟩),
    ⟨T_ram.tInit, T_ram.tStep, T_ram.tFin, Q_init, Q_step, Q_fin, Inv0, le_rfl, hStepFuel, le_rfl,
      hFuelTot, hQPrimTot, hqGameI, hqGameS, Nat.zero_le 4, le_rfl, le_rfl, le_rfl,
      hWExSum, hMain⟩⟩

/-- Shared `SessCoin1Spec` wrapper over `nativeRC_s1Phases_core` (`epoch0Red`, `uniformStartRed`, `hop2PrgRedK j`). -/
private theorem nativeRC_sessCoin1_s1Phases_budget [Inhabited Pt] [SampleableType Pt]
    {ansSess : (SessG ℓ).Domain → ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (R_fin : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI
        (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)))
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (T_ram : OracleRAMTransducer)
    (Reach : rIn.denote → ℕ → R_fin.σ.denote → Prop)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    {wExI wExS wExF : ℕ}
    (hwExTot : wExI + q * wExS + wExF ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    let _ := BR.domCodec; let _ := BR.pairCodec
    let J_rs := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f
    let A : AnsPred J_rs := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let EC := reSampEC f (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode)
    let qBufW : ℕ → List Bool → Prop := fun rawLen qbs =>
      ∃ pq : (sessPrimSpec ℓ Pt).Domain, qbs = BitCodec.encode pq ∧ rawLen = qbs.length
    (NativeS1PhaseData (n_red := n_red) (q := q) hWin A qBufW ansPredIn E EC R_fin T_ram Reach ∧
     R_fin.init.queries (fun _ => 1) (fun _ => 0) + q * R_fin.handle.queries (fun _ => 1) (fun _ => 0) +
       R_fin.finish.queries (fun _ => 1) (fun _ => 0) ≤ c_map ∧
     (∀ x, WCost (fun q' y => A q'.1 q'.2 y)
       (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
       (wireEval R_fin.init (.cons x .nil)) wExI) ∧
     (∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → Reach x (k + 1) s →
       WCost (fun q' y => A q'.1 q'.2 y)
         (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
         (wireEval R_fin.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) ∧
     (∀ x k s b, k ≤ q → Reach x k s →
       WCost (fun q' y => A q'.1 q'.2 y)
         (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
         (wireEval R_fin.finish (.cons s (.cons b .nil))) wExF)) →
    S1Coin1Goal ℓ w n_red q c_map ansSess Pt rIn ansPredIn bPrim T_ram := by
  intro hw0 f BR _ _ J_rs A EC qBufW hPack
  let e : WireIso (wireSpec J_rs) (sessPrimSpec ℓ Pt) := WireIso.ofBij BR
  obtain ⟨D, hqPrimSum, hwExI, hwExS, hwExF⟩ := hPack
  have hPA := shortAnsAt_le_sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam hw0 e bPrim
    (fun g z => by
      change bPrim ((sessCoinBaseWireBij ℓ Pt C K Dh encPt encT decT lam).toQ g z) ≤ _
      rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀) <;>
        first | contradiction | exact hbPrimCap _ |
          (rcases s with _ | _ | (_ | _ | _ | _) <;> first | contradiction | exact hbPrimCap _))
  let Q_init : CoinPhaseQSpec := ⟨R_fin.init.queries (fun _ => 1) (fun _ => 0), 512, wExI⟩
  let Q_step : CoinPhaseQSpec := ⟨R_fin.handle.queries (fun _ => 1) (fun _ => 0), 512, wExS⟩
  let Q_fin : CoinPhaseQSpec := ⟨R_fin.finish.queries (fun _ => 1) (fun _ => 0), 512, wExF⟩
  obtain ⟨hStepK, Inv0, hFuelTot, hMain⟩ := nativeRC_s1Phases_core (c_map := c_map) hPtFixed hWin hℓ hAnsSess
    hWRAM e bPrim hbPrimNE A hPA qBufW hrIn ansPredIn E EC R_fin T_ram Reach D
    Q_init.qPrim Q_step.qPrim Q_fin.qPrim le_rfl le_rfl le_rfl
    (fun {r} p tMax x => CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p tMax Q_init
      (RAMSnapshot.empty r) (BitCodec.encode x))
    (fun {_} p tMax snap gq => CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p tMax Q_step
      snap (BitCodec.encode gq))
    (fun {_} p tMax snap b => CoinPhaseQBound (sessPrimSpec ℓ Pt) w bPrim p tMax Q_fin snap [b])
    (fun _ _ x _ hPOK => by
      change PrimQWithin w bPrim 512 _ Q_init.qPrim wExI; rw [primQWithin_restrictAnsAt_iff_wCost2]
      exact ⟨wCost_ram_q_of_phaseOKG e bPrim A hPA hPOK (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl),
        wCost_ram_of_phaseOKG e bPrim A hPA hPOK (fun pq => primCallWords w bPrim pq - 512)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (fun _ _ => le_rfl) (hwExI x)⟩)
    (fun _ _ x fuel snap s gq _ hk hgq hR hPOK => by
      change PrimQWithin w bPrim 512 _ Q_step.qPrim wExS; rw [primQWithin_restrictAnsAt_iff_wCost2]
      exact ⟨wCost_ram_q_of_phaseOKG e bPrim A hPA hPOK (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl),
        wCost_ram_of_phaseOKG e bPrim A hPA hPOK (fun pq => primCallWords w bPrim pq - 512)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (fun _ _ => le_rfl) (hwExS x fuel gq s hk hgq hR)⟩)
    (fun _ _ x fuel snap s b _ hkle hR hPOK => by
      change PrimQWithin w bPrim 512 (simulateQ _ (evalRAMPhase _ _ _ _ _ (BitCodec.encode b)))
        Q_fin.qPrim wExF; rw [primQWithin_restrictAnsAt_iff_wCost2]
      exact ⟨wCost_ram_q_of_phaseOKG e bPrim A hPA hPOK (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl),
        wCost_ram_of_phaseOKG e bPrim A hPA hPOK (fun pq => primCallWords w bPrim pq - 512)
          (fun q' => primCallWords w bPrim (BR.toQ q'.1 q'.2) - 512)
          (fun _ _ => le_rfl) (hwExF x fuel s b hkle hR)⟩)
  exact ⟨T_ram.tInit, T_ram.tStep, T_ram.tFin, Q_init, Q_step, Q_fin, Inv0, le_rfl,
    fun _ _ _ => by rw [hStepK]; exact le_rfl,
    le_rfl, hFuelTot, hqPrimSum, le_rfl, le_rfl, le_rfl, hwExTot, fun x hx => by
      obtain ⟨⟨hHI, hCI, hQI⟩, hStp, hFn⟩ := hMain x hx
      exact ⟨⟨ramPhaseHaltsStepAt_mono_post_sess _ (fun _ _ h => h.2) hHI, hCI, hQI⟩, hStp, hFn⟩⟩

private theorem s1_capFit (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) :
    Fits w (64 * ℓ + 2 ^ 26) :=
  fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega)
    (lt_of_le_of_lt (hmax_spkSess_le_bankSz hWin hℓ hWRAM)
      (by unfold bankSz; exact Nat.pow_lt_pow_right (by decide) (by have := hWin.1; omega)))

omit [BitCodec Pt] in
private theorem s1_postLe_base :
    PostLe (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) := fun o h => by
  have hp : (((sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
    rw [← postC_get h]; exact postC_sessTbl_le_one ℓ Pt _ C K Dh encPt encT decT lam o
  have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) o
  omega

private theorem s1_holes_spqr
    {ι_rs : Type} {T_rs : OracleSpec ι_rs} {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)} (hWin : RAMWordWindow w)
    (A : AnsPred J_rs) (qBufW : ℕ → List Bool → Prop)
    (sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode J_rs)
    (qc_rs : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode J_rs)
    (R_rs : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Reach : rIn.denote → ℕ → R_rs.σ.denote → Prop)
    (hRedOps : RedOps (sessLiftOpPred (fun o => pureOkOpB o = true)) R_rs)
    (hSampOK : SampCodeOK (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
      w RAMMacros.none (aEnc ℓ Pt) A 35 sc)
    (hEC_HT : ∀ (P_wire : ∀ q' : (wireSpec J_rs).Domain, (wireSpec J_rs).Range q' → Prop),
      (∀ g z y, P_wire ⟨g, z⟩ y → A g z y) →
      Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.ExtOKCHaltOn P_wire (fun _ => True) w
        RAMMacros.none (aEnc ℓ Pt) A 35
        (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
        (asmExtCodeC sc qc_rs concreteCompMapCfmCode))
    (hQCCan : ∀ (P_wire : ∀ q' : (wireSpec J_rs).Domain, (wireSpec J_rs).Range q' → Prop),
      (∀ g z y, P_wire ⟨g, z⟩ y → A g z y) →
      Computational.Proofs.WordRAM.Compile.CanonQueries.QueryCodeCanonOn
        (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35 (fun _ => True) qc_rs)
    (hHolesX : ∀ x,
      let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
      let EC := asmExtCodeC sc qc_rs concreteCompMapCfmCode
      (∃ XI, CompXB A E EC R_rs.init XI ∧ XI (.cons x .nil) ≤ spkSessXI ℓ q n_red) ∧
      (∃ XS, CompXB A E EC R_rs.handle XS ∧
        ∀ fuel gq snap s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_rs.σ (fuel + 1) snap s →
          Reach x (fuel + 1) s →
          XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ≤ spkSessXS ℓ q n_red) ∧
      (∃ XF, CompXB A E EC R_rs.finish XF ∧
        ∀ fuel snap s b, fuel ≤ q →
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_rs.σ fuel snap s →
          Reach x fuel s → XF (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n_red)) :
    NativeS1HolesOK (w := w) (n_red := n_red) (q := q) A qBufW
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
      (asmExtCodeC sc qc_rs concreteCompMapCfmCode)
      R_rs Reach := fun P_wire hPA x => by
  have hw64 := hWin.1
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) sc qc_rs concreteCompMapCfmCode
  have hExp := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') he' =>
    compileExpr_sessSpqrExtCode_ok (M := RAMMacros.none) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw64 (by decide) (by have := hWin.2; omega)
      (atomicSpqrStateSplitTbl ℓ Pt w) (atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hw64)
      (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) e' he'
  obtain ⟨⟨XI, hXI, hXI_le⟩, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩⟩ := hHolesX x
  have hHT := hEC_HT P_wire hPA; have hCan := hQCCan P_wire hPA
  exact ⟨⟨XI, hXI, hXI_le,
      compileComp_sessSpqrExtCode_ok35HT P_wire hWin EC hHT hXI hRedOps.1 (queriesIn_true_s1 _),
      asmCompileComp_of_exprPE_canon E sc qc_rs (fun _ => True) hExp hSampOK hCan le_rfl hXI
        (compPE_of_compOps _ hRedOps.1) (queriesIn_true_s1 _)⟩,
    ⟨XS, hXS, hXS_le,
      compileComp_sessSpqrExtCode_ok35HT P_wire hWin EC hHT hXS hRedOps.2.1 (queriesIn_true_s1 _),
      asmCompileComp_of_exprPE_canon E sc qc_rs (fun _ => True) hExp hSampOK hCan le_rfl hXS
        (compPE_of_compOps _ hRedOps.2.1) (queriesIn_true_s1 _)⟩,
    ⟨XF, hXF, hXF_le,
      compileComp_sessSpqrExtCode_ok35HT P_wire hWin EC hHT hXF hRedOps.2.2 (queriesIn_true_s1 _),
      asmCompileComp_of_exprPE_canon E sc qc_rs (fun _ => True) hExp hSampOK hCan le_rfl hXF
        (compPE_of_compOps _ hRedOps.2.2) (queriesIn_true_s1 _)⟩⟩

private theorem s1_holes_hop2
    (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    {ι_rs : Type} {T_rs : OracleSpec ι_rs} {J_rs : Iface (atomicSig ℓ Pt) T_rs}
    [BitCodec (wireSpec J_rs).Domain] [BitCodec (Σ q', (wireSpec J_rs).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J_rs.Tag) → Option (PtEqTagWit (J_rs.dom g) (J_rs.cod g)))
    (A : AnsPred J_rs) (qBufW : ℕ → List Bool → Prop)
    (sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode J_rs)
    (qc_rs : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode J_rs)
    (R_rs : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      J_rs (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (Reach : rIn.denote → ℕ → R_rs.σ.denote → Prop)
    (hRedOps : RedOps (sessLiftOpPred (fun o => pureOkOpB o = true)) R_rs)
    (hSampOK : SampCodeOK (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
      w RAMMacros.none (aEnc ℓ Pt) A 35 sc)
    (hSampHT : ∀ (P_wire : ∀ q' : (wireSpec J_rs).Domain, (wireSpec J_rs).Range q' → Prop),
      Computational.Proofs.WordRAM.Compile.Touched.CompLoops.SampCodeOKHT
        (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) P_wire (w := w)
        (M := RAMMacros.none) (enc := aEnc ℓ Pt) (A := A) 35 sc)
    (hQCHT : ∀ (P_wire : ∀ q' : (wireSpec J_rs).Domain, (wireSpec J_rs).Range q' → Prop),
      (∀ g z y, P_wire ⟨g, z⟩ y → A g z y) →
      Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt.QueryCodeOKOnHT
        (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        P_wire w RAMMacros.none (aEnc ℓ Pt) A 35 (fun g => (ptEqTag? g).isNone = true) qc_rs)
    (hQCCan : ∀ (P_wire : ∀ q' : (wireSpec J_rs).Domain, (wireSpec J_rs).Range q' → Prop),
      (∀ g z y, P_wire ⟨g, z⟩ y → A g z y) →
      Computational.Proofs.WordRAM.Compile.CanonQueries.QueryCodeCanonOn
        (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_rs)
        P_wire (fun _ _ => True) qBufW w (aEnc ℓ Pt) A 35 (fun g => (ptEqTag? g).isNone = true) qc_rs)
    (hHolesX : ∀ x,
      let R_uq := unqueryPtEqR (J := J_rs) ptEqTag? R_rs
      let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      let EC := asmExtCodeC sc qc_rs concreteCompMapCfmCode
      (∃ XI, CompXB A E EC R_uq.init XI ∧ XI (.cons x .nil) ≤ spkSessXI ℓ q n_red) ∧
      (∃ XS, CompXB A E EC R_uq.handle XS ∧
        ∀ fuel gq snap s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_uq.σ (fuel + 1) snap s →
          Reach x (fuel + 1) s →
          XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil)) ≤ spkSessXS ℓ q n_red) ∧
      (∃ XF, CompXB A E EC R_uq.finish XF ∧
        ∀ fuel snap s b, fuel ≤ q →
          InvN w (aEnc ℓ Pt) (spkSessHB n_red) (spkSessDelta ℓ q n_red) q R_uq.σ fuel snap s →
          Reach x fuel s → XF (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n_red)) :
    NativeS1HolesOK (w := w) (n_red := n_red) (q := q) A qBufW
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (asmExtCodeC sc qc_rs concreteCompMapCfmCode)
      (unqueryPtEqR (J := J_rs) ptEqTag? R_rs) Reach := fun P_wire hPA x => by
  have hw64 := hWin.1
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  have hExpT := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') he' =>
    compileExpr_hop2ExtCode_okT hLaw hWin e' he'
  have hExp := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') he' =>
    compileExpr_hop2ExtCode_ok hLaw hw64 (by have := hWin.2; omega) e' he'
  obtain ⟨⟨XI, hXI, hXI_le⟩, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩⟩ := hHolesX x
  have hHT := hQCHT P_wire hPA; have hCan := hQCCan P_wire hPA
  exact ⟨⟨XI, hXI, hXI_le,
      asmCompileComp_of_exprPE_HT P_wire E sc qc_rs concreteCompMapCfmCode _ hExpT (hSampHT P_wire)
        hHT (concreteCompMapCfmCode_okHT P_wire le_rfl) (by decide) hXI
        (compPE_unqueryPtEqC ptEqTag? hRedOps.1) (queriesIn_unqueryPtEqC ptEqTag? R_rs.init),
      asmCompileComp_of_exprPE_canon E sc qc_rs _ hExp hSampOK hCan le_rfl hXI
        (compPE_unqueryPtEqC ptEqTag? hRedOps.1) (queriesIn_unqueryPtEqC ptEqTag? R_rs.init)⟩,
    ⟨XS, hXS, hXS_le,
      asmCompileComp_of_exprPE_HT P_wire E sc qc_rs concreteCompMapCfmCode _ hExpT (hSampHT P_wire)
        hHT (concreteCompMapCfmCode_okHT P_wire le_rfl) (by decide) hXS
        (compPE_unqueryPtEqC ptEqTag? hRedOps.2.1) (queriesIn_unqueryPtEqC ptEqTag? R_rs.handle),
      asmCompileComp_of_exprPE_canon E sc qc_rs _ hExp hSampOK hCan le_rfl hXS
        (compPE_unqueryPtEqC ptEqTag? hRedOps.2.1) (queriesIn_unqueryPtEqC ptEqTag? R_rs.handle)⟩,
    ⟨XF, hXF, hXF_le,
      asmCompileComp_of_exprPE_HT P_wire E sc qc_rs concreteCompMapCfmCode _ hExpT (hSampHT P_wire)
        hHT (concreteCompMapCfmCode_okHT P_wire le_rfl) (by decide) hXF
        (compPE_unqueryPtEqC ptEqTag? hRedOps.2.2) (queriesIn_unqueryPtEqC ptEqTag? R_rs.finish),
      asmCompileComp_of_exprPE_canon E sc qc_rs _ hExp hSampOK hCan le_rfl hXF
        (compPE_unqueryPtEqC ptEqTag? hRedOps.2.2) (queriesIn_unqueryPtEqC ptEqTag? R_rs.finish)⟩⟩

end PrivateS1Core

/-! ## §3. Four Specializations (`sessBaseTight`, `hop2PtPrf`, `sessCoinTight`, `hop2Coin`) -/

/-- **1. Tight `SessAdv1Spec` specialization (`spkLeakRed`)** at per-query `ansSess`. -/
theorem sessBaseTight_s1Phases_budget {ℓ w n_red qep q qOut c_map : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : SessBaseTightRuntimeBounds n_red q hLaw hWin R)
    (hqPrimTot : (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R).totalQueries
      (wOpSamp (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ c_map)
    (hqGameI : R.init.queries (fun _ => 1) (fun _ => 0) ≤ 4)
    (hqGameS : R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hQFin0 : (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R).finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (hqGameTot : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    {wExI wExS : ℕ}
    (hwExTot : wExI + q * wExS ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1))
    (hwExI : ∀ x, WCost
      (fun q' y => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
      (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512
        ((sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
          (extractPtPrfBaseWireBij ℓ Pt)).toQ q'.1 q'.2))
      (wireEval (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R)).init (.cons x .nil)) wExI)
    (hwExS : ∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
      WCost
        (fun q' y => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
        (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512
          ((sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
            (extractPtPrfBaseWireBij ℓ Pt)).toQ q'.1 q'.2))
        (wireEval (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
          (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) R)).handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) :
    let hw0 := pos_of_ramWordWindow hWin
    let T_ram := compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkSpkSessBaseParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red q R) R
    S1Adv1Goal ℓ w n_red q qOut c_map ansSess Pt primImpl rIn bPrim T_ram := by
  intro hw0 T_ram
  have hw64 := hWin.1; have hw192 := hWin.2
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit := s1_capFit hWin hℓ hWRAM
  let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
  let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
  let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI J f
  let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let R_base := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R
  let R_rs := reSampR f R_base
  have hSizeHB : 516 + 1024 * R.size ≤ spkSessHB n_red := by unfold spkSessHB; linarith
  have hPostLe := s1_postLe_base (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hCost20 : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t'),
      (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm))).cost ≤ 20 * cm.cost := fun cm => by
    rw [cost_reSampC]; exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos hPostLe cm)
  have hPrimEq : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t'),
      (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm))).queries (I := J_rs) wBasePrimTag (fun _ => 0) =
      (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm)).queries (I := J)
        (wOpSamp _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))) (fun _ => 0) := fun cm => by
    refine (queries_reSampC f _ (fun _ => 0) _).trans ?_; congr 1; funext g; rcases g with _ | (_ | _) <;> rfl
  have hGameEq : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t'),
      (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm))).queries (I := J_rs) wBaseGameTag (fun _ => 0) =
      cm.queries (fun _ => 1) (fun _ => 0) := fun cm => by
    refine (queries_reSampC f _ (fun _ => 0) _).trans
      ((dropSamplePtC_queries (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) _ _ _).trans ?_)
    have hwG : wBaseGameTag (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) =
        wBaseQ _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) (fun _ => 1) := by
      funext g; rcases g with _ | (_ | _) <;> rfl
    rw [hwG]; exact liftC_queries_wBaseQ_eq _ _ _ _ (fun _ => 1) cm
  refine nativeRC_sessAdv1_s1Phases_budget hPtFixed hWin hℓ hAnsSess hWRAM primImpl hrIn E R_rs T_ram
    hRun.Reach bPrim hbPrimNE hbPrimCap hwExTot
    ⟨⟨?_, sessBasePtPrf_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps, ?_, ?_, ?_, ?_,
        (hCost20 R.init).trans (by omega), (hCost20 R.handle).trans (by omega),
        (hCost20 R.finish).trans (by omega), hRun.smR, fun _ _ _ _ _ _ _ _ _ _ => trivial,
        hRun.fitsInit, hRun.fitsStep, hRun.fitsFin, hRun.reachInit, hRun.reachStep⟩,
      (Nat.add_le_add (hPrimEq R.init).le (Nat.mul_le_mul_left q (hPrimEq R.handle).le)).trans
        ((Nat.le_add_right _ _).trans hqPrimTot),
      (Nat.add_le_add (hGameEq R.init).le (Nat.mul_le_mul_left q (hGameEq R.handle).le)).trans
        ((Nat.le_add_right _ _).trans hqGameTot),
      (hGameEq R.init).le.trans hqGameI, (hGameEq R.handle).le.trans hqGameS,
      (queries_reSampC f (fun _ => 1) (fun _ => 0) R_base.finish).trans hQFin0, hwExI, hwExS⟩
  · change compileRedB 35 w E EC₀ R_base _ = _
    rw [compileRedB_reSampR f, nativeRC_reSampR_eq f E EC₀ R_base]; rfl
  · exact s1_holes_spqr (J_rs := J_rs) hWin A _ (atomicSampCodeR (I := J_rs) w hw0 rfl)
      (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) R_rs hRun.Reach
      (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps)
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact atomicSampCodeR_ok35' (I := J_rs) (qc := BR.domCodec) (ac := BR.pairCodec) A hw64 rfl)
      (fun P_wire hPA => sessBasePtPrfExtCodeCTight_extOKCHaltOn ℓ Pt hLaw hPtEq C K Dh encPt encT
        decT lam hw0 hw64 hCapFit RAMMacros.none E P_wire hPA)
      (fun P_wire _ => sessBasePtPrfQueryCodeTight_canonOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
        (Bmul := 35) hw0 hCapFit P_wire (fun _ _ => True) _
        (fun g z _ => stageQBufOKWhere_true_iff.2 (stageQBufOK_of_sessBasePtPrf hw0 hPtEq hPtLe g z)))
      (fun x => (hRun.hio x).holesX (spkSessHB n_red) (spkSessDelta ℓ q n_red))
  · dsimp only [R_rs, E, reSampR, R_base, liftSessBaseRed, liftRed]; rw [compReq_reSampC]
    exact spkSess_lay_ok_s1 (sessBasePtPrf_tight_compReq_le hw64 _) (by dsimp only [CostedReduction.size]; omega) hSizeHB
  · dsimp only [R_rs, E, reSampR, R_base, liftSessBaseRed, liftRed]; rw [compReq_reSampC]
    exact spkSess_lay_ok_s1 (sessBasePtPrf_tight_compReq_le hw64 _) (by dsimp only [CostedReduction.size]; omega) hSizeHB
  · dsimp only [R_rs, E, reSampR, R_base, liftSessBaseRed, liftRed]; rw [compReq_reSampC]
    exact spkSess_lay_ok_s1 (sessBasePtPrf_tight_compReq_le hw64 _) (by dsimp only [CostedReduction.size]; omega) hSizeHB

/-- **2. Inline-`.ptEq` `SessAdv1Spec` specialization (`hop2PrfRedK j`)** at per-query `ansSess`. -/
theorem hop2PtPrf_s1Phases_budget {ℓ w n_red qep q qOut c_map : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : Hop2BaseRuntimeBounds n_red q hLaw hPt768 hWin R)
    (hqPrimTot : (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ c_map)
    (hqGameI : R.init.queries (fun _ => 1) (fun _ => 0) ≤ 4)
    (hqGameS : R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hQFin0 : (unqueryPtEqR (J := reSampI _
      (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))) ptEqTagBase?
      (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R))).finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (hqGameTot : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    {wExI wExS : ℕ}
    (hwExTot : wExI + q * wExS ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1))
    (hwExI : ∀ x, WCost
      (fun q' y => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
      (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512
        ((sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
          (extractPtPrfBaseWireBij ℓ Pt)).toQ q'.1 q'.2))
      (wireEval (unqueryPtEqR (J := reSampI _
          (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))) ptEqTagBase?
        (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
          (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) R))).init (.cons x .nil)) wExI)
    (hwExS : ∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
      WCost
        (fun q' y => sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
        (fun q' => wtStageExtra (G := PtPrfG Pt) w bPrim 512
          ((sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin)
            (extractPtPrfBaseWireBij ℓ Pt)).toQ q'.1 q'.2))
        (wireEval (unqueryPtEqR (J := reSampI _
            (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
               (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))) ptEqTagBase?
          (reSampR (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt) w (pos_of_ramWordWindow hWin))
            (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
              (extractPtPrfBaseIface ℓ Pt) R))).handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) :
    let hw0 := pos_of_ramWordWindow hWin
    let T_ram := compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
      (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red q R) R
    S1Adv1Goal ℓ w n_red q qOut c_map ansSess Pt primImpl rIn bPrim T_ram := by
  intro hw0 T_ram
  have hw64 := hWin.1; have hw192 := hWin.2
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit := s1_capFit hWin hℓ hWRAM
  let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
  let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
  let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI J f
  let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let R_base := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R
  let R_rs := reSampR f R_base
  let R_uq := unqueryPtEqR (J := J_rs) ptEqTagBase? R_rs
  have hSizeHB : 516 + 1024 * R.size ≤ spkSessHB n_red := by unfold spkSessHB; linarith
  have hPostLe := s1_postLe_base (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
  have hCost60 : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t'),
      (unqueryPtEqC (J := J_rs) ptEqTagBase? (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm)))).cost ≤ 60 * cm.cost := fun cm => by
    let cm_rs := reSampC f (dropSamplePtC
      (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) cm))
    have h1 := (cost_unqueryPtEqC_bounds (J := J_rs) ptEqTagBase? ptEqTagBase?_qCost cm_rs).2
    have h2 : cm_rs.cost ≤ 20 * cm.cost := by
      dsimp only [cm_rs]; rw [cost_reSampC]
      exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos hPostLe cm)
    exact h1.trans (by omega)
  let wNP := wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
    (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
    (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt))
  have hPrimUqLe : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t'),
      (unqueryPtEqC (J := J_rs) ptEqTagBase? (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm)))).queries (I := J_rs) wBasePrimTag (fun _ => 0) ≤
      (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm)).queries (I := J) wNP (fun _ => 0) := fun cm => by
    let cm_rs := reSampC f (dropSamplePtC
      (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
      (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) cm))
    have hLe1 : (unqueryPtEqC (J := J_rs) ptEqTagBase? cm_rs).queries (I := J_rs) wBasePrimTag (fun _ => 0) ≤
        (unqueryPtEqC (J := J_rs) ptEqTagBase? cm_rs).queries (I := J_rs) wNP (fun _ => 0) :=
      queries_le_of_queriesIn (U := fun g : J_rs.Tag => (ptEqTagBase? g).isNone = true)
        (fun g hg => by
          rcases g with ⟨(((p | _) | o) | _) | _, _⟩ | (_ | _) <;>
            first | exact le_rfl | (cases o <;> first | exact le_rfl | exact Bool.noConfusion hg))
        _ (queriesIn_unqueryPtEqC (J := J_rs) ptEqTagBase? cm_rs)
    rw [unqueryPtEqC_queries_eq_of_zero (J := J_rs) ptEqTagBase? wNP (by
      rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;>
        first | cases hg | (cases o <;> cases hg; rfl)) cm_rs] at hLe1
    exact hLe1.trans_eq (queries_reSampC f wNP (fun _ => 0) _)
  have hGameUqEq : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ' t'),
      (unqueryPtEqC (J := J_rs) ptEqTagBase? (reSampC f (dropSamplePtC
        (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
        (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) cm)))).queries (I := J_rs) wBaseGameTag (fun _ => 0) =
      cm.queries (fun _ => 1) (fun _ => 0) := fun cm => by
    refine (unqueryPtEqC_queries_eq_of_zero (J := J_rs) ptEqTagBase? wBaseGameTag (by
      rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;>
        first | cases hg | (cases o <;> cases hg; rfl)) _).trans
      ((queries_reSampC f _ (fun _ => 0) _).trans
        ((dropSamplePtC_queries (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt)) _ _ _).trans ?_))
    have hwG : wBaseGameTag (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) =
        wBaseQ _ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
          (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) (fun _ => 1) := by
      funext g; rcases g with _ | (_ | _) <;> rfl
    rw [hwG]; exact liftC_queries_wBaseQ_eq _ _ _ _ (fun _ => 1) cm
  refine nativeRC_sessAdv1_s1Phases_budget hPtFixed hWin hℓ hAnsSess hWRAM primImpl hrIn E R_uq T_ram
    hRun.Reach bPrim hbPrimNE hbPrimCap hwExTot
    ⟨⟨compileSessBaseAdv_hop2_eq (n := n_red) (q := q) hw0 R,
        hop2PtPrf_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps, ?_,
        spkSess_lay_ok_s1 (hop2PtPrf_compReq_le hw64 R.init) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        spkSess_lay_ok_s1 (hop2PtPrf_compReq_le hw64 R.handle) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        spkSess_lay_ok_s1 (hop2PtPrf_compReq_le hw64 R.finish) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        (hCost60 R.init).trans (Nat.mul_le_mul_left 60 hcInit),
        (hCost60 R.handle).trans (Nat.mul_le_mul_left 60 hcStep),
        (hCost60 R.finish).trans (Nat.mul_le_mul_left 60 hcFin),
        hRun.smR, fun _ _ _ _ _ _ _ _ _ _ => trivial,
        hRun.fitsInit, hRun.fitsStep, hRun.fitsFin, hRun.reachInit, hRun.reachStep⟩,
      (Nat.add_le_add (hPrimUqLe R.init) (Nat.mul_le_mul_left q (hPrimUqLe R.handle))).trans
        ((Nat.le_add_right _ _).trans hqPrimTot),
      (Nat.add_le_add (hGameUqEq R.init).le (Nat.mul_le_mul_left q (hGameUqEq R.handle).le)).trans
        ((Nat.le_add_right _ _).trans hqGameTot),
      (hGameUqEq R.init).le.trans hqGameI, (hGameUqEq R.handle).le.trans hqGameS, hQFin0, hwExI, hwExS⟩
  exact s1_holes_hop2 (J_rs := J_rs) hLaw hWin ptEqTagBase? A _ (atomicSampCodeR (I := J_rs) w hw0 rfl)
    (reSampQC f (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) R_rs hRun.Reach
    (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps)
    (by rw [← sEnc_eq_aEnc ℓ Pt]; exact atomicSampCodeR_ok35' (I := J_rs) (qc := BR.domCodec) (ac := BR.pairCodec) A hw64 rfl)
    (fun P_wire => sessAtomicSampCodeR_ok35HT (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) hw64 RAMMacros.none P_wire A rfl)
    (fun P_wire hPA g _ => (Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Base.sessBasePtPrfQueryCodeTight_okOnHT
      ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam hw0 hCapFit RAMMacros.none P_wire hPA) g trivial)
    (fun P_wire _ g _ => (sessBasePtPrfQueryCodeTight_canonOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
      (Bmul := 35) hw0 hCapFit P_wire (fun _ _ => True) _
      (fun g' z _ => stageQBufOKWhere_true_iff.2 (stageQBufOK_of_sessBasePtPrf hw0 hPtEq hPtLe g' z))) g trivial)
    (fun x => (hRun.hio x).holesX (spkSessHB n_red) (spkSessDelta ℓ q n_red))

/-- **3. Tight `SessCoin1Spec` specialization (`epoch0Red`, `uniformStartRed`)** at per-query `ansSess`. -/
theorem sessCoinTight_s1Phases_budget {ℓ w n_red qep q c_map : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : SessCoinTightRuntimeBounds n_red q hLaw hWin R)
    (hAnsPred : ∀ x fuel gq s, fuel < q → (BitCodec.encode gq).length ≤ n_red →
      hRun.Reach x (fuel + 1) s → ValFitsW w (aEnc ℓ Pt) R.σ s →
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      ∀ v ∈ gsupp (reSampI _ f) (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))),
      ansPredIn gq ((e2eSessionCodec ℓ Pt).rdec gq v.1))
    (hqPrimTot : (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).totalQueries
      (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ c_map)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    {wExI wExS wExF : ℕ}
    (hwExTot : wExI + q * wExS + wExF ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1))
    (hwExI : ∀ x, WCost
      (fun q' y => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
      (fun q' => primCallWords w bPrim
        ((sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w
          (pos_of_ramWordWindow hWin)).toQ q'.1 q'.2) - 512)
      (wireEval (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
          (pos_of_ramWordWindow hWin))
        (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).init (.cons x .nil)) wExI)
    (hwExS : ∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
      WCost
        (fun q' y => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
        (fun q' => primCallWords w bPrim
          ((sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin)).toQ q'.1 q'.2) - 512)
        (wireEval (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin))
          (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS)
    (hwExF : ∀ x k s b, k ≤ q → hRun.Reach x k s →
      WCost
        (fun q' y => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
        (fun q' => primCallWords w bPrim
          ((sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin)).toQ q'.1 q'.2) - 512)
        (wireEval (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin))
          (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).finish
          (.cons s (.cons b .nil))) wExF) :
    let hw0 := pos_of_ramWordWindow hWin
    let T_ram := compileSessCoinBase w
      (mkSpkSessCoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red q R) R
    S1Coin1Goal ℓ w n_red q c_map ansSess Pt rIn ansPredIn bPrim T_ram := by
  intro hw0 T_ram
  have hw64 := hWin.1; have hw192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit := s1_capFit hWin hℓ hWRAM
  let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
  let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI J f
  let A : AnsPred J_rs := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let R_base := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let R_rs := reSampR f R_base
  have hSizeHB : 516 + 1024 * R.size ≤ spkSessHB n_red := by unfold spkSessHB; linarith
  have hPostLe := postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam
  have hCost20 : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) Γ' t'),
      (reSampC f (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm))).cost ≤ 20 * cm.cost := fun cm => by
    rw [cost_reSampC]; exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos hPostLe cm)
  have hPrimEq : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) Γ' t'),
      (reSampC f (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm))).queries (fun _ => 1) (fun _ => 0) =
      (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)).queries (I := J)
        (wOpSamp (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)) (fun _ => 0) := fun cm => by
    refine (queries_reSampC f _ (fun _ => 0) _).trans ?_
    congr 1; funext g; rcases g with _ | (_ | g₀) <;> first | rfl | contradiction
  refine nativeRC_sessCoin1_s1Phases_budget hPtFixed hWin hℓ hAnsSess hWRAM hrIn ansPredIn E R_rs T_ram
    hRun.Reach bPrim hbPrimNE hbPrimCap hwExTot
    ⟨⟨?_, sessCoinBase_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps, ?_, ?_, ?_, ?_,
        (hCost20 R.init).trans (by omega), (hCost20 R.handle).trans (by omega),
        (hCost20 R.finish).trans (by omega), hRun.smR, hAnsPred,
        hRun.fitsInit, hRun.fitsStep, hRun.fitsFin, hRun.reachInit, hRun.reachStep⟩,
      (Nat.add_le_add (Nat.add_le_add (hPrimEq R.init).le (Nat.mul_le_mul_left q (hPrimEq R.handle).le))
        (hPrimEq R.finish).le).trans hqPrimTot, hwExI, hwExS, hwExF⟩
  · change compileRedB 35 w E EC₀ R_base _ = _
    rw [compileRedB_reSampR f, nativeRC_reSampR_eq f E EC₀ R_base]; rfl
  · exact s1_holes_spqr (J_rs := J_rs) hWin A _ (atomicSampCodeR (I := J_rs) w hw0 rfl)
      (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) R_rs hRun.Reach
      (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps)
      (by rw [← sEnc_eq_aEnc ℓ Pt]; exact atomicSampCodeR_ok35' (I := J_rs) (qc := BR.domCodec) (ac := BR.pairCodec) A hw64 rfl)
      (fun P_wire hPA => sessCoinBaseExtCodeCTight_extOKCHaltOn ℓ Pt hLaw hPtEq C K Dh encPt encT
        decT lam hw0 hw64 hCapFit RAMMacros.none E P_wire hPA)
      (fun P_wire _ => sessCoinBaseQueryCodeTight_canonOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
        (Bmul := 35) hw0 hCapFit P_wire (fun _ _ => True) _
        (fun g z _ => coinQBufOK_of_sessCoinBase hw0 g z))
      (fun x => (hRun.hio x).holesX (spkSessHB n_red) (spkSessDelta ℓ q n_red))
  · dsimp only [R_rs, E, reSampR, R_base, liftSessCoinBaseRed, liftRed]; rw [compReq_reSampC]
    exact spkSess_lay_ok_s1 (sessCoinBase_tight_compReq_le hw64 _) (by dsimp only [CostedReduction.size]; omega) hSizeHB
  · dsimp only [R_rs, E, reSampR, R_base, liftSessCoinBaseRed, liftRed]; rw [compReq_reSampC]
    exact spkSess_lay_ok_s1 (sessCoinBase_tight_compReq_le hw64 _) (by dsimp only [CostedReduction.size]; omega) hSizeHB
  · dsimp only [R_rs, E, reSampR, R_base, liftSessCoinBaseRed, liftRed]; rw [compReq_reSampC]
    exact spkSess_lay_ok_s1 (sessCoinBase_tight_compReq_le hw64 _) (by dsimp only [CostedReduction.size]; omega) hSizeHB

/-- **4. Inline-`.ptEq` `SessCoin1Spec` specialization (`hop2PrgRedK j`)** at per-query `ansSess`. -/
theorem hop2Coin_s1Phases_budget {ℓ w n_red qep q c_map : ℕ}
    {ansSess : (SessG ℓ).Domain → ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hAnsSess : ∀ gq, sessGameAnsBudget ℓ qep gq ≤ ansSess gq)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (hrIn : SpkFlatInputTy2048 ℓ w n_red Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : Hop2CoinRuntimeBounds n_red q hLaw hPt768 hWin R)
    (hqPrimTot : (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ c_map)
    (hQFin0 : (unqueryPtEqR (J := reSampI _
      (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)))
      ptEqTagCoin?
      (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
        (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).finish.queries
      (fun _ => 1) (fun _ => 0) = 0)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (hbPrimNE : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrimCap : ∀ pq, bPrim pq ≤ spkOpCapTight ℓ pq.1)
    {wExI wExS : ℕ}
    (hwExTot : wExI + q * wExS ≤ 64 * c_map + 4 * (q + 1) * (n_red + 1))
    (hwExI : ∀ x, WCost
      (fun q' y => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
      (fun q' => primCallWords w bPrim
        ((sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w
          (pos_of_ramWordWindow hWin)).toQ q'.1 q'.2) - 512)
      (wireEval (unqueryPtEqR (J := reSampI _
          (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)))
        ptEqTagCoin?
        (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
          (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).init (.cons x .nil)) wExI)
    (hwExS : ∀ x k gq s, k < q → (BitCodec.encode gq).length ≤ n_red → hRun.Reach x (k + 1) s →
      WCost
        (fun q' y => sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam q'.1 q'.2 y)
        (fun q' => primCallWords w bPrim
          ((sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w
            (pos_of_ramWordWindow hWin)).toQ q'.1 q'.2) - 512)
        (wireEval (unqueryPtEqR (J := reSampI _
            (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)))
          ptEqTagCoin?
          (reSampR (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin))
            (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))) wExS) :
    let hw0 := pos_of_ramWordWindow hWin
    let T_ram := compileSessCoinBase w
      (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n_red q R) R
    S1Coin1Goal ℓ w n_red q c_map ansSess Pt rIn (fun _ _ => True) bPrim T_ram := by
  intro hw0 T_ram
  have hw64 := hWin.1; have hw192 := hWin.2
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit := s1_capFit hWin hℓ hWRAM
  let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
  let _ := BR.domCodec; let _ := BR.pairCodec
  let J_rs := reSampI J f
  let A : AnsPred J_rs := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let R_base := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let R_rs := reSampR f R_base
  let R_uq := unqueryPtEqR (J := J_rs) ptEqTagCoin? R_rs
  have hSizeHB : 516 + 1024 * R.size ≤ spkSessHB n_red := by unfold spkSessHB; linarith
  have hPostLe := postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam
  have hCost60 : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) Γ' t'),
      (unqueryPtEqC (J := J_rs) ptEqTagCoin? (reSampC f (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)))).cost ≤ 60 * cm.cost := fun cm => by
    let cm_rs := reSampC f (dropSamplePtC
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm))
    have h1 := (cost_unqueryPtEqC_bounds (J := J_rs) ptEqTagCoin? ptEqTagCoin?_qCost cm_rs).2
    have h2 : cm_rs.cost ≤ 20 * cm.cost := by
      dsimp only [cm_rs]; rw [cost_reSampC]
      exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos hPostLe cm)
    exact h1.trans (by omega)
  let wNP := wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)
  have hPrimUqLe : ∀ {Γ' t'} (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) Γ' t'),
      (unqueryPtEqC (J := J_rs) ptEqTagCoin? (reSampC f (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)))).queries (fun _ => 1) (fun _ => 0) ≤
      (dropSamplePtC
        (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
        (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)).queries (I := J) wNP (fun _ => 0) := fun cm => by
    let cm_rs := reSampC f (dropSamplePtC
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm))
    have hLe1 : (unqueryPtEqC (J := J_rs) ptEqTagCoin? cm_rs).queries (fun _ => 1) (fun _ => 0) ≤
        (unqueryPtEqC (J := J_rs) ptEqTagCoin? cm_rs).queries (I := J_rs) wNP (fun _ => 0) :=
      queries_le_of_queriesIn (U := fun g : J_rs.Tag => (ptEqTagCoin? g).isNone = true)
        (fun g hg => by
          rcases g with ⟨(((p | _) | o) | _) | _, _⟩ | (_ | g₀) <;>
            first | exact le_rfl | contradiction | (cases o <;> first | exact le_rfl | exact Bool.noConfusion hg))
        _ (queriesIn_unqueryPtEqC (J := J_rs) ptEqTagCoin? cm_rs)
    rw [unqueryPtEqC_queries_eq_of_zero (J := J_rs) ptEqTagCoin? wNP (by
      rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;>
        first | cases hg | (cases o <;> cases hg; rfl)) cm_rs] at hLe1
    exact hLe1.trans_eq (queries_reSampC f wNP (fun _ => 0) _)
  refine nativeRC_sessCoin1_s1Phases_budget hPtFixed hWin hℓ hAnsSess hWRAM hrIn (fun _ _ => True) E R_uq T_ram
    hRun.Reach bPrim hbPrimNE hbPrimCap (wExF := 0) (by omega)
    ⟨⟨compileSessCoinBase_hop2_eq (n := n_red) (q := q) hw0 R,
        hop2Coin_tight_redGenOK1 hLaw hPtEq hw64 hw192 hCapFit R hOps, ?_,
        spkSess_lay_ok_s1 (hop2Coin_compReq_le hw64 R.init) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        spkSess_lay_ok_s1 (hop2Coin_compReq_le hw64 R.handle) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        spkSess_lay_ok_s1 (hop2Coin_compReq_le hw64 R.finish) (by dsimp only [CostedReduction.size]; omega) hSizeHB,
        (hCost60 R.init).trans (Nat.mul_le_mul_left 60 hcInit),
        (hCost60 R.handle).trans (Nat.mul_le_mul_left 60 hcStep),
        (hCost60 R.finish).trans (Nat.mul_le_mul_left 60 hcFin),
        hRun.smR, fun _ _ _ _ _ _ _ _ _ _ => trivial,
        hRun.fitsInit, hRun.fitsStep, hRun.fitsFin, hRun.reachInit, hRun.reachStep⟩,
      by rw [hQFin0, Nat.add_zero]
         exact (Nat.add_le_add (hPrimUqLe R.init) (Nat.mul_le_mul_left q (hPrimUqLe R.handle))).trans
           ((Nat.le_add_right _ _).trans hqPrimTot),
      hwExI, hwExS, fun _ _ s b _ _ => wCost_zero_of_queries_zero R_uq.finish hQFin0 (.cons s (.cons b .nil)) _⟩
  exact s1_holes_hop2 (J_rs := J_rs) hLaw hWin ptEqTagCoin? A _ (atomicSampCodeR (I := J_rs) w hw0 rfl)
    (reSampQC f (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)) R_rs hRun.Reach
    (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps)
    (by rw [← sEnc_eq_aEnc ℓ Pt]; exact atomicSampCodeR_ok35' (I := J_rs) (qc := BR.domCodec) (ac := BR.pairCodec) A hw64 rfl)
    (fun P_wire => sessAtomicSampCodeR_ok35HT (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (hw0 := hw0) hw64 RAMMacros.none P_wire A rfl)
    (fun P_wire hPA g _ => (Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1Base.sessCoinBaseQueryCodeTight_okOnHT
      ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam hw0 hCapFit RAMMacros.none P_wire hPA) g trivial)
    (fun P_wire _ g _ => (sessCoinBaseQueryCodeTight_canonOn ℓ Pt hLaw hPtEq C K Dh encPt encT decT lam
      (Bmul := 35) hw0 hCapFit P_wire (fun _ _ => True) _
      (fun g' z _ => coinQBufOK_of_sessCoinBase hw0 g' z)) g trivial)
    (fun x => (hRun.hio x).holesX (spkSessHB n_red) (spkSessDelta ℓ q n_red))

end PhaseReducers

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS1
