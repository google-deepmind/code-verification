/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec and sess* budgets appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore  -- proof-setup: allow-public-import DynOuterDFTightExtra appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynChallSimDF, dynBCka, dynBPrng, dynBCkaU, and dynBPrngU appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynBFs and dynBFsU appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynHop2CoinParamsTight, and dynHop2PtPrfParamsTight appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat and fsCapNat appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fig8SmDFWireBij, ckaWireBij, fsaeadHeaderWireBij, and prngWireBij appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFAnsCap and fsAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import dfChalAnsA_opCap, ckaChalAnsA_opCap, ckaPrngAnsCap, fsChalAnsA_opCap, prngChalAnsA_opCap, and sessOpAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap  -- proof-setup: allow-public-import sessAllPrimCap appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgeBucketPRNGDefs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperPRNG
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedStage34
import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessionSlices
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
import Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles
import Computational.Proofs.WordRAM.Session.OuterDFDynNoChalLoops
import Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SpkExtCode

/-!
# Unified `#53–#59` Outer-`DeliverForge` `SessAdv1Spec` Closers (`BankedSessionSpecsS4DF2`)

**Not trusted.** Proves `BankedSessionSpecs.SessAdv1Spec` for all seven dynamic `DeliverForge`
reductions (`#53` `challSimDF`, `#54` `B_cka`, `#55` `B_prng`, `#56` `B_fs`, `#57` `B_cka_u`,
`#58` `B_prng_u`, `#59` `B_fs_u`) of `dynSessionRAMRedsTight` via one polymorphic
`compileDynOuterDFRed_sessAdv1Spec_core` assembler.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM (admissibleLastLeakGuesses challSimDF'PaperProg
  challSimDF'PaperProg_totalQueries)
open CryptoGames.SM.Construction (healEpoch implECDFShiftedPaper_hooksCKAShiftedC_queries
  implECDFShiftedPaper_hooksPRNGC_queries initCKAShiftedEStateC initFSMultiDFBucketPaperEStateC
  initPRNGEStateC_queries lookupMultiDFBucketFC redCKAAuthDFPaperBucketProg_totalQueries
  redCKAAuthDFPaperProg redCKAAuthDFPaperProg_totalQueries redCKAAuthDFShiftedDir2PaperProg
  redCKAAuthDFShiftedPaperGenProg redCKAAuthDFShiftedPaperProg redFSAuthDFPaperMultiBucketModeProg
  redFSAuthDFPaperMultiBucketModeProgGen redFSAuthDFPaperMultiProg
  redFSAuthDFPaperMultiProg_totalQueries_eq redPRNGAuthDFPaperBucketSplitProg
  redPRNGAuthDFPaperBucketSplitProgGen_totalQueries redPRNGAuthDFPaperProg
  redPRNGAuthDFPaperProg_totalQueries redPRNGAuthDFShiftedDir2PaperProg
  redPRNGAuthDFShiftedPaperGenProg redPRNGAuthDFShiftedPaperProg rootFSMultiDFBucketPaperC)
open CryptoVerification.E2E (Bytes idsOf ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw
  v1SessionRedsHaltedRaw_eq v1SessionRedsPaper)
open CryptoVerification.E2E.Abstract (ckaAnsBudget prngAnsBudget)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG PtPrfG SessPrimArgs advWire fsQ gameOf
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMMacros RAMPhaseCanonQueriesWhere
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum
  restrictAnsAt stepFuel)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig Ty atomicFig8Ops atomicSig
  ckaTargetIface extractPtPrfBaseIface fig8SmCodecDF fig8SmIfaceDF fsaeadHeaderIface
  prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DF2

open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedDir2PaperMultiProg redFSAuthDFShiftedPaperMultiGenProg
  redFSAuthDFShiftedPaperMultiGenProg_totalQueries_eq redFSAuthDFShiftedPaperMultiProg)
open Computational.Proofs.ReductionDsl.MacroLift (dummyRed_totalQueries guardRed)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compilePureAuxRed
  compilePureAuxRed_totalQueries_le)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaDFToFig8Adapters ckaPureAuxBundle
  ckaSampMacro compileCkaDFAtomic compileFsDFAtomic compilePrngDFAtomic compileSmDFAtomic
  fsPureAuxBundle fsSampMacro prngPureAuxBundle prngSampMacro smDFPureAuxBundle smDFSampMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiDFAtomic
  fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface initRouterStExpr routerQueryMacro
  substQueryRed_totalQueries_le)
open Computational.Proofs.SessionCostedFig8.DFProgBoundsPaper (challSimDF'PaperAtomicProg
  redCKAAuthDFCasePaperAtomicProg redPRNGAuthDFCasePaperAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsDFShallowProg
  dummyFsStage2AtomicProg dummyPrngDFShallowProg dummyPrngStage2AtomicProg
  redCKAAuthDFPaperBucketAtomicProg redPRNGAuthDFPaperBucketHybridAtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed
  coinBranchRed_totalQueries_le redFSAuthDFCasePaperMultiAtomicProg
  redFSAuthDFPaperMultiAtomicProg redFSAuthDFPaperMultiBucketAtomicProg
  redFSAuthDFShiftedDir2PaperMultiAtomicProg redFSAuthDFShiftedPaperMultiAtomicProg)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampDFRed
  clampSessionCostedReductionFamily clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (comp_queries_zero_scale
  ramPhaseHaltsStepAt_mono_post)
open Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 (redLoopQueriesIn_isNonChalTag)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (isNonChalTag)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (AllGameQueriesWhere SessAdv1Spec
  sessAdv1Spec_hQOutSem_of_qGame_le sessFig8DFAnsCap sessFig8DFAnsCap_pos sessFig8DFQPred
  sessFsAnsCap sessFsAnsCap_pos sessFsQPred sessPhaseTimeK sessPhaseTimeStd sessQueryMaxCka
  sessQueryMaxF8 sessQueryMaxFs sessQueryMaxPrng)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore (DynOuterDFTightExtra
  clamped_fs_hQOutSem compileDynOuterDFRedAtXS compileDynOuterDFRedAtXS_progs_fuels
  dynFig8SingleRed_re_totalCost_le dynOuterDF_cka_phases_closed dynOuterDF_df_phases_closed_at_xS
  dynOuterDF_fs_phases_closed dynOuterDF_prng_phases_closed elimDynRed_re_totalCost_le
  outerDFXSTight outerDFXSTight_le_outerDFXS outerDF_tight_time_sum_le_sessPhaseTimeK_700
  outerDF_time_sum_le_sessPhaseTimeStd outerDF_wPrimExtra_sum_le
  phaseQueries_of_total_le_two_add_two_mul reSamp_liftFig8_phase_queries_wGame sessChalQDomWhere
  sessFig8DFQPred_to_outerDFQinOf stageQBufOKWhere_of_sessChalQDomWhere
  transport_transducer_phases unclamped_prng_hQOutSem wFig8Game wFig8Prim)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (challSimDF_hxDI_outerDFXI challSimDF_pkg
  outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynInTy pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynBCka dynBCkaU dynBPrng dynBPrngU
  dynChallSimDF dynFig8SingleRed redOps_dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt dynBFsExt_inst dynBFsU
  dynBFsUExt dynBFsUExt_inst redOps_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterDFRed
  dynChallSimDF_gen_session dynFig8SmDFCodecCode dynFig8XS)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (dynSinglePair_challSimDF)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed
  liftSessBaseRed_totalQueries reSampEC sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops (RedLoopQueriesIn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8UnliftedOpB sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (ratchetCostBudget_eq_native)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8_hQMaxFit)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmDFWireBij
  fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap fsAnsCap)
open Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps (DFBankIdx
  OuterDFTransducerCodeCaps dynBCkaU_codeCaps dynBCka_codeCaps dynBFsU_codeCaps dynBFs_codeCaps
  dynBPrngU_codeCaps dynBPrng_codeCaps dynChallSimDF_codeCaps)
open Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles (dynBFs2_eval_isQueryBoundP_fsQ
  dynBFs2_natCodecHolesRB dynBFs2_totalQueries_le dynBFs2_wOpSamp_le
  dynBFs3_eval_isQueryBoundP_fsQ dynBFs3_natCodecHolesRB dynBFs3_totalQueries_le
  dynBFs3_wOpSamp_le dynBFsU_eval_isQueryBoundP_fsQ dynBFsU_natCodecHolesRB
  dynBFsU_totalQueries_eq dynBFsU_totalQueries_le dynBFsU_wOpSamp_le dynBFs_totalQueries_eq)
open Computational.Proofs.WordRAM.Session.OuterDFDynNoChalLoops (dynBFsU_re_loopQueriesIn
  dynBFs_re_loopQueriesIn dynChallSimDF_re_loopQueriesIn)
open Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles (dynBCka2_natCodecHolesRB
  dynBCka2_totalQueries_game_le dynBCka2_wOpSamp_le dynBCka3_natCodecHolesRB
  dynBCka3_totalQueries_game_le dynBCka3_wOpSamp_le dynBCkaU_natCodecHolesRB
  dynBCkaU_totalQueries_game_le dynBCkaU_wOpSamp_le dynBPrng2_eval_qOut dynBPrng2_natCodecHolesRB
  dynBPrng2_wOpSamp_le dynBPrng3_eval_qOut dynBPrng3_natCodecHolesRB dynBPrng3_wOpSamp_le
  dynBPrngU_eval_qOut dynBPrngU_natCodecHolesRB dynBPrngU_wOpSamp_le dynChallSimDF_hDelta
  dynChallSimDF_hLay dynChallSimDF_totalQueries_game_le dynChallSimDF_wOpSamp_le
  dynDFSimPkg_to_natCodecHolesRB_with_outMatch dynFig8SingleRed_totalQueries_eq)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (v1SessionRedsHaltedClamped_B_cka_redOps
  v1SessionRedsHaltedClamped_B_cka_u_redOps v1SessionRedsHaltedClamped_B_fs_redOps
  v1SessionRedsHaltedClamped_B_fs_u_redOps v1SessionRedsHaltedClamped_B_prng_redOps
  v1SessionRedsHaltedClamped_B_prng_u_redOps v1SessionRedsHaltedClamped_challSimDF_redOps)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (outerDFQinOf outerDFQinOf_hQin)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFDelta outerDFTD outerDFTS
  outerDFXF outerDFXI outerDFXS outerDst outerFB outerHB)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap dfChalAnsA_opCap dfSessQueryCode_opCap fsChalAnsA_opCap
  fsSessQueryCode_opCap prngChalAnsA_opCap prngSessQueryCode_opCap sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessionAllPrimCap (sessAllPrimCap
  sessAllPrimCap_le_opCap shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB)

/-! ## §1. Syntactic Per-Phase `qGame` & Clamped Total-Cost Helpers (`#53–#59`) -/

private theorem guardRed_totalQueries_le_of_pos {P : Prop} [Decidable P]
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (realR : CostedReduction O I G Cd rIn aIn aOut out)
    (dfltAIn : Expr O [] aIn) (dfltR : Expr O [] Cd.R) (dfltOut : Expr O [] out)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (qRun qOut : ℕ)
    (hPos : P → realR.totalQueries wTag wSamp qRun ≤ qOut) :
    (guardRed P realR dfltAIn dfltR dfltOut).totalQueries wTag wSamp qRun ≤ qOut := by
  unfold guardRed; split_ifs with hP
  · exact hPos hP
  · rw [dummyRed_totalQueries]; exact Nat.zero_le qOut

private theorem dummyFig8SmDFRed_totalQueries_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) {ιT : Type} {T : OracleSpec ιT} (I : Iface (atomicSig ℓ Pt) T)
    (wTag : I.Tag → ℕ) (wSamp : I.smp.Samp → ℕ) (qRun : ℕ) :
    (dummyFig8SmDFRed ℓ C Dh encPt encT lam I).totalQueries wTag wSamp qRun = 0 := by
  simp [dummyFig8SmDFRed, CostedReduction.totalQueries, Comp.queries]

private theorem dfBankIdx_of_lt {qep : ℕ} {tL : Option ℕ} {t : ℕ}
    (ht : t < qep + 3) (hshift : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) :
    DFBankIdx qep tL t := by
  unfold DFBankIdx
  rcases hshift with ⟨h2, hEq⟩ | ⟨h3, hEq⟩
  · exact Or.inl ⟨Finset.mem_Ico.2 ⟨h2, by omega⟩, hEq⟩
  · exact Or.inr ⟨Finset.mem_Ico.2 ⟨h3, by omega⟩, hEq⟩

private theorem dynChallSimDF_phase_qGame_zero_one {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let R_dyn := dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 1 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) = 0 := by
  intro R_dyn
  have hPaper : ∀ (qep0 qRun : ℕ),
      (challSimDF'PaperAtomicProg Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam
        qep0 q).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ qRun := by
    intro qep0 qRun
    dsimp only [challSimDF'PaperAtomicProg, compileSmDFAtomic]
    refine guardRed_totalQueries_le_of_pos _ _ _ _ _ _ qRun qRun fun _ =>
      (compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        (fun s => by cases s <;> simp [smDFPureAuxBundle, smDFSampMacro, Comp.queries])
        (fun g => by cases g <;> simp [Comp.queries]) qRun).trans
        (challSimDF'PaperProg_totalQueries q (2 + 1) qep0 qRun).le
  have hAll : ∀ qRun : ℕ, R_dyn.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ qRun := by
    intro qRun; dsimp only [R_dyn, dynChallSimDF]
    rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
    dsimp only [clampSessionCostedReductionFamily]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (qep + 1) qRun
    · dsimp only [clampSessionCostedReductions]; rw [v1SessionRedsHaltedRaw_eq]
      exact hPaper (q + 4 + 1) qRun
  have h0 := hAll 0; have h1 := hAll 1
  dsimp only [R_dyn, CostedReduction.totalQueries] at h0 h1 ⊢
  exact ⟨by omega, by omega, by omega⟩

private theorem dynBCka_phase_qGame_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (t : ℕ) :
    let R_dyn := dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  intro R_dyn
  have hPaper : ∀ (qep0 qRun : ℕ),
      (redCKAAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam
        qep0 q tL t).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun := by
    intro qep0 qRun; dsimp only [redCKAAuthDFCasePaperAtomicProg, compileCkaDFAtomic]
    refine guardRed_totalQueries_le_of_pos _ _ _ _ _ _ qRun (2 + 2 * qRun) fun _ =>
      (compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        (fun s => by cases s <;> simp [ckaPureAuxBundle, ckaSampMacro, Comp.queries])
        (fun g => by cases g <;> simp [Comp.queries]) qRun).trans ?_
    split_ifs
    · dsimp only [CostedReduction.totalQueries, redCKAAuthDFShiftedDir2PaperProg,
        redCKAAuthDFShiftedPaperGenProg, Comp.queries]
      rw [implECDFShiftedPaper_hooksCKAShiftedC_queries]
      simp only [initCKAShiftedEStateC, Comp.queries]; omega
    · dsimp only [CostedReduction.totalQueries, redCKAAuthDFShiftedPaperProg,
        redCKAAuthDFShiftedPaperGenProg, Comp.queries]
      rw [implECDFShiftedPaper_hooksCKAShiftedC_queries]
      simp only [initCKAShiftedEStateC, Comp.queries]; omega
    · rw [redCKAAuthDFPaperProg_totalQueries]; omega
  refine phaseQueries_of_total_le_two_add_two_mul fun qRun => ?_
  change R_dyn.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun
  dsimp only [R_dyn, dynBCka]
  rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]; split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (qep + 1) qRun
  · dsimp only [clampSessionCostedReductions, clampDFRed]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4 + 1) qRun
    · rw [dummyFig8SmDFRed_totalQueries_zero]; omega

private theorem dynBPrng_phase_qGame_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (t : ℕ) :
    let R_dyn := dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  intro R_dyn
  have hPaper : ∀ (qep0 qRun : ℕ),
      (redPRNGAuthDFCasePaperAtomicProg Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam
        qep0 q tL t).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun := by
    intro qep0 qRun; dsimp only [redPRNGAuthDFCasePaperAtomicProg, compilePrngDFAtomic]
    refine guardRed_totalQueries_le_of_pos _ _ _ _ _ _ qRun (2 + 2 * qRun) fun _ =>
      (compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        (fun s => by cases s <;> simp [prngPureAuxBundle, prngSampMacro, Comp.queries])
        (fun g => by cases g <;> simp [Comp.queries]) qRun).trans ?_
    split_ifs
    · dsimp only [CostedReduction.totalQueries, redPRNGAuthDFShiftedDir2PaperProg,
        redPRNGAuthDFShiftedPaperGenProg, Comp.queries]
      rw [initPRNGEStateC_queries, implECDFShiftedPaper_hooksPRNGC_queries]; omega
    · dsimp only [CostedReduction.totalQueries, redPRNGAuthDFShiftedPaperProg,
        redPRNGAuthDFShiftedPaperGenProg, Comp.queries]
      rw [initPRNGEStateC_queries, implECDFShiftedPaper_hooksPRNGC_queries]; omega
    · rw [redPRNGAuthDFPaperProg_totalQueries]; omega
  refine phaseQueries_of_total_le_two_add_two_mul fun qRun => ?_
  change R_dyn.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun
  dsimp only [R_dyn, dynBPrng]
  rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]; split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (qep + 1) qRun
  · dsimp only [clampSessionCostedReductions, clampDFRed]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4 + 1) qRun
    · rw [dummyFig8SmDFRed_totalQueries_zero]; omega

private theorem dynBCkaU_phase_qGame_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (par : Bool) :
    let R_dyn := dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  intro R_dyn
  have hPaper : ∀ (qep0 qRun : ℕ),
      (redCKAAuthDFPaperBucketAtomicProg Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey) lam
        qep0 q tL par).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun := by
    intro qep0 qRun; dsimp only [redCKAAuthDFPaperBucketAtomicProg, compileCkaDFAtomic]
    refine guardRed_totalQueries_le_of_pos _ _ _ _ _ _ qRun (2 + 2 * qRun) fun _ =>
      (compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        (fun s => by cases s <;> simp [ckaPureAuxBundle, ckaSampMacro, Comp.queries])
        (fun g => by cases g <;> simp [Comp.queries]) qRun).trans
        (by rw [redCKAAuthDFPaperBucketProg_totalQueries]; omega)
  refine phaseQueries_of_total_le_two_add_two_mul fun qRun => ?_
  change R_dyn.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun
  dsimp only [R_dyn, dynBCkaU]
  rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]; split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (qep + 1) qRun
  · dsimp only [clampSessionCostedReductions]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hPaper (q + 4 + 1) qRun
    · rw [dummyFig8SmDFRed_totalQueries_zero]; omega

private theorem dynBPrngU_phase_qGame_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (par : Bool) (t : ℕ) :
    let R_dyn := dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  intro R_dyn
  have hSplit : ∀ (qep0 : ℕ) (gMain : Bool) (t0 qRun : ℕ),
      (compilePrngDFAtomic ℓ Pt C Dh encPt encT (idsOf defaultIdKey defaultIdKey) lam
        ((q + 1) * (maxForwardJumps + 1))
        (redPRNGAuthDFPaperBucketSplitProg (q + 1) ((q + 1) * (maxForwardJumps + 1)) 1 qep0
          maxForwardJumps tL par gMain t0)).totalQueries
        (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun := by
    intro qep0 gMain t0 qRun; dsimp only [compilePrngDFAtomic]
    refine guardRed_totalQueries_le_of_pos _ _ _ _ _ _ qRun (2 + 2 * qRun) fun _ =>
      (compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        (fun s => by cases s <;> simp [prngPureAuxBundle, prngSampMacro, Comp.queries])
        (fun g => by cases g <;> simp [Comp.queries]) qRun).trans
        (by dsimp only [redPRNGAuthDFPaperBucketSplitProg]
            rw [redPRNGAuthDFPaperBucketSplitProgGen_totalQueries]; omega)
  have hDummy : ∀ (qRun : ℕ),
      (dummyPrngStage2AtomicProg Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey)
        lam).totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun := by
    intro qRun; dsimp only [dummyPrngStage2AtomicProg, compilePrngDFAtomic]
    refine guardRed_totalQueries_le_of_pos _ _ _ _ _ _ qRun (2 + 2 * qRun) fun _ =>
      (compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
        (fun s => by cases s <;> simp [prngPureAuxBundle, prngSampMacro, Comp.queries])
        (fun g => by cases g <;> simp [Comp.queries]) qRun).trans
        (by simp [dummyPrngDFShallowProg, CostedReduction.totalQueries, Comp.queries])
  have hHybrid : ∀ (qep0 qRun : ℕ),
      (redPRNGAuthDFPaperBucketHybridAtomicProg Dh encPt C ℓ encT
        (idsOf defaultIdKey defaultIdKey) lam qep0 q tL par t).totalQueries
        (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun := by
    intro qep0 qRun; unfold redPRNGAuthDFPaperBucketHybridAtomicProg; dsimp only
    split_ifs
    · exact hSplit qep0 false t qRun
    · exact hSplit qep0 true (t - 1) qRun
    · exact hDummy qRun
  refine phaseQueries_of_total_le_two_add_two_mul fun qRun => ?_
  change R_dyn.totalQueries (fun _ => 1) (fun _ => 0) qRun ≤ 2 + 2 * qRun
  dsimp only [R_dyn, dynBPrngU]
  rw [dynFig8SingleRed_totalQueries_eq, v1SessionRedsHaltedClamped_eq]
  dsimp only [clampSessionCostedReductionFamily]; split_ifs
  · rw [v1SessionRedsHaltedRaw_eq]; exact hHybrid (qep + 1) qRun
  · dsimp only [clampSessionCostedReductions]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hHybrid (q + 4 + 1) qRun
    · rw [dummyFig8SmDFRed_totalQueries_zero]; omega

private theorem compileFsMultiDFAtomic_totalQueries_zero_of_inner_zero {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qepC qR B0 : ℕ)
    (R_inner : CostedReduction _ _ _ _ .unit .unit .bool .bool)
    (hInner0 : R_inner.totalQueries (fun _ => 1) (fun _ => 0) 0 = 0) :
    (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qepC qR B0
      R_inner).totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := by
  dsimp only [compileFsMultiDFAtomic]; split_ifs
  · let rtrM := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
    let K_rtr : ℕ :=
      (rtrM FSHdrTag.tr).queries (fun _ => 1) (fun _ => 0) +
      (rtrM FSHdrTag.ch).queries (fun _ => 1) (fun _ => 0) +
      (rtrM FSHdrTag.cs).queries (fun _ => 1) (fun _ => 0) +
      (rtrM FSHdrTag.cr).queries (fun _ => 1) (fun _ => 0) +
      (rtrM FSHdrTag.dl).queries (fun _ => 1) (fun _ => 0) +
      (rtrM FSHdrTag.ij).queries (fun _ => 1) (fun _ => 0)
    have hRtrLe : ∀ g : FSHdrTag, (rtrM g).queries (fun _ => 1) (fun _ => 0) ≤ K_rtr := fun g => by
      cases g <;> dsimp only [K_rtr] <;> omega
    let P_aux := compilePureAuxRed
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qepC qR B0 ($ᵗ (BitVec 256)))
      (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R_inner
    have hAux0 : P_aux.totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 :=
      Nat.eq_zero_of_le_zero ((compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0)
        (fun _ => 1) (fun _ => 0)
        (fun s => by cases s <;> dsimp only [fsMultiPureAuxBundle, fsMultiSampMacro] <;> simp [Comp.queries])
        (fun g => by cases g <;> dsimp only [fsMultiPureAuxBundle] <;> simp [Comp.queries]) 0).trans hInner0.le)
    have hAuxInit0 := comp_queries_zero_scale (fun _ => 1) (fun _ => K_rtr) P_aux.init
      (fun _ h => absurd h Nat.one_ne_zero)
      (by dsimp only [CostedReduction.totalQueries] at hAux0; omega)
    have hAuxFin0 := comp_queries_zero_scale (fun _ => 1) (fun _ => K_rtr) P_aux.finish
      (fun _ h => absurd h Nat.one_ne_zero)
      (by dsimp only [CostedReduction.totalQueries] at hAux0; omega)
    refine Nat.eq_zero_of_le_zero ((substQueryRed_totalQueries_le
      (I₁ := fsaeadMultiAtomicIface ℓ Pt qepC qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
      (initRouterStExpr ℓ Pt C Dh encPt encT lam)
      (fun s {_} e => Comp.sample (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
        (I := fsaeadHeaderIface ℓ Pt) s e)
      rtrM (fun _ => K_rtr) (fun _ => 1) (fun _ {_} _ => rfl) hRtrLe P_aux 0).trans ?_)
    dsimp only [CostedReduction.totalQueries]; rw [hAuxInit0, hAuxFin0]; omega
  · simp [CostedReduction.totalQueries, Comp.queries]

private theorem dummyFsStage2AtomicProg_totalQueries_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    (dummyFsStage2AtomicProg Dh encPt C ℓ encT (idsOf defaultIdKey defaultIdKey)
      lam).totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := by
  dsimp only [dummyFsStage2AtomicProg, compileFsDFAtomic]
  refine Nat.eq_zero_of_le_zero (guardRed_totalQueries_le_of_pos _ _ _ _ _ _ 0 0 fun _ =>
    (compilePureAuxRed_totalQueries_le _ _ _ (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (fun s => by cases s <;> simp [fsPureAuxBundle, fsSampMacro, Comp.queries])
      (fun g => by cases g <;> simp [Comp.queries]) 0).trans
      (by simp [dummyFsDFShallowProg, CostedReduction.totalQueries, Comp.queries]))

private theorem dynBFs_phase_qGame_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (stage la : Bool) (j : ℕ) (hj : j < q) (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let R_dyn := dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 4 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 4 := by
  intro R_dyn
  have hStep : R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
    rcases hidx with ⟨ht, hEq⟩ | ⟨ht, hEq⟩
    · subst hEq; exact (dynBFs2_totalQueries_le C Dh encPt encT lam t ht j hj stage la).2
    · subst hEq; exact (dynBFs3_totalQueries_le C Dh encPt encT lam t ht j hj stage la).2
  have hDummy0 := dummyFsStage2AtomicProg_totalQueries_zero (ℓ := ℓ) C Dh encPt encT lam
  have hCase0 : ∀ qep0 : ℕ,
      (redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT
        (idsOf defaultIdKey defaultIdKey) lam stage la j (min (2 * q) (q + 2)) q qep0 tL
        t).totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := by
    intro qep0; unfold redFSAuthDFCasePaperMultiAtomicProg; split_ifs
    · unfold redFSAuthDFShiftedDir2PaperMultiAtomicProg; dsimp only; split_ifs
      · exact compileFsMultiDFAtomic_totalQueries_zero_of_inner_zero C Dh encPt encT _ lam
          stage la j qep0 _ _ _ (by dsimp only [redFSAuthDFShiftedDir2PaperMultiProg]
                                    rw [redFSAuthDFShiftedPaperMultiGenProg_totalQueries_eq, Nat.zero_mul])
      · exact hDummy0
    · unfold redFSAuthDFShiftedPaperMultiAtomicProg; dsimp only; split_ifs
      · exact compileFsMultiDFAtomic_totalQueries_zero_of_inner_zero C Dh encPt encT _ lam
          stage la j qep0 _ _ _ (by dsimp only [redFSAuthDFShiftedPaperMultiProg]
                                    rw [redFSAuthDFShiftedPaperMultiGenProg_totalQueries_eq, Nat.zero_mul])
      · exact hDummy0
    · unfold redFSAuthDFPaperMultiAtomicProg; dsimp only; split_ifs
      · exact compileFsMultiDFAtomic_totalQueries_zero_of_inner_zero C Dh encPt encT _ lam
          stage la j qep0 _ _ _ (by rw [redFSAuthDFPaperMultiProg_totalQueries_eq, Nat.zero_mul])
      · exact hDummy0
  have hZero : R_dyn.totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := by
    dsimp only [R_dyn]
    rw [dynBFs_totalQueries_eq C K defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam
      stage la j tL t (fun _ => 1) (fun _ => 0) 0, v1SessionRedsHaltedClamped_eq]
    dsimp only [clampSessionCostedReductionFamily]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; exact hCase0 (qep + 1)
    · dsimp only [clampSessionCostedReductions, clampDFFsRed]; split_ifs
      · rw [v1SessionRedsHaltedRaw_eq]; exact hCase0 (q + 4 + 1)
      · exact dummyFig8SmDFRed_totalQueries_zero C Dh encPt encT lam _ _ _ 0
  dsimp only [R_dyn, CostedReduction.totalQueries] at hZero ⊢
  exact ⟨by omega, hStep, by omega⟩

private theorem dynBFsU_phase_qGame_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t
    R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 4 ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
    R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 4 := by
  intro R_dyn
  have hStep : R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
    (dynBFsU_totalQueries_le C Dh encPt encT lam tL htL par t ht j hj stage la).2
  have hDummy0 := dummyFsStage2AtomicProg_totalQueries_zero (ℓ := ℓ) C Dh encPt encT lam
  have hMulti0 : ∀ (kIdx qep0 : ℕ),
      (redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT
        (idsOf defaultIdKey defaultIdKey) lam stage la kIdx (min (2 * q) (q + 2)) q qep0 tL
        par).totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := by
    intro kIdx qep0; unfold redFSAuthDFPaperMultiBucketAtomicProg; dsimp only; split_ifs
    · refine compileFsMultiDFAtomic_totalQueries_zero_of_inner_zero C Dh encPt encT
        (idsOf defaultIdKey defaultIdKey) lam stage la kIdx _ _ _ _
        (Nat.eq_zero_of_le_zero (coinBranchRed_totalQueries_le (fun _ => 1) (fun _ => 0) _ _ _ 0 0
          rfl ?_ ?_ ?_ ?_ ?_ ?_))
      · dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen]
        simp [initFSMultiDFBucketPaperEStateC, rootFSMultiDFBucketPaperC, lookupMultiDFBucketFC,
          Comp.queries]
      · dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen]
        simp [initFSMultiDFBucketPaperEStateC, rootFSMultiDFBucketPaperC, lookupMultiDFBucketFC,
          Comp.queries]
      · dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen]
        cases la <;> simp [Comp.queries]
      · dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen]
        cases la <;> simp [Comp.queries]
      · dsimp only [CostedReduction.totalQueries, redFSAuthDFPaperMultiBucketModeProg,
          redFSAuthDFPaperMultiBucketModeProgGen]
        cases la <;> simp [initFSMultiDFBucketPaperEStateC, rootFSMultiDFBucketPaperC,
          lookupMultiDFBucketFC, Comp.queries]
      · dsimp only [CostedReduction.totalQueries, redFSAuthDFPaperMultiBucketModeProg,
          redFSAuthDFPaperMultiBucketModeProgGen]
        cases la <;> simp [initFSMultiDFBucketPaperEStateC, rootFSMultiDFBucketPaperC,
          lookupMultiDFBucketFC, Comp.queries]
    · exact hDummy0
  have hZero : R_dyn.totalQueries (fun _ => 1) (fun _ => 0) 0 = 0 := by
    dsimp only [R_dyn]
    rw [dynBFsU_totalQueries_eq C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      stage la j tL par t (fun _ => 1) (fun _ => 0) 0, v1SessionRedsHaltedClamped_eq]
    dsimp only [clampSessionCostedReductionFamily]; split_ifs
    · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper]; split_ifs
      · exact hMulti0 _ (qep + 1)
      · exact hDummy0
    · dsimp only [clampSessionCostedReductions]; split_ifs
      · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper]; split_ifs
        · exact hMulti0 _ (q + 4 + 1)
        · exact hDummy0
      · exact dummyFig8SmDFRed_totalQueries_zero C Dh encPt encT lam _ _ _ 0
  dsimp only [R_dyn, CostedReduction.totalQueries] at hZero ⊢
  exact ⟨by omega, hStep, by omega⟩

private theorem quad_totalCost_arith {a b q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hReLe : a ≤ 40 * b + 4000 * (q + 2)) (hClLe : b ≤ ratchetCostBudgetN q (q + 5)) :
    35 * a ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by
  have hLog32 : Nat.log 2 (q + 5) ≤ 32 :=
    Nat.le_of_lt (Nat.log_lt_of_lt_pow (by positivity) (by omega))
  have hJumps : maxForwardJumps = 25000 := rfl
  have hBudLe : ratchetCostBudgetN q (q + 5) ≤ 4096 * 25033 * (q + 1) ^ 2 := by
    unfold ratchetCostBudgetN; rw [hJumps]
    nlinarith [Nat.mul_le_mul_left (4096 * (q + 1) ^ 2) (by omega : 25000 + (Nat.log 2 (q + 5) + 1) ≤ 25033)]
  have h1 : (q + 1) ^ 2 ≤ (q + 3) ^ 2 := by nlinarith
  have h2 : q + 2 ≤ (q + 3) ^ 2 := by nlinarith
  nlinarith

private theorem dummy_totalCost_le_ratchet {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) {ιW : Type} {W : OracleSpec ιW}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hu : I.uCost = 1) :
    (dummyFig8SmDFRed ℓ C Dh encPt encT lam I).totalCost q ≤
      ratchetCostBudgetN q (q + 5) := by
  dsimp only [dummyFig8SmDFRed, CostedReduction.totalCost, Comp.cost, Expr.cost, ratchetCostBudgetN]
  have h212 : (2 : ℕ) ^ 12 = 4096 := rfl
  have hmax : max 1 (1 + 1 + 1 + 1 + 1 + 32) = 37 := rfl
  rw [hu, h212, hmax]
  have hpos : 1 ≤ maxForwardJumps + (Nat.log 2 (q + 5) + 1) := by omega
  nlinarith [Nat.mul_le_mul_left (4096 * (q + 1) ^ 2) hpos]

private theorem ratchetCostBudgetN_mono_qep {q qep : ℕ} (hqep : qep ≤ q + 4) :
    ratchetCostBudgetN q (qep + 1) ≤ ratchetCostBudgetN q (q + 5) := by
  have hlog : Nat.log 2 (qep + 1) ≤ Nat.log 2 (q + 5) := Nat.log_mono_right (by omega)
  unfold ratchetCostBudgetN; exact Nat.mul_le_mul_left _ (by omega)

private theorem dynBFs_re_totalCost_quad_le {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (hj : j < q) (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)))
    35 * R_re.totalCost q ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by
  intro f R_re
  have hClLe : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q).B_fs stage la j tL t).totalCost q ≤
      ratchetCostBudgetN q (q + 5) := by
    by_cases hqep : qep ≤ q + 4
    · refine le_trans ?_ (ratchetCostBudgetN_mono_qep hqep)
      rw [← ratchetCostBudget_eq_native]
      rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
      · exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
          Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1
      · exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
          Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1
    · rw [v1SessionRedsHaltedClamped_eq]; dsimp only [clampSessionCostedReductionFamily]
      simp only [hqep, ↓reduceIte]; dsimp only [clampSessionCostedReductions, clampDFFsRed]
      split_ifs with hcl
      · have hEqCl : (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
            Dh encPt encT decT lam (q + 4) q).B_fs stage la j tL t =
            (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
              Dh encPt encT decT lam (q + 4) q).B_fs stage la j tL t := by
          rw [v1SessionRedsHaltedClamped_eq]; dsimp only [clampSessionCostedReductionFamily]
          simp only [le_rfl, ↓reduceIte]
        rw [hEqCl, ← ratchetCostBudget_eq_native]
        rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
        · exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
            Dh encPt encT decT lam (q + 4) q).2.2.2.2.2.2.2.2.1 t
            (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, hcl⟩)).2.2 j hj stage la).1
        · exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
            Dh encPt encT decT lam (q + 4) q).2.2.2.2.2.2.2.2.2.1 t
            (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 ht).1, hcl⟩)).2.2 j hj stage la).1
      · exact dummy_totalCost_le_ratchet C Dh encPt encT lam _ rfl
  exact quad_totalCost_arith hq32
    (elimDynRed_re_totalCost_le (ℓ := ℓ) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := fsaeadHeaderIface ℓ Pt) (q := q) hw0 defaultIdKey defaultIdKey
      (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) _
      (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q
        stage la j tL t)) hClLe

private theorem dynBFsU_re_totalCost_quad_le {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (j : ℕ) (hj : j < q) (stage la : Bool) :
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)))
    35 * R_re.totalCost q ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by
  intro f R_re
  have hClLe : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
      Dh encPt encT decT lam qep q).B_fs_u stage la j tL par t).totalCost q ≤
      ratchetCostBudgetN q (q + 5) := by
    by_cases hqep : qep ≤ q + 4
    · refine le_trans ?_ (ratchetCostBudgetN_mono_qep hqep)
      rw [← ratchetCostBudget_eq_native]
      exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la).1
    · rw [v1SessionRedsHaltedClamped_eq]; dsimp only [clampSessionCostedReductionFamily]
      simp only [hqep, ↓reduceIte]; dsimp only [clampSessionCostedReductions]; split_ifs with hcl
      · have hEqCl : (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
            Dh encPt encT decT lam (q + 4) q).B_fs_u stage la j tL par t =
            (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
              Dh encPt encT decT lam (q + 4) q).B_fs_u stage la j tL par t := by
          rw [v1SessionRedsHaltedClamped_eq]; dsimp only [clampSessionCostedReductionFamily]
          simp only [le_rfl, ↓reduceIte]
        rw [hEqCl, ← ratchetCostBudget_eq_native]
        exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
          Dh encPt encT decT lam (q + 4) q).2.2.2.2.2.2.2.2.2.2.1 tL hcl.1 par).2 t hcl.2).2
          j hj stage la).1
      · exact dummy_totalCost_le_ratchet C Dh encPt encT lam _ rfl
  exact quad_totalCost_arith hq32
    (elimDynRed_re_totalCost_le (ℓ := ℓ) (W := FsG Pt ℓ) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (I := fsaeadHeaderIface ℓ Pt) (q := q) hw0 defaultIdKey defaultIdKey
      (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) _
      (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q
        stage la j tL par t)) hClLe

private theorem dynChallSimDF_natCodecHolesRB_tight {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    let qc := dfSessQueryCode_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n_red) fig8CapNat
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      w hw0 (fig8SmDFWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red)
      (outerDFTS ℓ n_red q)
    let Ans : AnsPred J_re := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n_red)
      fig8CapNat
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n_red)
        E_sess EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
        (outerDFXI ℓ q) (outerDFXSTight ℓ n_red q) outerDFXF (outerDFDelta ℓ n_red q)
        ((advWire ℓ Pt (Fig8DFG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXSTight ℓ n_red q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn qc f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  obtain ⟨htD, htS_min, htS, hWidth, _, _, _⟩ := outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  have hPair := dynSinglePair_challSimDF (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
  have hPkg := challSimDF_pkg (xDF := outerDFXF) hWin hℓ hq32 hW hLaw hPtF C K idA idB
    Dh encPt encT decT lam (challSimDF_hxDI_outerDFXI ℓ q) le_rfl
  have hxI3 : 3 ≤ outerDFXI ℓ q := by unfold outerDFXI; omega
  have hGen := dynChallSimDF_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam
  obtain ⟨hΔI, hΔS0, hΔF⟩ := dynChallSimDF_hDelta (n := n_red) hWin hℓ hW C K Dh encPt encT decT lam
  have hΔS : outerDFTD ℓ n_red + (35 * R_re.handle.cost + outerDFXSTight ℓ n_red q) ≤
      outerDFDelta ℓ n_red q :=
    (Nat.add_le_add_left (Nat.add_le_add_left (outerDFXSTight_le_outerDFXS ℓ n_red q) _) _).trans hΔS0
  exact dynDFSimPkg_to_natCodecHolesRB_with_outMatch (Δ := outerDFDelta ℓ n_red q)
    hWin.1 hWin.2 hLaw hPt (fig8SmDFWireBij ℓ Pt) idA idB _ _ hPair hPkg hxI3 hGen
    outerDFQinOf_hQin (fig8_hQMaxFit hWin hℓ hW) htD htS_min htS
    (dynChallSimDF_hLay hWin hW C K Dh encPt encT decT lam) hWidth ⟨hΔI, hΔS, hΔF⟩

/-! ## §2. Unified Opaque-`R_dyn` `SessAdv1Spec` Assemblers (`#53–#59`) -/

private theorem singleRed_re_totalCost_le_20 {ℓ w qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (R_def : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hB : R_def.totalCost q ≤ CryptoVerification.LibsignalSession.ratchetCostBudget q (qep + 1)) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))).totalCost q ≤
      20 * ratchetCostBudgetN q (qep + 1) + 4000 * (q + 2) := by
  have hRe20 := dynFig8SingleRed_re_totalCost_le (W := W) (K := K) (decT := decT) hw0 R_def (q := q)
  have hCl : R_def.totalCost q ≤ ratchetCostBudgetN q (qep + 1) := hB
  nlinarith

private theorem compileDynOuterDFRed_sessAdv1Spec_core {ℓ w n_red qep q qOut xS_run : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin))))
    (ansG_out : W.Domain → ℕ) (n_out : ℕ) (qPredOut : W.Domain → Prop) (tBudget : ℕ)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hCaps : OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin)
        n_red q qc R_dyn))
    (htStepLe :
      (compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin)
        n_red q qc xS_run R_dyn).tStep ≤
      (compileDynOuterDFRed C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin)
        n_red q qc R_dyn).tStep)
    (hTimeSum :
      (compileDynOuterDFRed C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin)
        n_red q qc R_dyn).tInit +
        q * (compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin)
          n_red q qc xS_run R_dyn).tStep +
        (compileDynOuterDFRed C K Dh encPt encT decT lam I_chal w (pos_of_ramWordWindow hWin)
          n_red q qc R_dyn).tFin ≤ tBudget)
    (hWExSum :
      outerDFXI ℓ q / 1024 + q * (xS_run / 1024) + outerDFXF / 1024 ≤
        64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1))
    (hQPrim :
      (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn)).totalQueries
        (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) q ≤
        ratchetCostBudgetN q (qep + 1))
    (hQGame :
      R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 4 ∧
      R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
      R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 4)
    (hNatAll : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
        (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red)
        (outerDFTS ℓ n_red q)
      ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n_red)
          E_sess EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
          (outerDFXI ℓ q) xS_run outerDFXF (outerDFDelta ℓ n_red q)
          ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
            Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
          ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ xS_run) ∧
        (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam wb Ans n_out qPredOut R_dyn)
    (hPhasesClosed :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
      letI := BR.domCodec
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
        (fig8ToSessOps K decT R_dyn))
      let T_run := compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I_chal w hw0 n_red q qc
        xS_run R_dyn
      let Q_init : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.init
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.init
          bPrimWords := 512, wPrimExtra := outerDFXI ℓ q / 1024 }
      let Q_step : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.handle
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.handle
          bPrimWords := 512, wPrimExtra := xS_run / 1024 }
      let Q_fin : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.finish
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.finish
          bPrimWords := 512, wPrimExtra := outerDFXF / 1024 }
      ∀ (x : (IdentityKey × IdentityKey) × Unit)
        (Q_dom : (g : J_re.Tag) → (J_re.dom g).denote → Prop),
        (∀ g x', Q_dom g x' →
          stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut
            (BitCodec.encode (⟨g, x'⟩ : (Computational.Proofs.WordRAM.Compile.Interface.wireSpec J_re).Domain)).length
            (BitCodec.encode (⟨g, x'⟩ : (Computational.Proofs.WordRAM.Compile.Interface.wireSpec J_re).Domain))) →
        Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
          (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.init) →
        Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
          (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.handle) →
        Computational.Proofs.WordRAM.Compile.Phase.LayoutOK (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
          (Computational.Proofs.WordRAM.Compile.CompCompile.compReq E EC_re R_re.finish) →
        outerDFTD ℓ n_red + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n_red q →
        outerDFTD ℓ n_red + (35 * R_re.handle.cost + xS_run) ≤ outerDFDelta ℓ n_red q →
        outerDFTD ℓ n_red + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n_red q →
        ∀ (Reach : ℕ → R_re.σ.denote → Prop)
          (XI : ReductionDsl.Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
          (_ : XI (.cons x .nil) ≤ outerDFXI ℓ q)
          (XS : ReductionDsl.Env [R_re.σ, (fig8SmCodecDF ℓ Pt).Q] → ℕ)
          (_ : CompXB Ans E EC_re R_re.handle XS)
          (_ : ∀ k tq s, k < q → sessFig8DFQPred ℓ n_red tq → Reach (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ xS_run)
          (XF : ReductionDsl.Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
          (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF)
          (_ : ∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2)
          (_ : ∀ k tq s, k < q → sessFig8DFQPred ℓ n_red tq → Reach (k + 1) s →
            ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
              Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1 ∧
              ((Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤
                sessFig8DFAnsCap ℓ q n_red tq ∧ True ∧ Reach k v.2)
          (_ : compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil))
          (_ : ∀ k tq s, k < q → sessFig8DFQPred ℓ n_red tq → Reach (k + 1) s →
            compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)))
          (_ : ∀ k s b, k ≤ q → Reach k s →
            compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))
          (_ : Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
            (wireEval R_re.init (.cons x .nil)))
          (_ : ∀ k tq s, k < q → sessFig8DFQPred ℓ n_red tq → Reach (k + 1) s →
            Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
              (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))))
          (_ : ∀ k s b, k ≤ q → Reach k s →
            Computational.Proofs.WordRAM.Compile.CanonQueries.WireQDom J_re Ans Q_dom
              (wireEval R_re.finish (.cons s (.cons b .nil)))),
        ∃ Invx : ℕ → RAMSnapshot T_run.r → Prop,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T_run.initP T_run.tInit Q_init.qTotal
            (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Invx q snap₀)
            (RAMSnapshot.empty T_run.r) (BitCodec.encode x) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T_run.initP T_run.tInit
            (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (RAMSnapshot.empty T_run.r) (BitCodec.encode x) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
            T_run.initP T_run.tInit Q_init (RAMSnapshot.empty T_run.r) (BitCodec.encode x)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T_run.r), Invx (fuel + 1) snap →
            ∀ gq : (Fig8DFG Pt ℓ).Domain, sessFig8DFQPred ℓ n_red gq →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T_run.handleP T_run.tStep Q_step.qTotal
                (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessFig8DFAnsCap ℓ q n_red gq ∧
                  BitCodec.encode (⟨gq, (gameOf (Fig8DFG Pt ℓ)).decR gq outBits⟩ :
                    Σ q', (Fig8DFG Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                  True ∧ Invx fuel snap')
                snap (BitCodec.encode gq) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
                (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T_run.handleP T_run.tStep
                (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
                T_run.handleP T_run.tStep Q_step snap (BitCodec.encode gq)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T_run.r), Invx fuel snap → ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T_run.finishP T_run.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T_run.finishP T_run.tFin
              (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
              T_run.finishP T_run.tFin Q_fin snap [b]))
    (hQOut :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal
        (fig8ToSessOps K decT R_dyn))
      let T := compileDynOuterDFRed C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn
      let T_run := compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I_chal w hw0 n_red q qc
        xS_run R_dyn
      let Q_init : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.init
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.init
          bPrimWords := 512, wPrimExtra := outerDFXI ℓ q / 1024 }
      let Q_step : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.handle
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.handle
          bPrimWords := 512, wPrimExtra := xS_run / 1024 }
      let Q_fin : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.finish
          qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.finish
          bPrimWords := 512, wPrimExtra := outerDFXF / 1024 }
      ∀ Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T.r → Prop,
        (∀ x,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.initP T.tInit Q_init.qTotal
            (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv x q snap₀)
            (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
            T.initP T.tInit Q_init (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv x (fuel + 1) snap →
            ∀ gq : (Fig8DFG Pt ℓ).Domain, sessFig8DFQPred ℓ n_red gq →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.handleP T_run.tStep Q_step.qTotal
                (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessFig8DFAnsCap ℓ q n_red gq ∧
                  BitCodec.encode (⟨gq, (gameOf (Fig8DFG Pt ℓ)).decR gq outBits⟩ :
                    Σ q', (Fig8DFG Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                  True ∧ Inv x fuel snap')
                snap (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
                T.handleP T_run.tStep Q_step snap (BitCodec.encode gq)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv x fuel snap → ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.finishP T.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
              T.finishP T.tFin Q_fin snap [b])) →
        (∀ pq a, a ∈ support (primImpl pq) →
          ShortAnsAt (sessPrimSpec ℓ Pt) (fun pq => sessAllPrimCap ℓ pq.1) pq a) →
        ∀ (A : Unit → OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool),
          (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
          (∀ a, AllGameQueriesWhere (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red) (A a)) →
          ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
            IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := W) ansG_out)
                (simulateQ (simPrimAdv primImpl W)
                  (T.evalKernel w RAMMacros.none
                    (advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ)) dIn ()) A x q)))
              (fun qy => qy.isRight = true) qOut) :
    let hw0 := pos_of_ramWordWindow hWin
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam I_chal w hw0 n_red q qc R_dyn
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) W (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ansG_out n_out ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q qOut (ratchetCostBudgetN q (qep + 1)) tBudget primImpl T
      (sessFig8DFQPred ℓ n_red) qPredOut (fun _ _ => True) (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 T
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R_dyn)
  let R_re := reSampR f RL
  let T_run := compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I_chal w hw0 n_red q qc xS_run R_dyn
  obtain ⟨hr, hiP, hsP, hfP, htI, htF⟩ :=
    compileDynOuterDFRedAtXS_progs_fuels (n := n_red) (q := q) C K Dh encPt encT decT lam I_chal
      hw0 qc xS_run R_dyn
  let Q_init : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.init
      qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.init
      bPrimWords := 512, wPrimExtra := outerDFXI ℓ q / 1024 }
  let Q_step : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.handle
      qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.handle
      bPrimWords := 512, wPrimExtra := xS_run / 1024 }
  let Q_fin : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wFig8Prim W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.finish
      qGame := Comp.queries (I := J_re) (wFig8Game W C K Dh encPt encT decT lam I_chal) (fun _ => 0) R_re.finish
      bPrimWords := 512, wPrimExtra := outerDFXF / 1024 }
  have hQPrim' : Q_init.qPrim + q * Q_step.qPrim + Q_fin.qPrim ≤ ratchetCostBudgetN q (qep + 1) :=
    (totalQueries_reSampR (f := f) RL (wFig8Prim W C K Dh encPt encT decT lam I_chal)
      (fun _ => 0) q).le.trans hQPrim
  obtain ⟨hGI_eq, hGS_eq, hGF_eq⟩ := reSamp_liftFig8_phase_queries_wGame (W := W) (C := C) (K := K)
    (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (I := I_chal) hw0 R_dyn
  obtain ⟨hGI4, hGS2, hGF4⟩ := hQGame
  have hPhasesAll :
      ∀ x : (IdentityKey × IdentityKey) × Unit,
        ∃ Invx : ℕ → RAMSnapshot T.r → Prop,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.initP T.tInit Q_init.qTotal
            (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Invx q snap₀)
            (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T.initP T.tInit
            (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
            T.initP T.tInit Q_init (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Invx (fuel + 1) snap →
            ∀ gq : (Fig8DFG Pt ℓ).Domain, sessFig8DFQPred ℓ n_red gq →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.handleP T_run.tStep Q_step.qTotal
                (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessFig8DFAnsCap ℓ q n_red gq ∧
                  BitCodec.encode (⟨gq, (gameOf (Fig8DFG Pt ℓ)).decR gq outBits⟩ :
                    Σ q', (Fig8DFG Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                  True ∧ Invx fuel snap')
                snap (BitCodec.encode gq) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
                (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T.handleP T_run.tStep
                (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
                T.handleP T_run.tStep Q_step snap (BitCodec.encode gq)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Invx fuel snap → ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.finishP T.tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T.finishP T.tFin
              (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
              T.finishP T.tFin Q_fin snap [b]) := by
    rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    obtain ⟨Reach_dyn, hNat, hOutM, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩, hFitsS, hFitsF⟩ :=
      hNatAll idA idB
    obtain ⟨ReachExtra, hRE_I, hRE_S, hQD_I, hQD_S, hQD_F⟩ := hTight.extra idA idB
    have hRB := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.toRB (by decide) (by have := hWin.2; omega)
    have hXInit := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.xInit
    obtain ⟨XI, hXI, hXI_le⟩ := hXInit
    have hLayI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.layInit
    have hLayS := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.layStep
    have hLayF := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.layFin
    have hΔI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.ΔInit
    have hΔS := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.ΔStep
    have hΔF := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hNat.ΔFin
    have hReachI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hRB.reachInit
    have hReachS := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hRB.reachStep
    have hFitsI := by let _ := BR.domCodec; let _ := BR.pairCodec; exact hRB.fitsInit
    exact transport_transducer_phases
      (fun r (initP : RAMProgram r) tInit (handleP : RAMProgram r) tStep (finishP : RAMProgram r) tFin =>
        ∃ Invx : ℕ → RAMSnapshot r → Prop,
          (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w initP tInit Q_init.qTotal
            (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (fun s => ∀ a ∈ s, a < bankSz w)
            (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Invx q snap₀)
            (RAMSnapshot.empty r) (BitCodec.encode ((idA, idB), ())) ∧
           RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
            (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) initP tInit
            (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
            (RAMSnapshot.empty r) (BitCodec.encode ((idA, idB), ())) ∧
           StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
            initP tInit Q_init (RAMSnapshot.empty r) (BitCodec.encode ((idA, idB), ()))) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot r), Invx (fuel + 1) snap →
            ∀ gq : (Fig8DFG Pt ℓ).Domain, sessFig8DFQPred ℓ n_red gq →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w handleP tStep Q_step.qTotal
                (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessFig8DFAnsCap ℓ q n_red gq ∧
                  BitCodec.encode (⟨gq, (gameOf (Fig8DFG Pt ℓ)).decR gq outBits⟩ :
                    Σ q', (Fig8DFG Pt ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
                  True ∧ Invx fuel snap')
                snap (BitCodec.encode gq) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
                (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) handleP tStep
                (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
                handleP tStep Q_step snap (BitCodec.encode gq)) ∧
          (∀ (fuel : ℕ) (snap : RAMSnapshot r), Invx fuel snap → ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w finishP tFin Q_fin.qTotal
              (bankSz w) (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out)
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) finishP tFin
              (ansBudgetSum (fun pq => sessAllPrimCap ℓ pq.1) ansG_out) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) W w (fun pq => sessAllPrimCap ℓ pq.1) ansG_out
              finishP tFin Q_fin snap [b]))
      hr hiP hsP hfP htI htF
      (hPhasesClosed ((idA, idB), ())
        (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) wb n_out qPredOut)
        (stageQBufOKWhere_of_sessChalQDomWhere hw0 wb qPredOut)
        hLayI hLayS hLayF hΔI hΔS hΔF
        (fun k s => Reach_dyn k s ∧ ReachExtra k s)
        XI hXI hXI_le XS hXS
        (fun k tq s hk htq hR => hXS_le k tq s hk (sessFig8DFQPred_to_outerDFQinOf hWin htq) hR.1)
        XF hXF (fun k s b hk hR => hXF_le k s b hk hR.1)
        (fun v hv => ⟨hReachI v hv, hRE_I v hv⟩)
        (fun k tq s hk htq hR v hv =>
          let hqIn := sessFig8DFQPred_to_outerDFQinOf hWin htq
          let ⟨hm, hbnd⟩ := hOutM k tq s hk hqIn hR.1 v hv
          let ⟨hbits, hRE'⟩ := hRE_S k tq s hk htq hR.2 v hv
          ⟨hm, hbnd, hbits, trivial, hReachS k s hk hR.1 tq hqIn v hv, hRE'⟩)
        hFitsI
        (fun k tq s hk htq hR => hFitsS k tq s hk (sessFig8DFQPred_to_outerDFQinOf hWin htq) hR.1)
        (fun k s b hk hR => hFitsF k s b hk hR.1)
        hQD_I (fun k tq s hk htq hR => hQD_S k tq s hk htq hR.2)
        (fun k s b hk hR => hQD_F k s b hk hR.2))
  choose Inv hInvSpec using hPhasesAll
  refine
    { hr_lo := hCaps.r_bounds.1
      hr_hi := hCaps.r_bounds.2
      hProgBits := hCaps.descBits_le
      hProgLen := hCaps.progLen_le
      hQOutSem := hQOut Inv fun x =>
        ⟨⟨(hInvSpec x).1.1, (hInvSpec x).1.2.2⟩,
         fun fuel snap hI gq hqP =>
           ⟨((hInvSpec x).2.1 fuel snap hI gq hqP).1, ((hInvSpec x).2.1 fuel snap hI gq hqP).2.2⟩,
         fun fuel snap hI b =>
           ⟨((hInvSpec x).2.2 fuel snap hI b).1, ((hInvSpec x).2.2 fuel snap hI b).2.2⟩⟩
      hPhases :=
        ⟨T.tInit, T_run.tStep, T.tFin, Q_init, Q_step, Q_fin, Inv,
          le_rfl, fun _ _ _ => htStepLe, le_rfl, hTimeSum, hQPrim',
          by dsimp only [Q_init]; rw [hGI_eq]; exact hGI4,
          by dsimp only [Q_step]; rw [hGS_eq]; exact hGS2,
          by dsimp only [Q_fin]; rw [hGF_eq]; exact hGF4,
          le_rfl, le_rfl, le_rfl, hWExSum,
          fun x _ => ⟨(hInvSpec x).1, fun fuel snap hI gq hqP _ => (hInvSpec x).2.1 fuel snap hI gq hqP,
            (hInvSpec x).2.2⟩⟩ }

private theorem compileDynOuterDFRed_cka_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hCaps : OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin) n_red q
        (ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
        R_dyn))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hCost20 :
      let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin)
      (reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        (fig8ToSessOps K decT R_dyn))).totalCost q ≤ 20 * ratchetCostBudgetN q (qep + 1) + 4000 * (q + 2))
    (hWOpSamp :
      (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        (fig8ToSessOps K decT R_dyn)).totalQueries
        (wFig8Prim (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) (fun _ => 0) q ≤
        ratchetCostBudgetN q (qep + 1))
    (hQGame :
      R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
      R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
      R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hQGameSum : R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 + 2 * q)
    (hNatAll : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin
      let qc := ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
      let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
        w hw0 (ckaWireBij ℓ Pt)
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
        (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
      let Ans : AnsPred J_re := ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
      ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n_red)
          E_sess EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
          (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF (outerDFDelta ℓ n_red q)
          ((advWire ℓ Pt (CkaG Pt) (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
            Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
          ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n_red q) ∧
        (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (ckaWireBij ℓ Pt)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxCka (fun _ => True) R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (CkaG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n_red q qc R_dyn)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 qc
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  obtain ⟨hGI_eq, hGS_eq, hGF_eq⟩ := reSamp_liftFig8_phase_queries_wGame (W := CkaG Pt) (C := C)
    (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (I := ckaTargetIface ℓ Pt) hw0 R_dyn
  exact compileDynOuterDFRed_sessAdv1Spec_core hWin C K Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    qc _ ckaAnsBudget sessQueryMaxCka (fun _ => True) _ primImpl R_dyn hCaps le_rfl
    (outerDF_time_sum_le_sessPhaseTimeStd hw0 hℓ C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      qc R_dyn (Or.inl hCost20))
    (outerDF_wPrimExtra_sum_le hℓ) hWOpSamp
    ⟨hQGame.1.trans (by decide), hQGame.2.1, hQGame.2.2.trans (by decide)⟩
    hNatAll hTight
    (fun x Q_dom hqBuf => dynOuterDF_cka_phases_closed hWin hLaw hPtF hℓ hW C K Dh encPt encT decT
      lam R_dyn hOps (shortAnsNonemptyAt_sessAllPrimCap hPtLe _ (fun _ => le_rfl))
      (fun pq => sessAllPrimCap_le_opCap ℓ pq.1) (fun _ => by dsimp only [ckaAnsBudget]; decide)
      x (sessFig8DFQPred ℓ n_red) (fun _ _ => True) Q_dom _
      (fun _ htq => outerDFQinOf_hQin _ (sessFig8DFQPred_to_outerDFQinOf hWin htq)) hqBuf)
    (fun Inv hInv => sessAdv1Spec_hQOutSem_of_qGame_le
      (ansG_in := sessFig8DFAnsCap ℓ q n_red) (ansPredIn := fun _ _ => True) (Inv := Inv)
      le_rfl (fun _ _ _ => le_rfl) le_rfl
      (by dsimp only; rw [hGI_eq, hGS_eq, hGF_eq]; exact hQGameSum)
      fun x _ => ⟨⟨ramPhaseHaltsStepAt_mono_post (fun _ _ h => h.2) (hInv x).1.1, (hInv x).1.2⟩,
        fun fuel snap hI gq hqP _ => (hInv x).2.1 fuel snap hI gq hqP, (hInv x).2.2⟩)

private theorem compileDynOuterDFRed_prng_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hCaps : OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin) n_red q
        (prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap)
        R_dyn))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hCost20 :
      let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w
        (pos_of_ramWordWindow hWin)
      (reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        (fig8ToSessOps K decT R_dyn))).totalCost q ≤ 20 * ratchetCostBudgetN q (qep + 1) + 4000 * (q + 2))
    (hWOpSamp :
      (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        (fig8ToSessOps K decT R_dyn)).totalQueries
        (wFig8Prim (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) (fun _ => 0) q ≤
        ratchetCostBudgetN q (qep + 1))
    (hQGame :
      R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
      R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
      R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hNatAll : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin
      let qc := prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
      let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        w hw0 (prngWireBij ℓ Pt)
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
      let Ans : AnsPred J_re := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
      ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n_red)
          E_sess EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
          (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF (outerDFDelta ℓ n_red q)
          ((advWire ℓ Pt (PrngG Pt) (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
            Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
          ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n_red q) ∧
        (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hEvalQ : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP (R_dyn.eval (fun _ => X) ((idA, idB), ()))
        (fun qy => qy.isRight = true) (min (2 + 2 * q) (q + 3)))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (prngWireBij ℓ Pt)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxPrng (fun _ => True) R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (PrngG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n_red q qc R_dyn)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 qc
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  exact compileDynOuterDFRed_sessAdv1Spec_core hWin C K Dh encPt encT decT lam (prngWireBij ℓ Pt)
    qc _ prngAnsBudget sessQueryMaxPrng (fun _ => True) _ primImpl R_dyn hCaps le_rfl
    (outerDF_time_sum_le_sessPhaseTimeStd hw0 hℓ C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      qc R_dyn (Or.inl hCost20))
    (outerDF_wPrimExtra_sum_le hℓ) hWOpSamp
    ⟨hQGame.1.trans (by decide), hQGame.2.1, hQGame.2.2.trans (by decide)⟩
    hNatAll hTight
    (fun x Q_dom hqBuf => dynOuterDF_prng_phases_closed hWin hLaw hPtF hℓ hW C K Dh encPt encT decT
      lam R_dyn hOps (shortAnsNonemptyAt_sessAllPrimCap hPtLe _ (fun _ => le_rfl))
      (fun pq => sessAllPrimCap_le_opCap ℓ pq.1) (fun _ => by dsimp only [prngAnsBudget]; decide)
      x (sessFig8DFQPred ℓ n_red) (fun _ _ => True) Q_dom _
      (fun _ htq => outerDFQinOf_hQin _ (sessFig8DFQPred_to_outerDFQinOf hWin htq)) hqBuf)
    (fun _ _ => unclamped_prng_hQOutSem hWin hLaw hPtF C K Dh encPt encT decT lam hPrim R_dyn
      (fun idA idB => by
        let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
          (prngTargetIface ℓ Pt) w hw0 (prngWireBij ℓ Pt)
        let _ := BR.domCodec
        let _ := BR.pairCodec
        obtain ⟨Reach_dyn, hNat, _, _, _, _, _⟩ := hNatAll idA idB
        exact ⟨_, Reach_dyn, hNat.toRB (by decide) (by have := hWin.2; omega)⟩)
      hEvalQ)

private theorem compileDynOuterDFRed_fs_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hCaps : OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
        (pos_of_ramWordWindow hWin) n_red q
        (fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
          (fsAnsCap ℓ q n_red) fsCapNat) R_dyn))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hNoChal : RedLoopQueriesIn isNonChalTag
      (reSampR (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          w (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn))))
    (hCostQuad : 35 * (reSampR
        (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
          (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
          (fig8ToSessOps K decT R_dyn))).totalCost q ≤ 8 * 2 ^ 40 * (q + 3) ^ 2)
    (hWOpSamp : (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn)).totalQueries
      (wFig8Prim (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
    (hQGame :
      R_dyn.init.queries (fun _ => 1) (fun _ => 0) ≤ 4 ∧
      R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 ∧
      R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ 4)
    (hNatAll : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin
      let qcFs := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
      let Ans : AnsPred J_re := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
      ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n_red)
          E_sess EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
          (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF (outerDFDelta ℓ n_red q)
          ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
            Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
          ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n_red q) ∧
        (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hEvalQ : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps K decT R_dyn).eval (fun _ => X) ((idA, idB), ()))
        (fun qy => qy.isRight = true) (fsQ q))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat)
      (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red) R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (FsG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n_red q qc R_dyn)
      (sessFig8DFQPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 qc
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  have hAnsHi : ∀ g₀ x', sessFsAnsCap ℓ q n_red ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x') ≤
      fsAnsCap ℓ q n_red g₀ := fun g₀ _ => by cases g₀ <;> exact le_rfl
  exact compileDynOuterDFRed_sessAdv1Spec_core hWin C K Dh encPt encT decT lam
    (fsaeadHeaderWireBij ℓ Pt) qc _ (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
    (sessFsQPred ℓ n_red) _ primImpl R_dyn hCaps le_rfl
    (outerDF_time_sum_le_sessPhaseTimeStd hw0 hℓ C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) qc R_dyn (Or.inr hCostQuad))
    (outerDF_wPrimExtra_sum_le hℓ) hWOpSamp hQGame hNatAll hTight
    (fun x Q_dom hqBuf => dynOuterDF_fs_phases_closed hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT
      decT lam R_dyn hOps (shortAnsNonemptyAt_sessAllPrimCap hPtLe _ (fun _ => le_rfl))
      (fun pq => sessAllPrimCap_le_opCap ℓ pq.1) (sessFsAnsCap_pos ℓ q n_red) hAnsHi hNoChal
      x (sessFig8DFQPred ℓ n_red) (fun _ _ => True) Q_dom _
      (fun _ htq => outerDFQinOf_hQin _ (sessFig8DFQPred_to_outerDFQinOf hWin htq)) hqBuf)
    (fun _ _ => clamped_fs_hQOutSem hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam hPrim
      (fun pq => sessAllPrimCap_le_opCap ℓ pq.1) hAnsHi R_dyn hOps hNoChal hNatAll hEvalQ)

private theorem compileDynOuterDFRed_df_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hCaps : OuterDFTransducerCodeCaps
      (compileDynOuterDFRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
        (pos_of_ramWordWindow hWin) n_red q
        (dfSessQueryCode_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ)
          (fig8DFAnsCap ℓ q n_red) fig8CapNat) R_dyn))
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hNoChal : RedLoopQueriesIn isNonChalTag
      (reSampR (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
          w (pos_of_ramWordWindow hWin))
        (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
          (fig8ToSessOps K decT R_dyn))))
    (hCost20 :
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
        (pos_of_ramWordWindow hWin)
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        (fig8ToSessOps K decT R_dyn))).totalCost q ≤ 20 * ratchetCostBudgetN q (qep + 1) + 4000 * (q + 2))
    (hWOpSamp :
      (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
        (fig8ToSessOps K decT R_dyn)).totalQueries
        (wFig8Prim (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) (fun _ => 0) q ≤
        ratchetCostBudgetN q (qep + 1))
    (hQGame :
      R_dyn.init.queries (fun _ => 1) (fun _ => 0) = 0 ∧
      R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 1 ∧
      R_dyn.finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (hQGameSum :
      R_dyn.init.queries (fun _ => 1) (fun _ => 0) +
        q * R_dyn.handle.queries (fun _ => 1) (fun _ => 0) +
        R_dyn.finish.queries (fun _ => 1) (fun _ => 0) ≤ q)
    (hNatAll : ∀ idA idB : IdentityKey,
      let hw0 := pos_of_ramWordWindow hWin
      let qc := dfSessQueryCode_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
        (fig8DFAnsCap ℓ q n_red) fig8CapNat
      let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) w hw0 (fig8SmDFWireBij ℓ Pt)
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
      let Ans : AnsPred J_re := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
        (fig8DFAnsCap ℓ q n_red) fig8CapNat
      ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n_red)
          E_sess EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
          (outerDFXI ℓ q) (outerDFXSTight ℓ n_red q) outerDFXF (outerDFDelta ℓ n_red q)
          ((advWire ℓ Pt (Fig8DFG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
            Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
          ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXSTight ℓ n_red q) ∧
        (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (fig8SmDFWireBij ℓ Pt)
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n_red) fig8CapNat)
      (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red) R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := dfSessQueryCode_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n_red) fig8CapNat
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (Fig8DFG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl
      (compileDynOuterDFRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n_red q qc R_dyn)
      (sessFig8DFQPred ℓ n_red) (sessFig8DFQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro hw0 qc
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := fun p => (hPt p).le.trans hPt512
  have hAnsHi : ∀ g₀ x', sessFig8DFAnsCap ℓ q n_red ((fig8SmDFWireBij ℓ Pt).toQ g₀ x') ≤
      fig8DFAnsCap ℓ q n_red g₀ := fun g₀ _ => by cases g₀ <;> exact le_rfl
  obtain ⟨htStepLe, hTimeSum, hWExSum⟩ :=
    outerDF_tight_time_sum_le_sessPhaseTimeK_700 hw0 hℓ C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) qc R_dyn hCost20
  obtain ⟨hGI_eq, hGS_eq, hGF_eq⟩ := reSamp_liftFig8_phase_queries_wGame (W := Fig8DFG Pt ℓ)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (I := fig8SmIfaceDF ℓ Pt) hw0 R_dyn
  exact compileDynOuterDFRed_sessAdv1Spec_core hWin C K Dh encPt encT decT lam
    (fig8SmDFWireBij ℓ Pt) qc _ (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
    (sessFig8DFQPred ℓ n_red) _ primImpl R_dyn hCaps htStepLe hTimeSum hWExSum hWOpSamp
    ⟨by rw [hQGame.1]; decide, hQGame.2.1.trans (by decide), by rw [hQGame.2.2]; decide⟩
    hNatAll hTight
    (fun x Q_dom hqBuf => dynOuterDF_df_phases_closed_at_xS hWin hLaw hPtF hℓ hq32 hW C K Dh encPt
      encT decT lam R_dyn (outerDFXSTight ℓ n_red q) hOps
      (shortAnsNonemptyAt_sessAllPrimCap hPtLe _ (fun _ => le_rfl))
      (fun pq => sessAllPrimCap_le_opCap ℓ pq.1) (sessFig8DFAnsCap_pos ℓ q n_red) hAnsHi hNoChal
      x (sessFig8DFQPred ℓ n_red) (fun _ _ => True) Q_dom _
      (fun _ htq => outerDFQinOf_hQin _ (sessFig8DFQPred_to_outerDFQinOf hWin htq)) hqBuf)
    (fun Inv hInv => sessAdv1Spec_hQOutSem_of_qGame_le
      (ansG_in := sessFig8DFAnsCap ℓ q n_red) (ansPredIn := fun _ _ => True) (Inv := Inv)
      le_rfl (fun _ _ _ => htStepLe) le_rfl
      (by dsimp only; rw [hGI_eq, hGS_eq, hGF_eq]; exact hQGameSum)
      fun x _ => ⟨⟨ramPhaseHaltsStepAt_mono_post (fun _ _ h => h.2) (hInv x).1.1, (hInv x).1.2⟩,
        fun fuel snap hI gq hqP _ => (hInv x).2.1 fuel snap hI gq hqP, (hInv x).2.2⟩)

/-! ## §3. Exported `#53–#59` `SessAdv1Spec` Closers -/

private theorem dynSessionRAMRedsTight_outerDF_fields {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw0 : 0 < w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q
      hop2PrgParams hop2PrfParams xSFig8
    let qcDF := dfSessQueryCode_opCap (ℓ := ℓ) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n)
      fig8CapNat
    let qcCka := ckaSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let qcPrng := prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let qcFs := fsSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
    D.challSimDF = compileDynOuterDFRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n q
      qcDF (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) ∧
    (∀ tL t, D.B_cka tL t = compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 n q qcCka (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) ∧
    (∀ tL t, D.B_prng tL t = compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 n q qcPrng (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) ∧
    (∀ stage la j tL t, D.B_fs stage la j tL t = compileDynOuterDFRed C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)) ∧
    (∀ tL par, D.B_cka_u tL par = compileDynOuterDFRed C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) w hw0 n q qcCka
      (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par)) ∧
    (∀ tL par t, D.B_prng_u tL par t = compileDynOuterDFRed C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) w hw0 n q qcPrng
      (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t)) ∧
    (∀ stage la j tL par t, D.B_fs_u stage la j tL par t = compileDynOuterDFRed C K Dh encPt encT
      decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)) :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩

section ExportedClosers

attribute [local irreducible]
  dynSessionRAMRedsTight
  Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynOuterDFCompiled
  compileDynOuterDFRed
  compileDynOuterDFRedAtXS
  dfSessQueryCode_opCap
  ckaSessQueryCode_opCap
  prngSessQueryCode_opCap
  fsSessQueryCode_opCap
  sessPureExtCode
  dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight

/-- **`#53` (`D.challSimDF`) `SessAdv1Spec` closer** on `dynSessionRAMRedsTight`. -/
theorem dynChallSimDF_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q)
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (fig8SmDFWireBij ℓ Pt)
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n_red) fig8CapNat)
      (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red)
      (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (Fig8DFG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl D.challSimDF
      (sessFig8DFQPred ℓ n_red) (sessFig8DFQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro _
  rw [(dynSessionRAMRedsTight_outerDF_fields C K Dh encPt encT decT lam
    (pos_of_ramWordWindow hWin) hop2PrgParams hop2PrfParams xSFig8).1]
  exact compileDynOuterDFRed_df_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
    primImpl (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)
    (dynChallSimDF_codeCaps hWin hℓ hW (ptBitsOf_spec hPtF).1 C K Dh encPt encT decT lam)
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_challSimDF_redOps (ℓ := ℓ) (Pt := Pt)
      (C := C) (K := K) (idA := defaultIdKey) (idB := defaultIdKey) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q)))
    (redLoopQueriesIn_isNonChalTag
      (by rintro (_ | (_ | _)) hg; exact trivial; exact trivial; exact hg rfl)
      (dynChallSimDF_re_loopQueriesIn C K Dh encPt encT decT lam qep q _))
    (singleRed_re_totalCost_le_20 (pos_of_ramWordWindow hWin) _
      (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.1.1)
    ((liftSessBaseRed_totalQueries _ _ q).le.trans
      (dynChallSimDF_wOpSamp_le C K Dh encPt encT decT lam))
    (dynChallSimDF_phase_qGame_zero_one (ℓ := ℓ) (qep := qep) (q := q) C K Dh encPt encT decT lam)
    (dynChallSimDF_totalQueries_game_le C K Dh encPt encT decT lam)
    (fun idA idB => dynChallSimDF_natCodecHolesRB_tight hWin hℓ hq32 hW hLaw hPtF C K idA idB
      Dh encPt encT decT lam)
    hTight

/-- **`#54` (`D.B_cka tL t`) `SessAdv1Spec` closer** on `dynSessionRAMRedsTight`. -/
theorem dynB_cka_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q)
    (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (hshift : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3)))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (ckaWireBij ℓ Pt)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxCka (fun _ => True)
      (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (CkaG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_cka tL t)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro _
  rw [(dynSessionRAMRedsTight_outerDF_fields C K Dh encPt encT decT lam
    (pos_of_ramWordWindow hWin) hop2PrgParams hop2PrfParams xSFig8).2.1]
  have hidx := dfBankIdx_of_lt ht hshift
  refine compileDynOuterDFRed_cka_sessAdv1Spec hWin hℓ hW hLaw hPtF C K Dh encPt encT decT lam
    primImpl (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)
    (dynBCka_codeCaps hWin hℓ hW (ptBitsOf_spec hPtF).1 C K Dh encPt encT decT lam tL t hidx)
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_cka_redOps (ℓ := ℓ) (Pt := Pt) (C := C)
      (K := K) (idA := defaultIdKey) (idB := defaultIdKey) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q) tL t))
    (singleRed_re_totalCost_le_20 (pos_of_ramWordWindow hWin) _ (by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
          Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.1 t htIco).1.1
      · exact ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
          Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.1 t htIco).1.1))
    ((liftSessBaseRed_totalQueries _ _ q).le.trans (by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact dynBCka2_wOpSamp_le C K Dh encPt encT decT lam t htIco
      · exact dynBCka3_wOpSamp_le C K Dh encPt encT decT lam t htIco))
    (dynBCka_phase_qGame_le C K Dh encPt encT decT lam tL t)
    (by rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
        · exact dynBCka2_totalQueries_game_le C K Dh encPt encT decT lam t htIco
        · exact dynBCka3_totalQueries_game_le C K Dh encPt encT decT lam t htIco)
    (fun idA idB => by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact dynBCka2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t htIco
      · exact dynBCka3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t htIco)
    hTight

/-- **`#55` (`D.B_prng tL t`) `SessAdv1Spec` closer** on `dynSessionRAMRedsTight`. -/
theorem dynB_prng_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q)
    (tL : Option ℕ) (t : ℕ) (ht : t < qep + 3)
    (hshift : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3)))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (prngWireBij ℓ Pt)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxPrng (fun _ => True)
      (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (PrngG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_prng tL t)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro _
  rw [(dynSessionRAMRedsTight_outerDF_fields C K Dh encPt encT decT lam
    (pos_of_ramWordWindow hWin) hop2PrgParams hop2PrfParams xSFig8).2.2.1]
  have hidx := dfBankIdx_of_lt ht hshift
  refine compileDynOuterDFRed_prng_sessAdv1Spec hWin hℓ hW hLaw hPtF C K Dh encPt encT decT lam
    hPrim (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)
    (dynBPrng_codeCaps hWin hℓ hW (ptBitsOf_spec hPtF).1 C K Dh encPt encT decT lam tL t hidx)
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_prng_redOps (ℓ := ℓ) (Pt := Pt) (C := C)
      (K := K) (idA := defaultIdKey) (idB := defaultIdKey) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q) tL t))
    (singleRed_re_totalCost_le_20 (pos_of_ramWordWindow hWin) _ (by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
          Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.1 t htIco).2.1.1
      · exact ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
          Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.1 t htIco).2.1.1))
    ((liftSessBaseRed_totalQueries _ _ q).le.trans (by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact dynBPrng2_wOpSamp_le C K Dh encPt encT decT lam t htIco
      · exact dynBPrng3_wOpSamp_le C K Dh encPt encT decT lam t htIco))
    (dynBPrng_phase_qGame_le C K Dh encPt encT decT lam tL t)
    (fun idA idB => by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact dynBPrng2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t htIco
      · exact dynBPrng3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t htIco)
    (fun idA idB X hX => by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact dynBPrng2_eval_qOut C K idA idB Dh encPt encT decT lam t htIco X hX
      · exact dynBPrng3_eval_qOut C K idA idB Dh encPt encT decT lam t htIco X hX)
    hTight

/-- **`#56` (`D.B_fs stage la j tL t`) `SessAdv1Spec` closer** on `dynSessionRAMRedsTight`. -/
theorem dynB_fs_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) (hj : j < q) (ht : t < qep + 3)
    (hshift : (2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3)))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
        (fsAnsCap ℓ q n_red) fsCapNat)
      (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red)
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (FsG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_fs stage la j tL t)
      (sessFig8DFQPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro _
  rw [(dynSessionRAMRedsTight_outerDF_fields C K Dh encPt encT decT lam
    (pos_of_ramWordWindow hWin) hop2PrgParams hop2PrfParams xSFig8).2.2.2.1]
  have hidx := dfBankIdx_of_lt ht hshift
  refine compileDynOuterDFRed_fs_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
    hPrim (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)
    (dynBFs_codeCaps hWin hℓ hW (ptBitsOf_spec hPtF).1 C K Dh encPt encT decT lam stage la j hj tL t hidx)
    (redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (by rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩) (fun _ _ h => h.2) defaultIdKey defaultIdKey
      (R := dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)
      (by rw [dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q
            stage la j tL t]
          exact v1SessionRedsHaltedClamped_B_fs_redOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
            (idA := defaultIdKey) (idB := defaultIdKey) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (qep := qep) (q := q) stage la j tL t))
    (redLoopQueriesIn_isNonChalTag
      (by rintro (_ | (_ | _)) hg; exact trivial; exact trivial; exact hg rfl)
      (dynBFs_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q stage la j tL t _))
    (dynBFs_re_totalCost_quad_le (pos_of_ramWordWindow hWin) hq32 C K Dh encPt encT decT lam
      stage la j hj tL t hidx)
    ((liftSessBaseRed_totalQueries _ _ q).le.trans (by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact dynBFs2_wOpSamp_le C K defaultIdKey defaultIdKey Dh encPt encT decT lam t htIco j hj stage la
      · exact dynBFs3_wOpSamp_le C K defaultIdKey defaultIdKey Dh encPt encT decT lam t htIco j hj stage la))
    (dynBFs_phase_qGame_le C K Dh encPt encT lam stage la j hj tL t hidx)
    (fun idA idB => by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact dynBFs2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t htIco j hj stage la
      · exact dynBFs3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t htIco j hj stage la)
    (fun idA idB X hX => by
      rcases hidx with ⟨htIco, rfl⟩ | ⟨htIco, rfl⟩
      · exact (dynBFs2_eval_isQueryBoundP_fsQ C K idA idB Dh encPt encT decT lam t htIco j hj stage la X hX).2
      · exact (dynBFs3_eval_isQueryBoundP_fsQ C K idA idB Dh encPt encT decT lam t htIco j hj stage la X hX).2)
    hTight

/-- **`#57` (`D.B_cka_u tL par`) `SessAdv1Spec` closer** on `dynSessionRAMRedsTight`. -/
theorem dynB_cka_u_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q)
    (tL : Option ℕ) (par : Bool) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (ckaWireBij ℓ Pt)
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxCka (fun _ => True)
      (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par)) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (CkaG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      ckaAnsBudget sessQueryMaxCka
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (2 + 2 * q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_cka_u tL par)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro _
  rw [(dynSessionRAMRedsTight_outerDF_fields C K Dh encPt encT decT lam
    (pos_of_ramWordWindow hWin) hop2PrgParams hop2PrfParams xSFig8).2.2.2.2.1]
  exact compileDynOuterDFRed_cka_sessAdv1Spec hWin hℓ hW hLaw hPtF C K Dh encPt encT decT lam
    primImpl (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par)
    (dynBCkaU_codeCaps hWin hℓ hW (ptBitsOf_spec hPtF).1 C K Dh encPt encT decT lam tL htL par)
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_cka_u_redOps (ℓ := ℓ) (Pt := Pt)
      (C := C) (K := K) (idA := defaultIdKey) (idB := defaultIdKey) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q) tL par))
    (singleRed_re_totalCost_le_20 (pos_of_ramWordWindow hWin) _
      ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).1.1)
    ((liftSessBaseRed_totalQueries _ _ q).le.trans
      (dynBCkaU_wOpSamp_le C K Dh encPt encT decT lam tL htL par))
    (dynBCkaU_phase_qGame_le C K Dh encPt encT decT lam tL par)
    (dynBCkaU_totalQueries_game_le C K Dh encPt encT decT lam tL htL par)
    (fun idA idB => dynBCkaU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT
      decT lam tL htL par)
    hTight

/-- **`#58` (`D.B_prng_u tL par t`) `SessAdv1Spec` closer** on `dynSessionRAMRedsTight`. -/
theorem dynB_prng_u_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q)
    (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3))
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (prngWireBij ℓ Pt)
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap)
      sessQueryMaxPrng (fun _ => True)
      (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t)) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (PrngG Pt)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      prngAnsBudget sessQueryMaxPrng
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (min (2 + 2 * q) (q + 3)) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_prng_u tL par t)
      (sessFig8DFQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro _
  rw [(dynSessionRAMRedsTight_outerDF_fields C K Dh encPt encT decT lam
    (pos_of_ramWordWindow hWin) hop2PrgParams hop2PrfParams xSFig8).2.2.2.2.2.1]
  exact compileDynOuterDFRed_prng_sessAdv1Spec hWin hℓ hW hLaw hPtF C K Dh encPt encT decT lam
    hPrim (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t)
    (dynBPrngU_codeCaps hWin hℓ hW (ptBitsOf_spec hPtF).1 C K Dh encPt encT decT lam tL htL par t ht)
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_prng_u_redOps (ℓ := ℓ) (Pt := Pt)
      (C := C) (K := K) (idA := defaultIdKey) (idB := defaultIdKey) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (qep := qep) (q := q) tL par t))
    (singleRed_re_totalCost_le_20 (pos_of_ramWordWindow hWin) _
      (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
        Dh encPt encT decT lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).1.1)
    ((liftSessBaseRed_totalQueries _ _ q).le.trans
      (dynBPrngU_wOpSamp_le C K Dh encPt encT decT lam tL htL par t ht))
    (dynBPrngU_phase_qGame_le C K Dh encPt encT decT lam tL par t)
    (fun idA idB => dynBPrngU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT
      decT lam tL htL par t ht)
    (fun idA idB X hX => dynBPrngU_eval_qOut C K idA idB Dh encPt encT decT lam tL htL par t ht X hX)
    hTight

/-- **`#59` (`D.B_fs_u stage la j tL par t`) `SessAdv1Spec` closer** on `dynSessionRAMRedsTight`. -/
theorem dynB_fs_u_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 2))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 3)) (hj : j < q)
    (hTight : DynOuterDFTightExtra (ℓ := ℓ) (w := w) (n := n_red) (q := q) hWin C K Dh encPt
      encT decT lam (fsaeadHeaderWireBij ℓ Pt)
      (fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
        (fsAnsCap ℓ q n_red) fsCapNat)
      (sessQueryMaxFs ℓ n_red) (sessFsQPred ℓ n_red)
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)) :
    let D := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w
      (pos_of_ramWordWindow hWin) n_red qep q hop2PrgParams hop2PrfParams xSFig8
    SessAdv1Spec ℓ Pt (Fig8DFG Pt ℓ) (FsG Pt ℓ)
      (sessFig8DFAnsCap ℓ q n_red) (sessQueryMaxF8 ℓ n_red)
      (sessFsAnsCap ℓ q n_red) (sessQueryMaxFs ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red q (fsQ q) (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red)
      primImpl (D.B_fs_u stage la j tL par t)
      (sessFig8DFQPred ℓ n_red) (sessFsQPred ℓ n_red) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  intro _
  rw [(dynSessionRAMRedsTight_outerDF_fields C K Dh encPt encT decT lam
    (pos_of_ramWordWindow hWin) hop2PrgParams hop2PrfParams xSFig8).2.2.2.2.2.2]
  exact compileDynOuterDFRed_fs_sessAdv1Spec hWin hℓ hq32 hW hLaw hPtF C K Dh encPt encT decT lam
    hPrim (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)
    (dynBFsU_codeCaps hWin hℓ hW (ptBitsOf_spec hPtF).1 C K Dh encPt encT decT lam stage la j hj
      tL htL par t ht)
    (redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
      (by rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩) (fun _ _ h => h.2) defaultIdKey defaultIdKey
      (R := dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)
      (by rw [dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q
            stage la j tL par t]
          exact v1SessionRedsHaltedClamped_B_fs_u_redOps (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
            (idA := defaultIdKey) (idB := defaultIdKey) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (qep := qep) (q := q) stage la j tL par t))
    (redLoopQueriesIn_isNonChalTag
      (by rintro (_ | (_ | _)) hg; exact trivial; exact trivial; exact hg rfl)
      (dynBFsU_re_loopQueriesIn (ℓ := ℓ) C K Dh encPt encT decT lam qep q stage la j tL par t _))
    (dynBFsU_re_totalCost_quad_le (pos_of_ramWordWindow hWin) hq32 C K Dh encPt encT decT lam
      tL htL par t ht j hj stage la)
    ((liftSessBaseRed_totalQueries _ _ q).le.trans
      (dynBFsU_wOpSamp_le C K defaultIdKey defaultIdKey Dh encPt encT decT lam
        tL htL par t ht j hj stage la))
    (dynBFsU_phase_qGame_le C K Dh encPt encT decT lam tL htL par t ht j hj stage la)
    (fun idA idB => dynBFsU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT
      decT lam tL htL par t ht j hj stage la)
    (fun idA idB X hX => (dynBFsU_eval_isQueryBoundP_fsQ C K idA idB Dh encPt encT decT lam
      tL htL par t ht j hj stage la X hX).2)
    hTight

end ExportedClosers

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DF2
