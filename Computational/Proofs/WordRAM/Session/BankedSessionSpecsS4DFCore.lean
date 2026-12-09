/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import WireBij appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import WireQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import RedOps appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB and compReq appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import RedHolesRB appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, numRegs, wireEval, and wireSpec appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import LayoutOK appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in exported signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec  -- proof-setup: allow-public-import bankSz appears in exported signatures
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc  -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in exported signatures
public import Computational.Proofs.WordRAM.Link.TransducerCompose  -- proof-setup: allow-public-import simPrimAdv appears in exported signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessBankedStage34  -- proof-setup: allow-public-import wFig8Prim, wFig8Game, and sessChalQDomWhere re-exported for s4 DF callers
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ  -- proof-setup: allow-public-import isNonChalTag appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ  -- proof-setup: allow-public-import PhaseQSpec and StagePhaseQBound appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import AllGameQueriesWhere, sessFig8DFAnsCap, sessFig8DFQPred, sessPhaseTimeK, and sessPhaseTimeStd appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8Core  -- proof-setup: allow-public-import Fig8LikePhasesClosedProp appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import defaultIdKey, dynExtOps, dynInTy, elimDynRed, instDynRed, and pureOpLiftFig8 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynFig8SingleRed appears in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynOuterDFRed and dynFig8SmDFCodecCode appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fig8CapNat and fsCapNat appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import compileFig8Adv, fig8ToSessOps, liftSessBaseRed, reSampEC, sessBaseIface, sessReSampFn, sessReSampWireBij, and withAtomicSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops  -- proof-setup: allow-public-import RedLoopQueriesIn appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import fig8UnliftedOpB, mkSessRedParams, sessBaseExtCodeC, and sessPureExtCode appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8DFRMatch and fig8SmRTSer appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import ckaWireBij, fig8SmDFWireBij, fsaeadHeaderWireBij, and prngWireBij appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import wireBridgeT appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8DFAnsCap and fsAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import outerDFQinOf appears in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerDFDelta, outerDFTD, outerDFTS, outerDFXF, outerDFXI, outerDFXS, outerDst, outerFB, and outerHB appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import ckaChalAnsA_opCap, ckaPrngAnsCap, ckaSessQueryCode_opCap, dfChalAnsA_opCap, dfSessQueryCode_opCap, fsChalAnsA_opCap, fsSessQueryCode_opCap, prngChalAnsA_opCap, prngSessQueryCode_opCap, and sessOpAnsCap appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB and nativeRC appear in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Shared 3-Phase & `hQOutSem` Closers for `#22` Session Slice `s4` DF Hops (`BankedSessionSpecsS4DFCore`)

**Not trusted.** Reduction-agnostic core bridges shared across all 7 dynamic `OuterDF`
(`Fig8DFG Pt ℓ`) reductions (`#53–#59`), built over `AutoSessBankedCore` and `AutoSessBankedStage34`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG SessPrimArgs advWire gameOf
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum ramQueryIOK ramTime ramTime0 ramTimeK restrictAnsAt)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (BV256 Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface fig8CtT fig8SmCodecDF fig8SmIfaceDF
  fsaeadHeaderIface lpubT prngTargetIface)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij liftC_cost_le)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (QueryCodeCanonOn WireQDom
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseFuel)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG RedGenOK1 RedHolesRB
  compileRedB desSerOKG_of_desSerOK phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr gsupp numRegs regHp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ExtOKCHaltOn)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_fig8DFG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_one)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (compQFit_true comp_queries_le_add
  desSerOKG_clamped_rawHalts_wireIso ecEq_canonOn_exprOn ecEq_clampOKOn_exprOn
  ecEq_wCost_of_compXB_div ramPhaseHaltsStepAt_mono_post shortAnsNonemptyAt_optRange
  shortAnsNonemptyAt_sum stagePhaseQBound_of_desSerOKG_clamped_wireIso
  stagePhaseQBound_of_phaseOKG_wireIso wCost_mono_rem)
open Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 (clamped_sess_hQOutSem_of_desSer
  desSerOKG_mono_gsupp dfAnsA₀_to_A_clamp fig8SmRTSer_bits_arm0_eq fsAnsA₀_to_A_clamp
  mul_1024_wtStageExtra_le_opCap_XQ noChalInLoops_of_loopQueriesIn sessOpOfBaseTag_ansB_le
  shortAnsAt_opCap_nonChal unclamped_sess_hQOutSem wtStage_toQ_le)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (ckaSessQueryCode_opCap_canonOn
  dfAnsA₀_eq_on_nonChal dfAnsA₀_opCap dfClampFn dfClampFn_eq_on_nonChal
  dfSessQueryCode_opCap_canonClamp fsAnsA₀_eq_on_nonChal fsAnsA₀_opCap
  fsClampFn fsClampFn_eq_on_nonChal fsSessQueryCode_opCap_canonClamp isNonChalTag
  prngSessQueryCode_opCap_canonOn)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (QueryCodeClampOKOn)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (AllGameQueriesWhere
  sessFig8DFAnsCap sessFig8DFQPred sessPhaseTimeK sessPhaseTimeStd sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsFig8Core (Fig8LikeDesSer3Prop
  Fig8LikePhasesClosedProp dynFig8Like_phases_core fig8Like_desSerOKG_3phases)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdKey dynExtOps dynInTy
  elimDynComp_cost_le_two elimDynRed instDynComp_cost instDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8SingleRed
  dynFig8SingleRed_totalCost_le)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterDFRed
  dynFig8SmDFCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv compileRedB_reSampR
  dropSamplePtC dropSamplePtC_cost fig8ToSessOps inlOpsC inlOpsC_cost liftSessBaseRed
  noSamplePt_liftC ptStbl reSampEC sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops (RedLoopQueriesIn)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (ckaG_sigma_split
  compileExpr_sessPureExtCode_ok fig8DFG_sigma_split fig8UnliftedOpB fsG_sigma_split
  mkSessRedParams prngG_sigma_split reSampEC_sessBaseExtCodeC_eq reSampQC
  reSamp_liftFig8_queriesIn_flat reSamp_liftFig8_redOps sessBaseExtCodeC sessFlatTag
  sessPureExtCode sessPureOpB sessWireAnsA)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  postLe_sessTblL)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch fig8SmDFQDesCode
  fig8SmDFQDesLen fig8SmDFR_decR_eq_rdec fig8SmRTSer fig8SmRTSer_bits_arm1
  fig8SmRTSer_bits_arm2 fig8SmRTSer_bits_inl_none fig8SmSer fig8SmSerLen nativeWire_decodeOut_eq
  phaseDesCode phaseDesLen)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8_hQMaxFit)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmDFWireBij
  fsaeadHeaderWireBij fsaeadHeader_fwdU prngTarget_fwdU prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap fsAnsCap)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (dfStepTS_le_outerDFTS outerDFQinOf
  outerDFQinOf_hQin)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8CapNat fits_fig8DFAnsCap
  fits_fsAnsCap fits_fsCapNat fits_outerPrimCap nativeRC_phaseOverhead_sum outerDFDelta outerDFTD
  outerDFTS outerDFXF outerDFXI outerDFXS outerDF_hWidth
  outerDF_phaseOverhead_le_ratchetCostBudgetN outerDst outerFB outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaChalAnsA_opCap ckaPrngAnsCap
  ckaSessQueryCode_opCap cka_chalAns_opCap dfChalAnsA_opCap dfSessQueryCode_opCap
  dfSessQueryCode_opCap_okOn fig8RedGenOK1_cka_opCap fig8RedGenOK1_df_opCap
  fig8RedGenOK1_fs_opCap fig8RedGenOK1_prng_opCap fits_ckaPrngAnsCap fits_sessOpAnsCap
  fsChalAnsA_opCap fsSessQueryCode_opCap fsSessQueryCode_opCap_okOn mkSessQueryCodeOfChal_opCap
  prngChalAnsA_opCap prngSessQueryCode_opCap prng_chalAns_opCap sessAnsPred_opCap sessOpAnsCap
  sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileComp_sessPureExtCode_ok35HT
  nativeRC_finish_touched_lt nativeRC_init_touched_lt sessionRAMTimeMax_four_mul_lt_bankSize)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (RAMPhaseRawHaltsAt
  nativeRC_phases_haltStep_of_raw_halts ramPhaseRawHaltsAt_of_phaseOKG_q_wireIso)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (Fig8InitDesSpec
  compOps_mono_34 desSerOKG_nativeRC_finish_34 desSerOKG_nativeRC_handle_34 desSerOK_nativeRC_init_34
  fig8InitDesSpec_dynInUnit fig8SmRSerCode_serNatOKPT_outBound fig8SmSer_bool_serNatOKPT
  fig8SmSer_unit_serNatOKPT inOK_of_len_le_34 phaseDesCode_bool_desOKT shortAnsAt_le_sessWireAnsA
  transducer_progs_eq_of_eq)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF (dynFig8SmDFCodecCode_ccEq
  fig8SmDFCodecCode_step_desOKT65 outerDFSlice_phases_haltStep_of_ext)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes (
  ckaSessExtCodeC_extOKCHaltOn_closed dfSessExtCodeC_extOKCHaltOn_closed
  fsSessExtCodeC_extOKCHaltOn_closed prngSessExtCodeC_extOKCHaltOn_closed)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser nativeRC
  sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Re-Exports, `DynOuterDFTightExtra`, & `Fig8DFG` Query/Output Bridges -/

abbrev wFig8Prim := @AutoSessBankedStage34.wFig8Prim
abbrev wFig8Game := @AutoSessBankedStage34.wFig8Game
abbrev sessChalQDomWhere := @AutoSessBankedStage34.sessChalQDomWhere
abbrev stageQBufOKWhere_of_sessChalQDomWhere :=
  @AutoSessBankedStage34.stageQBufOKWhere_of_sessChalQDomWhere
abbrev transport_transducer_phases := @AutoSessBankedStage34.transport_transducer_phases
abbrev reSamp_liftFig8_phase_queries_wGame :=
  @AutoSessBankedStage34.reSamp_liftFig8_phase_queries_wGame
abbrev phaseQueries_of_total_le_two_add_two_mul :=
  @AutoSessBankedStage34.phaseQueries_of_total_le_two_add_two_mul

/-- Packaged tight per-tag `Fig8DFG` output bit-length (`sessFig8DFAnsCap ℓ q n`) and outgoing
challenger `WireQDom` (`sessChalQDomWhere hI n_out qPredOut`) obligation on a dynamic `OuterDF`
reduction `R_dyn` across all `x = ((idA, idB), ())`. -/
structure DynOuterDFTightExtra {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))))
    (n_out : ℕ) (qPredOut : W.Domain → Prop)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool) : Prop where
  extra : ∀ (idA idB : IdentityKey),
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R_dyn))
    let Q_dom := sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hI n_out qPredOut
    ∃ ReachExtra : ℕ → R_re.σ.denote → Prop,
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)),
        ReachExtra q v.2) ∧
      (∀ k tq s, k < q → sessFig8DFQPred ℓ n tq → ReachExtra (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          ((fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1).length ≤ sessFig8DFAnsCap ℓ q n tq ∧
          ReachExtra k v.2) ∧
      WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons ((idA, idB), ()) .nil)) ∧
      (∀ k tq s, k < q → sessFig8DFQPred ℓ n tq → ReachExtra (k + 1) s →
        WireQDom J_re Ans Q_dom
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)))) ∧
      (∀ k s b, k ≤ q → ReachExtra k s →
        WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil))))

/-- `sessFig8DFQPred ℓ n t` implies `outerDFQinOf Pt ℓ w n t` on any `RAMWordWindow w`. -/
theorem sessFig8DFQPred_to_outerDFQinOf {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) {t : (Fig8DFG Pt ℓ).Domain}
    (ht : sessFig8DFQPred ℓ n t) :
    outerDFQinOf Pt ℓ w n t := by
  obtain ⟨hFit, hNat60⟩ := ht
  have hpow : 2 ^ 60 ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (le_trans (by decide : 60 ≤ 64) hWin.1)
  have hLpub : ∀ (k : ℕ) pub,
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit k
        (lpubT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.lpubV pub) := by
    rintro k ⟨_, _, _, _ | _⟩ <;> exact ⟨trivial, trivial, trivial, trivial⟩
  have hOptBV : ∀ (k : ℕ) (r : Option (BitVec 256)),
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit k
        (.opt (BV256 (ℓ := ℓ) (Pt := Pt))) r := by rintro k (_ | _) <;> exact trivial
  have hCt : ∀ (k : ℕ) (c : CryptoGames.Ratchet.LibsignalSim.Fig8C Pt),
      c.1.1 < 2 ^ k → c.2.1 < 2 ^ k →
      Computational.Proofs.WordRAM.Session.NatFieldsFit.Ty.NatLeavesFit k
        (fig8CtT (ℓ := ℓ) (Pt := Pt)) (ReductionDsl.fig8CtV c) := by
    rintro k ⟨⟨_, _ | _⟩, _, _⟩ h1 h2 <;> exact ⟨⟨h1, trivial⟩, h2, ⟨trivial, trivial⟩, trivial⟩
  have hFitK : ∀ k, 2 ^ 60 ≤ 2 ^ k → natFieldsFit k (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t := by
    intro k hk
    rcases t with (((((⟨_, ⟨pub, _⟩, r⟩ | ⟨_, ⟨pub0, _⟩, ⟨pub1, _⟩, r⟩) |
        ⟨_, c⟩) | ⟨_, c⟩) | _) | ⟨_, c1, c2⟩)
    · exact ⟨trivial, ⟨hLpub k pub, trivial⟩, hOptBV k r⟩
    · exact ⟨trivial, ⟨hLpub k pub0, trivial⟩, ⟨hLpub k pub1, trivial⟩, hOptBV k r⟩
    · exact ⟨trivial, hCt k c (lt_of_lt_of_le hNat60.1 hk) (lt_of_lt_of_le hNat60.2 hk)⟩
    · exact ⟨trivial, hCt k c (lt_of_lt_of_le hNat60.1 hk) (lt_of_lt_of_le hNat60.2 hk)⟩
    · exact trivial
    · exact ⟨trivial, hCt k c1 (lt_of_lt_of_le hNat60.1.1 hk) (lt_of_lt_of_le hNat60.1.2 hk),
        hCt k c2 (lt_of_lt_of_le hNat60.2.1 hk) (lt_of_lt_of_le hNat60.2.2 hk)⟩
  exact ⟨hFitK w hpow, hFit, hFitK 60 le_rfl⟩


private theorem outerDFRMatch_pair_encode_and_len {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] (hLaw : LawfulBitCodec Pt)
    (t : (Fig8DFG Pt ℓ).Domain) (r : (fig8SmCodecDF ℓ Pt).R.denote) (outBits : List Bool)
    (hout : outBits = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r)
    (hm : Fig8DFRMatch t r) (hbnd : Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r) :
    outBits.length ≤ 2 * n + 48 * ℓ + 2 ^ 28 * (q + 2) + 2 ^ 26 ∧
    BitCodec.encode (⟨t, (gameOf (Fig8DFG Pt ℓ)).decR t outBits⟩ : Σ q', (Fig8DFG Pt ℓ).Range q') =
      BitCodec.encode t ++ outBits ∧
    (gameOf (Fig8DFG Pt ℓ)).decR t outBits = (fig8SmCodecDF ℓ Pt).rdec t r := by
  subst hout
  have hdec := fig8SmDFR_decR_eq_rdec hLaw w t r hm
  refine ⟨hbnd.bits_length_le.trans (by omega), ?_, hdec⟩
  rw [fig8DFG_sigma_split t _, hdec]; congr 1
  rcases hm with rfl | rfl | rfl | hm'
  · rw [fig8SmRTSer_bits_inl_none]; rcases t with ((((_ | _) | _) | _) | _) | _ <;> rfl
  · change _ = [false]; rcases t with ((((_ | _) | _) | _) | _) | _ <;> rfl
  · change _ = [false]; rcases t with ((((_ | _) | _) | _) | _) | _ <;> rfl
  · rcases t with ((((q0 | q1) | q2) | q3) | q4) | q5 <;> rcases r with ct? | (rr? | st?) <;>
      first | exact hm'.elim | exact (fig8SmRTSer_bits_arm0_eq w ct?).symm
            | exact (fig8SmRTSer_bits_arm1 w rr?).symm | exact (fig8SmRTSer_bits_arm2 w st?).symm

/-! ## §2. Bank Ceiling, Cost-Lift, & Fuel-Sum Bounds -/

theorem outerDF_wPrimExtra_sum_le {ℓ n_red qep q : ℕ} (hℓ : ℓ < 10 ^ 6) :
    outerDFXI ℓ q / 1024 + q * (outerDFXS ℓ n_red q / 1024) + outerDFXF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) := by
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 102400000 * (q + 1) ^ 2 ≤ ratchetCostBudgetN q (qep + 1) := by
    unfold ratchetCostBudgetN; rw [hJumps]; norm_num; nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hXI : outerDFXI ℓ q / 1024 ≤ 1024000000 + 4194304 * (q + 2) := by
    dsimp only [outerDFXI]; norm_num; omega
  have hXS : outerDFXS ℓ n_red q / 1024 ≤ n_red + 1024000000 + 4294967296 * (q + 2) := by
    dsimp only [outerDFXS]; norm_num; omega
  have hXF : outerDFXF / 1024 = 32768 := by decide
  have hqXS := Nat.mul_le_mul_left q hXS
  nlinarith


private theorem outerDFBankCeiling_le_bankSz {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ bankSz w := by
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW
  have hRatch : 102400000 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN maxForwardJumps; norm_num; nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hTimeGe : 65536 * (102400000 * (q + 3) ^ 2) + 1024 * ((q + 3) * (n + 1)) ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; nlinarith
  have hTS : outerDFTS ℓ n q ≤ 200 * n + 8192 * ℓ + 2 ^ 40 * (q + 2) + 2048 := by
    rcases q with _ | m <;> dsimp only [outerDFTS] <;> simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false] <;> nlinarith
  have hCeil : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤
      4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) := by
    dsimp only [Hmax, outerHB, outerFB, outerDFDelta, outerDFTD, outerPhaseCostCap, outerDFXS,
      Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8]
    have hℓQ := Nat.mul_le_mul_right (q + 2) hℓ.le
    nlinarith [Nat.zero_le (q * q), Nat.zero_le (q * n), Nat.zero_le q, Nat.zero_le n, Nat.zero_le ℓ]
  exact hCeil.trans (Nat.le_of_lt hBank)

private theorem expr_renameM_cost_eq {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t) : (Expr.renameM ξ e).cost = e.cost := by
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

private theorem comp_renameM_cost_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O I Γ t) : (Comp.renameM ξ c).cost = c.cost := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost_eq, *]

private theorem liftReC_cost_le_twenty {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {rIn : Ty (atomicSig ℓ Pt)}
    (R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) rIn .unit .bool .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_id_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_id))
    ∀ q, R_id_re.totalCost q ≤ 20 * R_id.totalCost q := by
  intro f R_id_re q
  have hPhase20 : ∀ {Γ t} (cm : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t),
      (reSampC f (dropSamplePtC (Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
        (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC cm))) (noSamplePt_liftC W I _ _))).cost ≤ 20 * cm.cost := fun cm => by
    rw [cost_reSampC]
    have e2 := liftC_cost_le (I := withAtomicSmp I) (E := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (stbl := ptStbl ℓ Pt W I)
      (atomicSessionOps_cost_pos (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (postLe_sessTblL ℓ Pt W C K Dh encPt encT decT lam) (inlOpsC (inlOpsC cm))
    simp only [inlOpsC_cost] at e2; exact (dropSamplePtC_cost _ _).trans_le e2
  have hI : R_id_re.init.cost ≤ 20 * R_id.init.cost := hPhase20 R_id.init
  have hH0 : R_id_re.handle.cost ≤ 20 * R_id.handle.cost := hPhase20 R_id.handle
  have hF : R_id_re.finish.cost ≤ 20 * R_id.finish.cost := hPhase20 R_id.finish
  have hMax : max (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f).uCost
      (R_id_re.handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) ≤
      20 * max (withAtomicSmp I).uCost (R_id.handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) :=
    max_le (le_trans (Nat.le_mul_of_pos_left _ (by decide)) (Nat.mul_le_mul_left 20 (le_max_left _ _)))
      (le_trans (by omega) (Nat.mul_le_mul_left 20 (le_max_right _ _)))
  rw [CostedReduction.totalCost, CostedReduction.totalCost]
  have hqM := Nat.mul_le_mul_left q hMax; nlinarith

theorem dynFig8SingleRed_re_totalCost_le {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (R_def : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    R_re.totalCost q ≤ 20 * R_def.totalCost q + 4000 := by
  intro f R_re
  have h20 := liftReC_cost_le_twenty (W := W) (K := K) (decT := decT) hw0 (dynFig8SingleRed R_def) q
  have h12 := dynFig8SingleRed_totalCost_le R_def q
  dsimp only [R_re, f] at *
  omega

theorem elimDynRed_re_totalCost_le {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_stat) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    R_re.totalCost q ≤ 40 * R_stat.totalCost q + 4000 * (q + 2) := by
  subst hInst; intro f R_re; let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
  have h20 := liftReC_cost_le_twenty (W := W) (K := K) (decT := decT) hw0 (elimDynRed LiftF R_ext) q
  have hEI := elimDynComp_cost_le_two LiftF R_ext.init; have hEH := elimDynComp_cost_le_two LiftF R_ext.handle
  have hEF := elimDynComp_cost_le_two LiftF R_ext.finish
  have hCI := instDynComp_cost LiftF idA idB R_ext.init; have hCH := instDynComp_cost LiftF idA idB R_ext.handle
  have hCF := instDynComp_cost LiftF idA idB R_ext.finish
  have hI_src : (elimDynRed LiftF R_ext).init.cost ≤ 2 * (instDynRed LiftF idA idB R_ext).init.cost + 50 := by
    unfold elimDynRed instDynRed; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2, comp_renameM_cost_eq]; omega
  have hH_src : (elimDynRed LiftF R_ext).handle.cost ≤ 2 * (instDynRed LiftF idA idB R_ext).handle.cost + 50 := by
    unfold elimDynRed instDynRed; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3, comp_renameM_cost_eq]; omega
  have hF_src : (elimDynRed LiftF R_ext).finish.cost ≤ 2 * (instDynRed LiftF idA idB R_ext).finish.cost + 50 := by
    unfold elimDynRed instDynRed; simp only [Comp.cost, Expr.cost, Expr.v0, Expr.v2, comp_renameM_cost_eq]; omega
  have hMax : max (withAtomicSmp I).uCost ((elimDynRed LiftF R_ext).handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) ≤
      2 * max (withAtomicSmp I).uCost ((instDynRed LiftF idA idB R_ext).handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) + 50 :=
    max_le (by have := le_max_left (withAtomicSmp I).uCost ((instDynRed LiftF idA idB R_ext).handle.cost + (fig8SmCodecDF ℓ Pt).codecCost); omega)
      (by have := le_max_right (withAtomicSmp I).uCost ((instDynRed LiftF idA idB R_ext).handle.cost + (fig8SmCodecDF ℓ Pt).codecCost); omega)
  have hSrcTot : (elimDynRed LiftF R_ext).totalCost q ≤ 2 * (instDynRed LiftF idA idB R_ext).totalCost q + 50 * (q + 2) := by
    rw [CostedReduction.totalCost, CostedReduction.totalCost]; have hqM := Nat.mul_le_mul_left q hMax; nlinarith
  dsimp only [LiftF, R_re, f] at *; omega

@[expose] def outerDFXSTight (ℓ n q : ℕ) : ℕ :=
  330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)

theorem outerDFXSTight_le_outerDFXS (ℓ n q : ℕ) :
    outerDFXSTight ℓ n q ≤ outerDFXS ℓ n q := by
  dsimp only [outerDFXSTight, outerDFXS]; omega

@[expose] noncomputable def compileDynOuterDFRedAtXS {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (w : ℕ) (hw0 : 0 < w) (n q : ℕ)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (xS : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    OracleRAMTransducer :=
  compileFig8Adv w
    (mkSessRedParams w hw0 qc
      (nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (sessBaseExtCodeC w hw0 qc)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
        (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
        (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF)) R₀


private theorem compileDynOuterDFRedAtXS_eq_and_tSum {ℓ w n q xS : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let rc_re := nativeRC E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF
    let T := compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I w hw0 n q qc xS R₀
    T = compileRedB 35 w E EC_re R_re rc_re ∧
    T.tInit + q * T.tStep + T.tFin ≤
      35 * R_re.totalCost q + (phaseOverhead rc_re.init + q * phaseOverhead rc_re.step + phaseOverhead rc_re.fin) := by
  intro f E EC_re RL R_re cc rc_re T
  have hTeq : T = compileRedB 35 w E EC_re R_re rc_re := by
    change compileRedB 35 w E (sessBaseExtCodeC w hw0 qc) RL _ = _
    exact (compileRedB_reSampR f 35 w E _ RL _).symm.trans
      (congrArg _ (nativeRC_reSampR f E _ RL cc (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF).symm)
  refine ⟨hTeq, ?_⟩
  rw [hTeq]
  have hEq : (compileRedB 35 w E EC_re R_re rc_re).tInit + q * (compileRedB 35 w E EC_re R_re rc_re).tStep +
      (compileRedB 35 w E EC_re R_re rc_re).tFin =
      35 * (R_re.init.cost + q * R_re.handle.cost + R_re.finish.cost) +
        (phaseOverhead rc_re.init + q * phaseOverhead rc_re.step + phaseOverhead rc_re.fin) := by
    dsimp only [compileRedB, mkTransducer, phaseFuel, phaseOverhead]; ring
  rw [hEq, CostedReduction.totalCost]
  have hH : R_re.handle.cost ≤ max (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f).uCost
      (R_re.handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have hqH := Nat.mul_le_mul_left q hH; nlinarith

theorem outerDF_time_sum_le_sessPhaseTimeStd {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hTotLe :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))).totalCost q ≤
        20 * ratchetCostBudgetN q (qep + 1) + 4000 * (q + 2) ∨
      35 * (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))).totalCost q ≤ 8 * 2 ^ 40 * (q + 3) ^ 2) :
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n_red q qc R₀
    T.tInit + q * T.tStep + T.tFin ≤
      sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red := by
  intro T
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
  have ⟨_, htSum⟩ := compileDynOuterDFRedAtXS_eq_and_tSum (n := n_red) (q := q) (xS := outerDFXS ℓ n_red q)
    hw0 C K Dh encPt encT decT lam I qc R₀
  have hover := (nativeRC_phaseOverhead_sum E EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
    (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF q).trans_le (outerDF_phaseOverhead_le_ratchetCostBudgetN (qep := qep) hℓ)
  refine htSum.trans ?_; unfold sessPhaseTimeStd
  rcases hTotLe with h20 | hQuad
  · have hq2 : 140000 * (q + 2) ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by nlinarith
    nlinarith
  · nlinarith

private theorem outerDF_tight_phaseOverhead_le_700 {ℓ qep q n : ℕ} (hℓ : ℓ < 10 ^ 6) :
    (q + 2) * (outerDFTD ℓ n + outerDFTS ℓ n q) +
      outerDFXI ℓ q + q * outerDFXSTight ℓ n q + outerDFXF + (27 + 15 * q) ≤
      64836 * ratchetCostBudgetN q (qep + 1) + 700 * (q + 1) * (n + 1) := by
  have hR : 6639471968256 * (q + 1) ^ 2 ≤ 64836 * ratchetCostBudgetN q (qep + 1) := by
    unfold ratchetCostBudgetN maxForwardJumps; norm_num; nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hℓQ := Nat.mul_le_mul_right (q + 2) hℓ.le
  rcases q with _ | m
  · dsimp only [outerDFTD, outerDFTS, outerDFXI, outerDFXSTight, outerDFXF]; simp only [↓reduceIte]; nlinarith
  · dsimp only [outerDFTD, outerDFTS, outerDFXI, outerDFXSTight, outerDFXF]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hℓM := Nat.mul_le_mul_left (m + 1) hℓ.le
    nlinarith [Nat.zero_le (m * m), Nat.zero_le (m * n), Nat.zero_le m, Nat.zero_le n, Nat.zero_le ℓ]

private theorem compileRedB_nativeRC_r_progs_fuels {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (B w : ℕ)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O)
    (EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS₁ xS₂ xF : ℕ) :
    let T₁ := compileRedB B w E EC R (nativeRC E EC R cc FB HB dst xI xS₁ xF)
    let T₂ := compileRedB B w E EC R (nativeRC E EC R cc FB HB dst xI xS₂ xF)
    T₁.r = T₂.r ∧ HEq T₁.initP T₂.initP ∧ HEq T₁.handleP T₂.handleP ∧
    HEq T₁.finishP T₂.finishP ∧ T₁.tInit = T₂.tInit ∧ T₁.tFin = T₂.tFin :=
  ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩

theorem compileDynOuterDFRedAtXS_progs_fuels {ℓ w n q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (xS : ℕ)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool) :
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n q qc R₀
    let T_xS := compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I w hw0 n q qc xS R₀
    T_xS.r = T.r ∧ HEq T_xS.initP T.initP ∧ HEq T_xS.handleP T.handleP ∧
    HEq T_xS.finishP T.finishP ∧ T_xS.tInit = T.tInit ∧ T_xS.tFin = T.tFin :=
  compileRedB_nativeRC_r_progs_fuels 35 w
    (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
    (sessBaseExtCodeC w hw0 qc)
    (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
    (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS (outerDFXS ℓ n q) outerDFXF

theorem outerDF_tight_time_sum_le_sessPhaseTimeK_700 {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (h20 :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R₀))).totalCost q ≤
        20 * ratchetCostBudgetN q (qep + 1) + 4000 * (q + 2)) :
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n_red q qc R₀
    let T_tight := compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I w hw0 n_red q qc
      (outerDFXSTight ℓ n_red q) R₀
    T_tight.tStep ≤ T.tStep ∧
    T.tInit + q * T_tight.tStep + T.tFin ≤
      sessPhaseTimeK 700 ℓ q q (ratchetCostBudgetN q (qep + 1)) n_red ∧
    outerDFXI ℓ q / 1024 + q * (outerDFXSTight ℓ n_red q / 1024) + outerDFXF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) := by
  intro T T_tight
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
  have ⟨hTeq, _⟩ := compileDynOuterDFRedAtXS_eq_and_tSum (n := n_red) (q := q) (xS := outerDFXS ℓ n_red q)
    hw0 C K Dh encPt encT decT lam I qc R₀
  have ⟨hTeq_t, htSum_t⟩ := compileDynOuterDFRedAtXS_eq_and_tSum (n := n_red) (q := q) (xS := outerDFXSTight ℓ n_red q)
    hw0 C K Dh encPt encT decT lam I qc R₀
  have hPF := compileDynOuterDFRedAtXS_progs_fuels (n := n_red) (q := q) C K Dh encPt encT decT lam I hw0 qc
    (outerDFXSTight ℓ n_red q) R₀
  have htStepLe : T_tight.tStep ≤ T.tStep := by
    have hT0 : T = compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I w hw0 n_red q qc (outerDFXS ℓ n_red q) R₀ := rfl
    rw [hT0, congrArg OracleRAMTransducer.tStep hTeq_t, congrArg OracleRAMTransducer.tStep hTeq]
    dsimp only [compileRedB, mkTransducer, nativeRC, Computational.Proofs.WordRAM.Session.SpkExtCode.handlePCN, phaseFuel]
    have := outerDFXSTight_le_outerDFXS ℓ n_red q; omega
  have hover := (nativeRC_phaseOverhead_sum E EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
    (outerDFXI ℓ q) (outerDFXSTight ℓ n_red q) outerDFXF q).trans_le (outerDF_tight_phaseOverhead_le_700 (qep := qep) hℓ)
  refine ⟨htStepLe, ?_,
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left q
      (Nat.div_le_div_right (outerDFXSTight_le_outerDFXS ℓ n_red q))) _) _).trans (outerDF_wPrimExtra_sum_le hℓ)⟩
  rw [← hPF.2.2.2.2.1, ← hPF.2.2.2.2.2]; unfold sessPhaseTimeK
  have hq2 : 140000 * (q + 2) ≤ 8 * 2 ^ 40 * (q + 3) ^ 2 := by nlinarith
  nlinarith

/-! ## §3. Polymorphic `DesSerOKG`, Zero-Fuel HaltStep, & Unified 3-Phase Closer -/

private theorem outerDFTD_ge_stepTD {ℓ w n : ℕ} (hw192 : w ≤ 192) :
    fig8StepTD ℓ w n ≤ outerDFTD ℓ n := by
  dsimp only [fig8StepTD, outerDFTD, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8]
  omega

private theorem outerDFTS_ge_142 (ℓ n q : ℕ) : 142 ≤ outerDFTS ℓ n q := by
  dsimp only [outerDFTS]; split_ifs <;> omega

private theorem outerHB_ge_513 (ℓ n : ℕ) : 513 ≤ outerHB ℓ n := by
  dsimp only [outerHB, outerFB]; omega

private theorem outerHB_ge_qMax (ℓ n : ℕ) : sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  dsimp only [outerHB, outerFB, sessQueryMaxF8,
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8]; omega

private theorem dynFig8SmDFCodecCode_initDesSpec {ℓ w tD tS : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) (htD : w + 2 ^ 25 ≤ tD) :
    Fig8InitDesSpec ℓ Pt w hw0 (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS)
      (dynInTy .unit) :=
  let h := fig8InitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0 hw64 hPt htD
  ⟨h.desOKT, h.enc_len_le⟩

private theorem fig8DFG_domain_encode_inj {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) {gq t : (Fig8DFG Pt ℓ).Domain}
    (heq : BitCodec.encode t = BitCodec.encode gq) : gq = t := by
  have hL := lawful_fig8DFG_domain Pt ℓ hLaw
  have h1 := hL gq []; have h2 := hL t []
  rw [List.append_nil] at h1 h2; rw [heq, h1] at h2
  exact congrArg Prod.fst (Option.some.inj h2)

private theorem mkTransducer_progs_eq_s4 {i₁ h₁ f₁ i₂ h₂ f₂ : RAMProgram numRegs}
    {ti₁ ts₁ tf₁ ti₂ ts₂ tf₂ : ℕ}
    (h : mkTransducer i₁ h₁ f₁ ti₁ ts₁ tf₁ = mkTransducer i₂ h₂ f₂ ti₂ ts₂ tf₂) :
    i₁ = i₂ ∧ h₁ = h₂ ∧ f₁ = f₂ := by
  injection h with _ hi hh hf
  exact ⟨hi, hh, hf⟩


private theorem outerDFSlice_haltStep_zero {ℓ w n tD tS FB HB dst xI xS xF Δ B bankSize : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (_hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q' : W.Domain, W.Range q')]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hBij : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (cc : CodecCode (atomicSig ℓ Pt))
    (hccEq : cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool = phaseDesCode (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) .bool trivial ∧
      cc.desLen .bool = phaseDesLen (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) .bool trivial ∧
      cc.des (fig8SmCodecDF ℓ Pt).Q = fig8SmDFQDesCode (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) ∧
      cc.desLen (fig8SmCodecDF ℓ Pt).Q = fig8SmDFQDesLen (ℓ := ℓ) (Pt := Pt) w (pos_of_ramWordWindow hWin) ∧
      cc.ser = fig8SmSer (ℓ := ℓ) (Pt := Pt) w ∧ cc.serLen = fig8SmSerLen (ℓ := ℓ) (Pt := Pt) w)
    (hrIn : Fig8InitDesSpec ℓ Pt w (pos_of_ramWordWindow hWin) cc (dynInTy .unit))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop)
    (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (hHB512 : 513 ≤ HB)
    (hB : Hmax HB Δ 0 + tS ≤ B) (hBank : B ≤ bankSize) (hWH : Fits w (Hmax HB Δ 0 + tS))
    {ιC : Type} {W_chal : OracleSpec ιC}
    [BitCodec W_chal.Domain] [BitCodec (Σ q' : W_chal.Domain, W_chal.Range q')] :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hBij
    letI := BR.domCodec; letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC := sessBaseExtCodeC w hw0 qc; let EC_re := reSampEC f EC
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL; let rc := nativeRC E EC RL cc FB HB dst xI xS xF
    let p_red := mkSessRedParams w hw0 qc rc
    ∀ (Ans : AnsPred J_re) (e : WireIso (wireSpec J_re) W_chal) (ansW : W_chal.Domain → ℕ),
      ShortAnsNonemptyAt W_chal ansW →
      ExtOKCHaltOn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ))
        (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) (I := I) g = true) w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re →
      LayoutOK FB HB dst (compReq E EC_re R_re.init) → LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
      tD + (35 * R_re.init.cost + xI) ≤ Δ → tD + (35 * R_re.finish.cost + xF) ≤ Δ →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI) (_ : XI (.cons x .nil) ≤ xI)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ 0 → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF),
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k s b, k ≤ 0 → Reach k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      ∀ {tInit tHandle tFinish qInit qHandle qFinish : ℕ}
        {PostInit : List Bool → R_re.σ.denote → Prop}
        {PostStep : List Bool → List Bool → R_re.σ.denote → R_re.σ.denote → Prop}
        {PostFin : List Bool → R_re.σ.denote → List Bool → Prop},
      RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none (compileFig8Adv w p_red R₀).initP tInit qInit ansW
        (fun out snap => ∃ s, PostInit out s ∧ (InvN w (aEnc ℓ Pt) HB Δ 0 R_re.σ 0 snap s ∧ Reach 0 s))
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) →
      (∀ {k : ℕ} (_ : k ≤ 0) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_ : InvN w (aEnc ℓ Pt) HB Δ 0 R_re.σ k snap s ∧ Reach k s)
          {bs : List Bool} (_ : ∃ b : Bool, bs = BitCodec.encode b),
        RAMPhaseRawHaltsAt (r := numRegs) W_chal w RAMMacros.none (compileFig8Adv w p_red R₀).finishP tFinish
          qFinish ansW (fun out _ => PostFin bs s out) snap bs) →
      let InvT := fun k snap s => (InvN w (aEnc ℓ Pt) HB Δ 0 R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B
      RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).initP tInit qInit bankSize ansW
        (fun s => ∀ a ∈ s, a < bankSize) (fun out snap => ∃ s, PostInit out s ∧ InvT 0 snap s)
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
      (∀ {k : ℕ} (_ : k < 0) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_ : InvT (k + 1) snap s) {bs : List Bool}
          (_ : ∃ t : (Fig8DFG Pt ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t),
        RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).handleP tHandle qHandle bankSize
          ansW (fun s => ∀ a ∈ s, a < bankSize) (fun out snap' => ∃ s', PostStep bs out s s' ∧ InvT k snap' s') snap bs) ∧
      (∀ {k : ℕ} (_ : k ≤ 0) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_ : InvT k snap s) {bs : List Bool} (_ : ∃ b : Bool, bs = BitCodec.encode b),
        RAMPhaseHaltsStepAt (r := numRegs) W_chal w (compileFig8Adv w p_red R₀).finishP tFinish qFinish bankSize
          ansW (fun s => ∀ a ∈ s, a < bankSize) (fun out _ => PostFin bs s out) snap bs) := by
  intro hw0 f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC EC_re RL R_re rc p_red Ans e ansW hNE hEC hLI hLF hΔI hΔF
    Reach XI hXI hXI_le XF hXF hXF_le hFitsI hFitsF tInit tHandle tFinish qInit qHandle qFinish
    PostInit PostStep PostFin hInitH hFinH InvT
  obtain ⟨htDEq, htSEq, hdesB, hdesLenB, _, _, hserEq, hserLenEq⟩ := hccEq
  have hTeq : compileFig8Adv w p_red R₀ = compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF) := by
    change compileRedB 35 w E EC RL rc = _
    exact (compileRedB_reSampR f 35 w E EC RL rc).symm.trans (congrArg _ (nativeRC_reSampR f E EC RL cc FB HB dst xI xS xF).symm)
  have ⟨hInitEq, _, hFinEq⟩ :
      @Eq (RAMProgram numRegs) (compileFig8Adv w p_red R₀).initP (compileRedB 35 w E EC_re R_re _).initP ∧
      @Eq (RAMProgram numRegs) (compileFig8Adv w p_red R₀).handleP (compileRedB 35 w E EC_re R_re _).handleP ∧
      @Eq (RAMProgram numRegs) (compileFig8Adv w p_red R₀).finishP (compileRedB 35 w E EC_re R_re _).finishP :=
    mkTransducer_progs_eq_s4 hTeq
  let P_wire := ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)
  have hROps0 := reSamp_liftFig8_redOps f hOps; have hQFlat := reSamp_liftFig8_queriesIn_flat f R₀
  have hSubOp : ∀ o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op,
      sessPureOpB o → sessLiftOpPred (fun p => Computational.Proofs.WordRAM.Compile.CompMFTable.compMFOpB p = true) o := by
    rintro ((((p | _) | _) | _) | _) ho; exact ho; all_goals exact ho.elim
  have hGenI := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXI (compOps_mono_34 hSubOp _ hROps0.1) hQFlat.init
  have hGenF := compileComp_sessPureExtCode_ok35HT P_wire hWin EC_re hEC hXF (compOps_mono_34 hSubOp _ hROps0.2.2) hQFlat.finish
  have htD_ge : w + 2200 ≤ tD := by dsimp only [fig8StepTD] at htD; omega
  have hWH' : Fits w (Hmax HB Δ 0 + cc.tS) := htSEq ▸ hWH; have hB' : Hmax HB Δ 0 + cc.tS ≤ B := htSEq ▸ hB
  have hdstB : FB + dst < B := by unfold Hmax at hB; have := hLI.2.2; omega
  refine nativeRC_phases_haltStep_of_raw_halts W_chal hw0 hNE hBank hInitH ?_
    (fun {k} hk => (Nat.not_lt_zero k hk).elim) (fun {k} hk => (Nat.not_lt_zero k hk).elim) hFinH ?_
  · rw [hInitEq]
    have hInI : InOK w HB (BitCodec.encode x) := inOK_of_len_le_34 hw0 (hrIn.enc_len_le x)
      (lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)) hHB512
    have hDesI := hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none
      (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).init R_re.init) 1 HB
      (blockAt_initN_des w E EC_re R_re cc FB HB dst xI xS xF)
    have hlI := hGenI.1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)
    have hblkSI := hserEq ▸ blockAt_initN_ser w E EC_re R_re cc FB HB dst xI xS xF hlI
    have hSerI := fun hb => hserLenEq ▸ fig8SmSer_unit_serNatOKPT (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re)
      (M := RAMMacros.none) (HB := hb) (Hmax := Hmax HB Δ 0) (tS := cc.tS) (P := fun _ => True)
      (Extra := fun _ => True) hw0 (by rw [htSEq]; omega) hblkSI
    have hDSI := desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc FB HB
      dst xI xS xF Δ 0 (35 * R_re.init.cost + xI) hlI (fun bs v => bs = BitCodec.encode v)
      (fun _ => ()) (fun bs u => bs = BitCodec.encode u) hWH' hLI (htDEq ▸ hΔI) hDesI.1
      (hSerI HB).toSerNatOKP (fun _ _ _ => rfl) (BitCodec.encode x) x hInI rfl
    exact fun _ _ => nativeRC_init_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ 0 hB' hWH' hLI
      (htDEq ▸ hΔI) hDSI hInI rfl hDesI (fun _ _ => trivial) (hSerI 0) hXI_le hGenI hFitsI tInit hdstB
  · rintro k hk snap s ⟨hinv, hR⟩ htch _ ⟨b, rfl⟩; rw [hFinEq]
    have hInF : InOK w HB (BitCodec.encode b) :=
      inOK_of_len_le_34 (n := 1) hw0 (by rw [encode_bool_length]) (fits_one hw0) (by omega)
    have hDesF := hdesLenB.symm ▸ phaseDesCode_bool_desOKT (spec := wireSpec J_re) hw0 hPt
      RAMMacros.none (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
      0 HB cc.tD (by rw [htDEq]; omega) (hdesB ▸ blockAt_finN_des w E EC_re R_re cc FB HB dst xI xS xF)
    have hlF := hGenF.1 [0, 1] dst (cc.desLen .bool + 5)
    have hblkSF := hserEq ▸ blockAt_finN_ser w E EC_re R_re cc FB HB dst xI xS xF hlF
    have hSerF := fun hb => hserLenEq ▸ fig8SmSer_bool_serNatOKPT (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re)
      (M := RAMMacros.none) (HB := hb) (Hmax := Hmax HB Δ 0) (tS := cc.tS) (P := fun _ => True)
      (Extra := fun _ => True) hw0 (htSEq ▸ htS_min) hblkSF
    have hDSF := desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ 0 (35 * R_re.finish.cost + xF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH' hLF (htDEq ▸ hΔF) hDesF.1 k hk snap s hinv
      (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) (hSerF HB).toSerNatOKP
      (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)
    exact fun _ _ => nativeRC_finish_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ 0 hB' hWH' hLF
      (htDEq ▸ hΔF) hk ⟨hinv, htch⟩ hDSF hInF rfl hDesF (fun _ _ => trivial) (hSerF 0)
      (hXF_le k s b hk hR) hGenF (hFitsF k s b hk hR) tFinish hdstB

attribute [local irreducible]
  Computational.Proofs.WordRAM.Native.SessLayPt.sLayPtDesCode
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.sLayPtDesCodeCap
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmDFQDesCode
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.fig8SmRSerCode
  Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs.phaseDesCode
  Computational.Proofs.WordRAM.Session.FsPhaseCodec.phaseDesCode
  Computational.Proofs.WordRAM.Compile.QueryGN.codeQueryN
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.codeQueryNPost
  sessPureExtCode

private theorem outerDF_desSerOKG_3phases {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hBij : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool) (xS : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hBij
    letI := BR.domCodec
    letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT R₀))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let AnsJ : AnsPred J_re := Ans
    RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) AnsJ E EC_re R_re →
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_in : (Fig8DFG Pt ℓ).Domain → Prop),
      (∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
        (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n) →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.init) →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.handle) →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.finish) →
      outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q →
      outerDFTD ℓ n + (35 * R_re.handle.cost + xS) ≤ outerDFDelta ℓ n q →
      outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB AnsJ E EC_re R_re.init XI)
        (XS : Env [R_re.σ, (fig8SmCodecDF ℓ Pt).Q] → ℕ) (_ : CompXB AnsJ E EC_re R_re.handle XS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB AnsJ E EC_re R_re.finish XF),
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re AnsJ
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc t) .nil))),
        Fig8DFRMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) →
      Fig8LikeDesSer3Prop (q := q) (fig8SmCodecDF ℓ Pt) (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits
        hWin C K Dh encPt encT decT lam hBij qc AnsJ R₀ cc
        (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF
        (outerDFDelta ℓ n q) x Q_in Reach := by
  intro hw0 f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re R_re cc AnsJ hGen x Q_in hQin hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI XS hXS XF hXF hOutM2
  have hPt := (ptBitsOf_spec hPtF).2; have hQMaxFit := fig8_hQMaxFit hWin hℓ hW
  have htD_ge := outerDFTD_ge_stepTD (ℓ := ℓ) (n := n) hWin.2
  let tD := outerDFTD ℓ n; let tS := outerDFTS ℓ n q; let FB := outerFB ℓ n
  let HB := outerHB ℓ n; let dst := outerDst; let xI := outerDFXI ℓ q
  let xF := outerDFXF; let Δ := outerDFDelta ℓ n q
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  obtain ⟨hcc1, hcc2, hcc3, hcc4, _, _, hcc7, hcc8⟩ :=
    dynFig8SmDFCodecCode_ccEq (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS) hw0
  have hrIn := dynFig8SmDFCodecCode_initDesSpec (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS)
    hw0 hWin.1 hPt (by have := hWin.2; dsimp only [tD, outerDFTD]; omega)
  exact fig8Like_desSerOKG_3phases (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
    hWin hPtF hℓ hW hBij qc Ans R₀ cc tD tS FB HB dst xI xS xF Δ
    ⟨hcc1, hcc2, hcc3, hcc4, hcc7, hcc8⟩ hrIn (outerDF_hWidth hWin hℓ hW)
    (by change w + 72 ≤ tD; dsimp only [fig8StepTD] at htD_ge; omega)
    (outerDFTS_ge_142 ℓ n q) (outerHB_ge_513 ℓ n)
    ((Nat.add_le_add_left (by decide : 1 ≤ 4) _).trans (outerHB_ge_qMax ℓ n))
    hGen x Q_in hQin
    (fig8SmDFCodecCode_step_desOKT65 (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      (compilePhase w E EC_re rc_re.step R_re.handle) 0 HB cc.tD cc.tS Q_in
      (fun t' ht' => let ⟨hnf', hl'⟩ := hQin t' ht'; ⟨hnf', fits_mono hl' hQMaxFit, by
        change 67 * (BitCodec.encode t').length + w + 2124 ≤ tD
        dsimp only [fig8StepTD, sessQueryMaxF8, Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxF8] at htD_ge hl'
        have := Nat.mul_le_mul_left 67 hl'; omega⟩)
      (by change 3 ≤ tD; dsimp only [fig8StepTD] at htD_ge; omega)
      (blockAt_stepN_des w E EC_re R_re cc FB HB dst xI xS xF)).1
    (fun k hk t =>
      have hlS := (hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5)
      (fig8SmRSerCode_serNatOKPT_outBound (ℓ := ℓ) (Pt := Pt) (spec := wireSpec J_re)
        (M := RAMMacros.none) (HB := HB) (Hmax := Hmax HB Δ q) (tS := cc.tS)
        (P := fun r => Fig8DFRMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
        (Extra := fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem
          (fig8SmCodecDF ℓ Pt).Q ((fig8SmCodecDF ℓ Pt).qenc t) (c.data.mem (FB + 1)))
        hw0 (fun _ h => h.2)
        (dfStepTS_le_outerDFTS (n := n) hWin.2 hℓ (Nat.lt_of_le_of_lt (Nat.zero_le k) hk))
        (blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS)).toSerNatOKP)
    hLI hLS hLF hΔI hΔS hΔF Reach XI hXI XS hXS XF hXF hOutM2

/-- Unified 3-phase closer over abstract challenger `W` covering both unclamped (`CkaG` / `PrngG`)
and clamped (`FsG` / `Fig8DFG`) modes via `hMode`. -/
private theorem dynOuterDF_phases_core {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    [OracleRangeCodec W]
    (hSplit : ∀ (gq : W.Domain) (a : W.Range gq),
      BitCodec.encode (⟨gq, a⟩ : Σ q', W.Range q') =
        BitCodec.encode gq ++ (OracleRangeCodec.codec (G := W) gq).encode a)
    (hDflt : ∀ gq : W.Domain, ∃ a : W.Range gq,
      ((OracleRangeCodec.codec (G := W) gq).encode a).length ≤ 1)
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I_chal : Iface (atomicSig ℓ Pt) (unifSpec + W)} (wb : WireBij W I_chal)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal))
    (hqcXQ : ∃ chalQC, qc = mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) wb w
      (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalQC)
    (capChal : (g₀ : I_chal.Tag) → (I_chal.dom g₀).denote → (I_chal.cod g₀).denote → Prop)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I_chal)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool) (xS : ℕ)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8DFG Pt ℓ).Domain → ℕ} {ansG_out : W.Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I_chal) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I_chal w hw0 wb
    letI := BR.domCodec; letI := BR.pairCodec
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I_chal (fig8ToSessOps K decT R₀)
    let R_re := reSampR f RL
    let T := compileDynOuterDFRedAtXS C K Dh encPt encT decT lam I_chal w hw0 n q qc xS R₀
    let A₀ : AnsPred J_re := sessAnsPred_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ) capChal
    ∀ (Ans : AnsPred J_re),
      (∀ g₀ x' y', ShortAnsAt (wireSpec J_re) (ansBudgetSum bPrim ansG_out ∘ (WireIso.ofBij BR).toQ)
        ⟨.inr (.inr g₀), x'⟩ y' → capChal g₀ x' y') →
      (A₀ = Ans ⊕'
        (Σ' (clFn : (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote),
          (∀ g x' y', A₀ g x' y' → Ans g x' (clFn g x' y')) ∧
          (∀ g x' y', isNonChalTag g → (A₀ g x' y' ↔ Ans g x' y')) ∧
          (∀ g x' y', isNonChalTag g → clFn g x' y' = y') ∧
          QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            w RAMMacros.none (aEnc ℓ Pt) Ans 35
            (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc) ∧
          QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            A₀ clFn w (aEnc ℓ Pt) Ans 35
            (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc) ∧
          RedLoopQueriesIn isNonChalTag R_re)) →
      RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re →
      (∀ (P_can : ∀ q : (wireSpec J_re).Domain, (wireSpec J_re).Range q → Prop)
         (Q_dom' : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK' : ℕ → List Bool → Prop),
        (∀ (g : J_re.Tag) x', Q_dom' g x' →
          qBufOK' (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
            (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
        QueryCodeCanonOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          P_can Q_dom' qBufOK' w (aEnc ℓ Pt) Ans 35
          (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (I := I_chal) g = true) (reSampQC f qc)) →
      (∀ (P_ht : ∀ q : (wireSpec J_re).Domain, (wireSpec J_re).Range q → Prop),
        (∀ g x' y' o, sessOpOfBaseTag g = some o → P_ht ⟨g, x'⟩ y' →
          sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) wb (sessOpAnsCap ℓ o) g x' y') →
        (∀ g₀ x' y', P_ht ⟨.inr (.inr g₀), x'⟩ y' → capChal g₀ x' y') →
        ExtOKCHaltOn P_ht
          (fun g => sessFlatTag (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (I := I_chal) g = true)
          w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re) →
      Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
        (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
        (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
        hWin C K Dh encPt encT decT lam wb qc Ans R₀
        T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
        (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF
        (outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q)
        (outerDFTD ℓ n + (35 * R_re.handle.cost + xS) ≤ outerDFDelta ℓ n q)
        (outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q)
        bPrim ansG_in ansG_out := by
  intro hw0 f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re RL R_re T A₀ Ans hChalPA hMode hGen hqcCanFn hEC_htFn
  have hPt := (ptBitsOf_spec hPtF).2
  let tD := outerDFTD ℓ n; let tS := outerDFTS ℓ n q; let FB := outerFB ℓ n
  let HB := outerHB ℓ n; let dst := outerDst; let xI := outerDFXI ℓ q
  let xF := outerDFXF; let Δ := outerDFDelta ℓ n q; let B_ceil := Hmax HB Δ q + tS
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
  let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
  have ⟨hTeq, _⟩ := compileDynOuterDFRedAtXS_eq_and_tSum (n := n) (q := q) (xS := xS) hw0
    C K Dh encPt encT decT lam I_chal qc R₀
  have hProgs : @Eq (RAMProgram numRegs) T.initP (compileRedB 35 w E EC_re R_re rc_re).initP ∧
      @Eq (RAMProgram numRegs) T.handleP (compileRedB 35 w E EC_re R_re rc_re).handleP ∧
      @Eq (RAMProgram numRegs) T.finishP (compileRedB 35 w E EC_re R_re rc_re).finishP :=
    mkTransducer_progs_eq_s4 hTeq
  have htInitEq : T.tInit = rc_re.init.tPre + (35 * R_re.init.cost + xI) + rc_re.init.tSuf + 1 := by
    dsimp only [T]; rw [hTeq]; rfl
  have htStepEq : T.tStep = rc_re.step.tPre + (35 * R_re.handle.cost + xS) + rc_re.step.tSuf + 1 := by
    dsimp only [T]; rw [hTeq]; rfl
  have htFinEq : T.tFin = rc_re.fin.tPre + (35 * R_re.finish.cost + xF) + rc_re.fin.tSuf + 1 := by
    dsimp only [T]; rw [hTeq]; rfl
  have hQMaxFit := fig8_hQMaxFit hWin hℓ hW; have hWH := outerDF_hWidth hWin hℓ hW
  have hBank := outerDFBankCeiling_le_bankSz hWin hℓ hW
  have htD_ge := outerDFTD_ge_stepTD (ℓ := ℓ) (n := n) hWin.2; have htS_min := outerDFTS_ge_142 ℓ n q
  have hrIn := dynFig8SmDFCodecCode_initDesSpec (ℓ := ℓ) (Pt := Pt) (tD := tD) (tS := tS)
    hw0 hWin.1 hPt (by have := hWin.2; dsimp only [tD, outerDFTD]; omega)
  refine dynFig8Like_phases_core (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
    (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
    (fig8DFG_domain_encode_inj hLaw)
    (fun t r outBits hout hm hbnd => (outerDFRMatch_pair_encode_and_len hLaw t r outBits hout hm hbnd).2)
    hSplit hDflt hWin C K Dh encPt encT decT lam wb qc hqcXQ capChal R₀ hOps cc tD tS FB HB dst
    xI xS xF Δ _ _ _ T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
    hbPrim_ne hbPrim_le hansG_lo hProgs htInitEq htStepEq htFinEq
    (fun h1 h2 h3 => ⟨h1, h2, h3⟩) Ans hChalPA hMode hGen hqcCanFn hEC_htFn
    (fun x Q_in hQin hLI hLS hLF hΔI hΔS hΔF Reach XI hXI XS hXS XF hXF hOutM2 =>
      outerDF_desSerOKG_3phases hWin hPtF hℓ hW wb qc Ans R₀ xS hGen x Q_in hQin
        hLI hLS hLF hΔI hΔS hΔF Reach XI hXI XS hXS XF hXF hOutM2)
    (fun x Q_in hQin hNE hEC_ht hLI hLS hLF hΔI hΔS hΔF Reach XI hXI hXI_le XS hXS hXS_le
        XF hXF hXF_le hOutM2 hFitsI hFitsS hFitsF {qI qS qF PostStep} hRawI hRawS hRawF => by
      by_cases hq0 : q = 0
      · subst hq0
        exact outerDFSlice_haltStep_zero hWin hLaw hPt wb qc cc (dynFig8SmDFCodecCode_ccEq hw0) hrIn
          R₀ hOps x Q_in htD_ge htS_min (outerHB_ge_513 ℓ n) le_rfl hBank hWH Ans (WireIso.ofBij BR)
          (ansBudgetSum bPrim ansG_out) hNE hEC_ht hLI hLF hΔI hΔF Reach XI hXI hXI_le XF hXF hXF_le
          hFitsI hFitsF hRawI hRawF
      · exact outerDFSlice_phases_haltStep_of_ext (ℓ := ℓ) (w := w) (n := n) (qep := q) (q := q)
          (tD := tD) (tS := tS) (FB := FB) (HB := HB) (dst := dst) (xI := xI) (xS := xS) (xF := xF)
          (Δ := Δ) (B := B_ceil) (bankSize := bankSz w) hWin hLaw hPt wb cc
          (dynFig8SmDFCodecCode_ccEq hw0) hrIn qc R₀ hOps x Q_in hQin hQMaxFit htD_ge htS_min
          (dfStepTS_le_outerDFTS hWin.2 hℓ (Nat.pos_of_ne_zero hq0)) (outerHB_ge_513 ℓ n)
          (outerHB_ge_qMax ℓ n) le_rfl hBank hWH Ans (WireIso.ofBij BR)
          (ansBudgetSum bPrim ansG_out) hNE hEC_ht hLI hLS hLF hΔI hΔS hΔF Reach
          XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM2 hFitsI hFitsS hFitsF hRawI hRawS hRawF)

theorem dynOuterDF_cka_phases_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (ckaTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8DFG Pt ℓ).Domain → ℕ} {ansG_out : (CkaG Pt).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0 n q qc R₀
    Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
      (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin C K Dh encPt encT decT lam (ckaWireBij ℓ Pt) qc
      (ckaChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) R₀
      T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      (outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q)
      (outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q)
      (outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q)
      bPrim ansG_in ansG_out := by
  have hPt := (ptBitsOf_spec hPtF).2
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans (ptBitsOf_spec hPtF).1
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ); have hcapChal := fits_ckaPrngAnsCap hWin.1
  let hw0 := pos_of_ramWordWindow hWin
  exact dynOuterDF_phases_core ckaG_sigma_split
    (fun gq => by rcases gq with (((_ | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap) ⟨_, rfl⟩ _
    R₀ (outerDFXS ℓ n q) hOps hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo
    (ckaChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (fun g₀ x' y' _ => ((ckaWireBij ℓ Pt).back_fwd g₀ x' y') ▸
      cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' ((ckaWireBij ℓ Pt).ansFwd g₀ x' y'))
    (PSum.inl rfl)
    (fig8RedGenOK1_cka_opCap hWin.1 hWin.2 hcapOp hcapChal hLaw hPt R₀ hOps)
    (fun P_can Q_dom' qBufOK' hq => ckaSessQueryCode_opCap_canonOn (B := 35) hw0 hcapOp hcapChal hLaw hPt P_can Q_dom' qBufOK' hq)
    (fun P_ht h1 h2 => ckaSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapChal hLaw hPt RAMMacros.none _ P_ht h1 h2)

theorem dynOuterDF_prng_phases_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8DFG Pt ℓ).Domain → ℕ} {ansG_out : (PrngG Pt).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R₀))
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0 n q qc R₀
    Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
      (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin C K Dh encPt encT decT lam (prngWireBij ℓ Pt) qc
      (prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap) R₀
      T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      (outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q)
      (outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q)
      (outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q)
      bPrim ansG_in ansG_out := by
  have hPt := (ptBitsOf_spec hPtF).2; have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapChal := fits_ckaPrngAnsCap hWin.1; let hw0 := pos_of_ramWordWindow hWin
  exact dynOuterDF_phases_core prngG_sigma_split
    (fun gq => by rcases gq with ((_ | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (prngWireBij ℓ Pt)
    (prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap) ⟨_, rfl⟩ _
    R₀ (outerDFXS ℓ n q) hOps hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo
    (prngChalAnsA_opCap (sessOpAnsCap ℓ) ckaPrngAnsCap)
    (fun g₀ x' y' _ => ((prngWireBij ℓ Pt).back_fwd g₀ x' y') ▸
      prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' ((prngWireBij ℓ Pt).ansFwd g₀ x' y'))
    (PSum.inl rfl)
    (fig8RedGenOK1_prng_opCap hWin.1 hWin.2 hcapOp hcapChal hLaw hPt R₀ hOps)
    (fun P_can Q_dom' qBufOK' hq => prngSessQueryCode_opCap_canonOn (B := 35) hw0 hcapOp hcapChal hLaw hPt P_can Q_dom' qBufOK' hq)
    (fun P_ht h1 h2 => prngSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapChal hLaw hPt RAMMacros.none _ P_ht h1 h2)

theorem dynOuterDF_fs_phases_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8DFG Pt ℓ).Domain → ℕ} {ansG_out : (FsG Pt ℓ).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq)
    (hansG_hi : ∀ g₀ x', ansG_out ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x') ≤ fsAnsCap ℓ q n g₀) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R₀))
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 n q qc R₀
    RedLoopQueriesIn isNonChalTag R_re →
    Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
      (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt) qc
      (fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat) R₀
      T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      (outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q)
      (outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q)
      (outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q)
      bPrim ansG_in ansG_out := by
  dsimp only; intro hNoChal
  have hPt := (ptBitsOf_spec hPtF).2; have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fsAnsCap hWin hℓ hq32 hW; have hcapNat := fits_fsCapNat hWin
  let hw0 := pos_of_ramWordWindow hWin
  let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
    w hw0 (fsaeadHeaderWireBij ℓ Pt)
  have hqcCC := fsSessQueryCode_opCap_canonClamp (ℓ := ℓ) (Pt := Pt) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  exact dynOuterDF_phases_core fsG_sigma_split
    (fun gq => by rcases gq with ((((_ | _) | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt)
    (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    ⟨_, rfl⟩
    (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt) (fsAnsCap ℓ q n g₀) (.inr (.inr g₀)) x y)
    R₀ (outerDFXS ℓ n q) hOps hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo
    (fsChalAnsA_opCap w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    (fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA hw0 fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt)
      (WireIso.ofBij BR) (ansBudgetSum bPrim ansG_out) (.inr (.inr g₀)) (fsAnsCap ℓ q n g₀) (hansG_hi g₀) x' y' hS)
    (PSum.inr ⟨fsClampFn hw0 fsCapNat, fsAnsA₀_to_A_clamp hw0 hcapTag hcapNat,
      fsAnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fsAnsCap ℓ q n), fsClampFn_eq_on_nonChal hw0,
      fsSessQueryCode_opCap_okOn (ℓ := ℓ) (Pt := Pt) (B := 35) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none,
      hqcCC.1, hNoChal⟩)
    (fig8RedGenOK1_fs_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R₀ hOps) hqcCC.2
    (fun P_ht h1 h2 => fsSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none _ P_ht h1 h2)

theorem dynOuterDF_df_phases_closed_at_xS {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool) (xS : ℕ)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R₀)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (Fig8DFG Pt ℓ).Domain → ℕ} {ansG_out : (Fig8DFG Pt ℓ).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq)
    (hansG_hi : ∀ g₀ x', ansG_out ((fig8SmDFWireBij ℓ Pt).toQ g₀ x') ≤ fig8DFAnsCap ℓ q n g₀) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt) (fig8ToSessOps K decT R₀))
    let T := compileDynOuterDFRedAtXS C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n q qc xS R₀
    RedLoopQueriesIn isNonChalTag R_re →
    Fig8LikePhasesClosedProp (ℓ := ℓ) (w := w) (n := n) (q := q)
      (fig8SmCodecDF ℓ Pt) Fig8DFRMatch
      (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits (Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q)
      hWin C K Dh encPt encT decT lam (fig8SmDFWireBij ℓ Pt) qc
      (dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat) R₀
      T.initP T.handleP T.finishP T.tInit T.tStep T.tFin
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) xS outerDFXF
      (outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q)
      (outerDFTD ℓ n + (35 * R_re.handle.cost + xS) ≤ outerDFDelta ℓ n q)
      (outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q)
      bPrim ansG_in ansG_out := by
  dsimp only; intro hNoChal
  have hPt := (ptBitsOf_spec hPtF).2; have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fig8DFAnsCap hWin hℓ hq32 hW; have hcapNat := fits_fig8CapNat hWin
  let hw0 := pos_of_ramWordWindow hWin
  let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
    w hw0 (fig8SmDFWireBij ℓ Pt)
  have hqcCC := dfSessQueryCode_opCap_canonClamp (ℓ := ℓ) (Pt := Pt) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  exact dynOuterDF_phases_core fig8DFG_sigma_split
    (fun gq => by rcases gq with ((((_ | _) | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
    hWin hLaw hPtF hℓ hW C K Dh encPt encT decT lam (fig8SmDFWireBij ℓ Pt)
    (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    ⟨_, rfl⟩
    (fun g₀ x y => sessWireAnsA (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (fig8SmDFWireBij ℓ Pt) (fig8DFAnsCap ℓ q n g₀) (.inr (.inr g₀)) x y)
    R₀ xS hOps hbPrim_ne hbPrim_le (ansG_in := ansG_in) hansG_lo
    (dfChalAnsA_opCap w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat)
    (fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA hw0 fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt)
      (WireIso.ofBij BR) (ansBudgetSum bPrim ansG_out) (.inr (.inr g₀)) (fig8DFAnsCap ℓ q n g₀) (hansG_hi g₀) x' y' hS)
    (PSum.inr ⟨dfClampFn hw0 fig8CapNat, dfAnsA₀_to_A_clamp hw0 hcapTag hcapNat,
      dfAnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n), dfClampFn_eq_on_nonChal hw0,
      dfSessQueryCode_opCap_okOn (ℓ := ℓ) (Pt := Pt) (B := 35) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none,
      hqcCC.1, hNoChal⟩)
    (fig8RedGenOK1_df_opCap hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R₀ hOps) hqcCC.2
    (fun P_ht h1 h2 => dfSessExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none _ P_ht h1 h2)

/-! ## §4. Semantic `hQOutSem` Closers (`PrngG` & Clamped `FsG`) -/

theorem unclamped_prng_hQOutSem {ℓ w n_red q qOut : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (_hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_out : (PrngG Pt).Domain → ℕ}
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (prngTargetIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hHoles : ∀ (idA idB : IdentityKey),
      let hw0 := pos_of_ramWordWindow hWin
      let qc := prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
      let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
        w hw0 (prngWireBij ℓ Pt)
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
        (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red)
        (outerDFTS ℓ n_red q)
      let rc_re := nativeRC E EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF
      let Ans : AnsPred J_re := prngChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) ckaPrngAnsCap
      ∃ (Inv_rel : ℕ → RAMSnapshot numRegs → R_re.σ.denote → Prop)
        (Reach_dyn : ℕ → R_re.σ.denote → Prop),
        @RedHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n_red) E EC_re R_re rc_re
          ((advWire ℓ Pt (PrngG Pt) (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Inv_rel Reach_dyn ((idA, idB), ()) q)
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP (R_dyn.eval (fun _ => X) ((idA, idB), ()))
        (fun qy => qy.isRight = true) qOut) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := prngSessQueryCode_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) ckaPrngAnsCap
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
      n_red q qc R_dyn
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : Unit → OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool),
      (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
      (∀ a, AllGameQueriesWhere (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red) (A a)) →
      ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := PrngG Pt) ansG_out)
            (simulateQ (simPrimAdv primImpl (PrngG Pt))
              (T.evalKernel w RAMMacros.none
                (advWire ℓ Pt (PrngG Pt) (gameOf (Fig8DFG Pt ℓ)) dIn ()) A x q)))
          (fun qy => qy.isRight = true) qOut := by
  intro hw0 qc T
  let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red)
    (outerDFTS ℓ n_red q)
  refine unclamped_sess_hQOutSem hWin hPtF C K Dh encPt encT decT lam (prngWireBij ℓ Pt)
    (prngTarget_fwdU ℓ Pt) qc _ (fun g₀ x' v => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' v)
    hPrim R_dyn cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst (outerDFXI ℓ q)
    (outerDFXS ℓ n_red q) outerDFXF (outerDFQinOf Pt ℓ w n_red) (sessQueryMaxF8 ℓ n_red)
    (sessFig8DFQPred ℓ n_red) (fun _ ht => sessFig8DFQPred_to_outerDFQinOf hWin ht) T ?_ hHoles
    (fun idA idB X hX => by rw [Fig8Compile.fig8ToSessOps_eval]; exact hEvalQOut idA idB X hX)
  change compileRedB 35 w _ _ _ _ = _
  exact (compileRedB_reSampR f 35 w _ _ _ _).symm.trans
    (congrArg _ (nativeRC_reSampR f _ _ _ _ _ _ _ _ _ _).symm)

theorem clamped_fs_hQOutSem {ℓ w n_red qep q qOut : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp}
    (hPrim : primImpl = (SessPrimArgs.mk C K Dh encPt encT decT lam).impl)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_out : (FsG Pt ℓ).Domain → ℕ}
    (hansG_hi : ∀ g₀ x', ansG_out ((fsaeadHeaderWireBij ℓ Pt).toQ g₀ x') ≤ fsAnsCap ℓ q n_red g₀)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8UnliftedOpB o = true) R_dyn)
    (hNoChal :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      RedLoopQueriesIn isNonChalTag
        (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))))
    (hNat6 : ∀ (idA idB : IdentityKey),
      let hw0 := pos_of_ramWordWindow hWin
      let qc := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
        (fsAnsCap ℓ q n_red) fsCapNat
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
      let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red)
        (outerDFTS ℓ n_red q)
      let Ans : AnsPred J_re := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
      ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n_red)
          E EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
          (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF (outerDFDelta ℓ n_red q)
          ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
            Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n_red q v.1) ∧
        (∃ XS, CompXB Ans E EC_re R_re.handle XS ∧
          ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
            XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n_red q) ∧
        (∃ XF, CompXB Ans E EC_re R_re.finish XF ∧
          ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
        (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n_red tq → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle
            (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
        (∀ k s b, k ≤ q → Reach_dyn k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))))
    (hEvalQOut : ∀ (idA idB : IdentityKey) (X : OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool),
      IsQueryBoundP X (fun qy => qy.isRight = true) q →
      IsQueryBoundP ((fig8ToSessOps K decT R_dyn).eval (fun _ => X) ((idA, idB), ()))
        (fun qy => qy.isRight = true) qOut) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n_red) fsCapNat
    let T := compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      n_red q qc R_dyn
    (∀ pq a, a ∈ support (primImpl pq) → ShortAnsAt (sessPrimSpec ℓ Pt) bPrim pq a) →
    ∀ (A : Unit → OracleComp (unifSpec + Fig8DFG Pt ℓ) Bool),
      (∀ a, IsQueryBoundP (A a) (fun qy => qy.isRight = true) q) →
      (∀ a, AllGameQueriesWhere (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red) (A a)) →
      ∀ (x dIn : (IdentityKey × IdentityKey) × Unit), (BitCodec.encode x).length ≤ 4096 →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := FsG Pt ℓ) ansG_out)
            (simulateQ (simPrimAdv primImpl (FsG Pt ℓ))
              (T.evalKernel w RAMMacros.none
                (advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ)) dIn ()) A x q)))
          (fun qy => qy.isRight = true) qOut := by
  intro hw0 qc T
  let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
  refine clamped_sess_hQOutSem_of_desSer hWin C K Dh encPt encT decT lam (fsaeadHeaderWireBij ℓ Pt)
    (fsaeadHeader_fwdU ℓ Pt) qc hPrim R_dyn cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
    (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF (outerDFDelta ℓ n_red q)
    (outerDFQinOf Pt ℓ w n_red) (sessQueryMaxF8 ℓ n_red) (sessFig8DFQPred ℓ n_red)
    (fun _ ht => sessFig8DFQPred_to_outerDFQinOf hWin ht) T
    (compileDynOuterDFRedAtXS_eq_and_tSum (n := n_red) (q := q) (xS := outerDFXS ℓ n_red q)
      hw0 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) qc R_dyn).1 ?_ hEvalQOut
  intro idA idB
  let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
  let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
  let _ := BR.domCodec; let _ := BR.pairCodec; let e := WireIso.ofBij BR
  let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
  let Ans : AnsPred J_re := fsChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
  let A₀ : AnsPred J_re := fsAnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red)
  let clFn := fsClampFn (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 fsCapNat
  have hPt := (ptBitsOf_spec hPtF).2; have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fsAnsCap hWin hℓ hq32 hW; have hcapNat := fits_fsCapNat hWin
  obtain ⟨Reach_dyn, hNat, hOutM, ⟨XS, hXS, hXS_le⟩, ⟨XF, hXF, hXF_le⟩, hFitsS, hFitsF⟩ := hNat6 idA idB
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega); obtain ⟨XI, hXI, hXI_le⟩ := hNat.xInit
  have hGen := fig8RedGenOK1_fs_opCap (K := K) (decT := decT) hWin.1 hWin.2 hcapOp hcapTag hcapNat hLaw hPt R_dyn hOps
  have hROps := reSamp_liftFig8_redOps f hOps; have hQFlat := reSamp_liftFig8_queriesIn_flat f R_dyn
  have hExpr := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') he' =>
    compileExpr_sessPureExtCode_ok hWin.1 (B := 35) (by decide) (by have := hWin.2; omega) RAMMacros.none e' he'
  have hSampOK := atomicSampCodeR_ok35' (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (I := J_re) (qc := BR.domCodec) (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
  have hqcOK := fsSessQueryCode_opCap_okOn (ℓ := ℓ) (Pt := Pt) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none
  have hqcCC := fsSessQueryCode_opCap_canonClamp (ℓ := ℓ) (Pt := Pt) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  have hEC_eq := reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
  have hEqNC : ∀ g x' y', isNonChalTag g → (A₀ g x' y' ↔ Ans g x' y') :=
    fsAnsA₀_eq_on_nonChal (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red)
  have hIdNC : ∀ g x' y', isNonChalTag g → clFn g x' y' = y' := fsClampFn_eq_on_nonChal hw0
  have hNonChal := shortAnsAt_opCap_nonChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    hw0 fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) hbPrim_le ansG_out
  obtain ⟨hDSGI, hStepB, hFinB⟩ := outerDF_desSerOKG_3phases hWin hPtF hℓ hW (fsaeadHeaderWireBij ℓ Pt) qc Ans R_dyn
    (outerDFXS ℓ n_red q) hGen ((idA, idB), ()) (outerDFQinOf Pt ℓ w n_red)
    (outerDFQinOf_hQin (Pt := Pt) (ℓ := ℓ) (w := w) (n := n_red))
    hNat.layInit hNat.layStep hNat.layFin hNat.ΔInit hNat.ΔStep hNat.ΔFin Reach_dyn XI hXI XS hXS XF hXF hOutM
  refine ⟨Ans, A₀, clFn, Reach_dyn, XI, XS, XF, hIdNC, ?_, fsAnsA₀_to_A_clamp hw0 hcapTag hcapNat,
    ecEq_clampOKOn_exprOn hEqNC hIdNC E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcCC.1 le_rfl hXI hROps.1 hQFlat.init (noChalInLoops_of_loopQueriesIn hNoChal.1),
    ecEq_clampOKOn_exprOn hEqNC hIdNC E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcCC.1 le_rfl hXS hROps.2.1 hQFlat.handle (noChalInLoops_of_loopQueriesIn hNoChal.2.1),
    ecEq_clampOKOn_exprOn hEqNC hIdNC E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcCC.1 le_rfl hXF hROps.2.2 hQFlat.finish (noChalInLoops_of_loopQueriesIn hNoChal.2.2),
    hXI_le, hRB.fitsInit, hRB.reachInit, hDSGI,
    fun k t snap s hk ht hinv hR => ⟨hXS_le k t s hk ht hR, hFitsS k t s hk ht hR, hRB.reachStep k s hk hR t ht,
      desSerOKG_mono_gsupp (hStepB k hk snap s hinv hR t ht) fun p v hv ⟨hout, hinv'⟩ =>
        let ⟨hm, hbnd⟩ := hOutM k t s hk ht hR v hv
        ⟨(outerDFRMatch_pair_encode_and_len hLaw t v.1 p.1 hout hm hbnd).2.2, hinv'⟩⟩,
    fun k snap s b hk hinv hR => ⟨hXF_le k s b hk hR, hFitsF k s b hk hR, hFinB k hk snap s hinv b⟩⟩
  rintro (g₁ | (g₂ | g₀)) x' y' hS
  · exact hNonChal.1 g₁ x' y' hS
  · exact hNonChal.2 g₂ x' y' hS
  · exact shortAnsAt_le_sessWireAnsA hw0 fsG_sigma_split (fsaeadHeaderWireBij ℓ Pt) e
      (ansBudgetSum bPrim ansG_out) (.inr (.inr g₀)) (fsAnsCap ℓ q n_red g₀) (hansG_hi g₀) x' y' hS

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4DFCore
