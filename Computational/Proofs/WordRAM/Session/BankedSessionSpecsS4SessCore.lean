/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.BankedChainStages  -- proof-setup: allow-public-import PhaseQSpec, StagePhaseQBound, and stageQBufOKWhere appear in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessBankedStage34  -- proof-setup: allow-public-import wFig8Prim, wFig8Game, sessChalQDomWhere, and SessStaticOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionCanonQ  -- proof-setup: allow-public-import sessChalQDom and isNonChalTag appear in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ  -- proof-setup: allow-public-import NoChalInLoops appears in exported signatures
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec, sessAllPrimCap, and sessPhaseTimeStd appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase  -- proof-setup: allow-public-import PureOpLift, dynExtOps, dynInTy, elimDynComp, instDynComp, and liftStaticC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynOuterSessRed and dynSessPhaseCodecCode appear in exported signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import liftSessReC and leftTagTD65 appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile  -- proof-setup: allow-public-import SessHonestAns appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric  -- proof-setup: allow-public-import SessStaticOK appears in exported signatures
public import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF  -- proof-setup: allow-public-import Fig8InitDesSpec and RAMPhaseRawHaltsAt appear in exported signatures
public import Computational.Specifications.Session.AbstractInSec  -- proof-setup: allow-public-import sessionGameAnsBound appears in exported signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.Codec
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Touched.MacroWord
import Computational.Proofs.WordRAM.Compile.Touched.Native
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Native.BitsWr
import Computational.Proofs.WordRAM.Native.Des
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.DesFOKN
import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Native.DesTag
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.LeafSpec
import Computational.Proofs.WordRAM.Native.PqAnsBridge
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.AutoSessBankedCore
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.PrependConstIds
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessionAllPrimCap
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8
import Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Shared 3-Phase & Slack Closers for `#22` Session Slice `s4` Outer `SessG ℓ` Simulators (`BankedSessionSpecsS4SessCore`)

**Not trusted.** Reduction-agnostic banked 3-phase and slack-parameterized `SessAdv1Spec`
closer infrastructure for `#22` Slice `s4` outer `SessG ℓ` simulators (`#52` `simDeliverForge`
over `Fig8DFG Pt ℓ` and `#51` `simFig8` over `Fig8G Pt ℓ`), backed by shared combinators from
`AutoSessBankedCore` and `AutoSessBankedStage34`.

LEAVES: `#22`, `#67` (`TCH-2` Session `s4` `#51` / `#52`).
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN)
open CryptoVerification.E2E.Abstract (sessGameAnsBudget sessionAnsSlack sessionGameAnsBound)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G SessG gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum ramQueryIOK ramTime ramTime0 ramTimeK stepFuel)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (BV256 Comp CostedReduction Env Expr GhostStT Iface Ops PK PtT Sig SigCodec Ty
  Var atomicSessionOps atomicSig e2eSessionCodec fig8SmIface fig8SmIfaceDF smQT smQenc smRT
  spqrDirT spqrEpochLinkT spqrParamsT spqrPrevEntryT)
open SessionPrim (SessOp sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4SessCore

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len encode_plain_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom compQFit_of_queriesIn
  ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.Codec (desPrologue)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG RedGenOK1 compQFit compileRedB
  desSerOKG_of_desSerOK)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode GenOK compileExpr exprExtra
  exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred Repr ValFitsW gsupp numRegs regHp
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK fits_mono
  pairLoadCode_exec regC regSt regT regX serPreCode_exec)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC queries_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.MacroWord (DesOKT)
open Computational.Proofs.WordRAM.Compile.Touched.Native (DesFOKNT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (SerNatOKPT)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (ExtOKCHaltOn)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (liftC_queries_wOrig wOrig)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound primCallWords
  stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.BitsWr (fits_one)
open Computational.Proofs.WordRAM.Native.Des (TagW ntag)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.DesFOKN (nwP)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListTag)
open Computational.Proofs.WordRAM.Native.DesTag (TagLay.depth)
open Computational.Proofs.WordRAM.Native.Layout (TagLay TagOK tagPay)
open Computational.Proofs.WordRAM.Native.LeafSpec (Frame.size)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl grpCod_adm spqrCod_adm symCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt sLayPt_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (curveOpDomSer_bits grpOpDomSer_bits
  ptDecDomSer_bits ptEncDomSer_bits regQ_ge13 samplePtDomSer_bits sessDomTy spqrFlatOpDomSer_bits
  spqrOpFlat symOpDomSer_bits tyFlat)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.AutoSessBankedCore (compQFit_true comp_queries_le_add
  desSerOKG_clamped_rawHalts_wireIso ecEq_clampOKOn_exprOn ecEq_canonOn_exprOn
  ecEq_wCost_of_compXB_div queriesIn_true ramPhaseHaltsStepAt_mono_post sessCod_cap_16_le_ndesTD
  shortAnsNonemptyAt_optRange shortAnsNonemptyAt_sum stagePhaseQBound_of_desSerOKG_clamped_wireIso
  wCost_mono_rem wtStageExtra_1024_le_ser_des)
open Computational.Proofs.WordRAM.Session.AutoSessBankedStage34 (compileDynOuterSessRed_r_tStepK
  dfAnsA₀_to_A_clamp fig8AnsA₀_to_A_clamp sessAdv1Spec_congr_R sessAdv1Spec_mono_ansG_in
  sessAllPrimCap_le_sessOpAnsCap sessOpOfBaseTag_ansB_le shortAnsAt_opCap_nonChal wFig8Game
  wFig8Prim wtStage_toQ_le)
open Computational.Proofs.WordRAM.Session.BankedSessionCanonQ (dfAnsA₀_eq_on_nonChal dfAnsA₀_opCap
  dfClampFn dfClampFn_eq_on_nonChal dfSessQueryCodeAll_opCap_canonClamp
  f8SessQueryCodeAll_opCap_canonClamp fig8AnsA₀_eq_on_nonChal fig8AnsA₀_opCap fig8ClampFn
  fig8ClampFn_eq_on_nonChal isNonChalTag sessChalQDom)
open Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ (NoChalInLoops QueryCodeClampOKOn
  primCallWords_le_div wtStageExtra)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec sessAllPrimCap
  sessAdv1Spec_hQOutSem_of_qGame_le sessPhaseTimeStd sessRefuseCtCap)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift dynExtOps dynInTy elimDynComp
  instDynComp liftStaticC)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterSessRed
  dynSessPhaseCodecCode)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileRedB_reSampR dropSamplePtC
  dropSamplePtC_queries isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl reSampEC
  sessBaseIface sessBaseWireBij sessPtIface sessReSampFn sessReSampWireBij withAtomicSmp
  withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (fig8DFG_sigma_split fig8G_sigma_split
  reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (nativeWire_decodeOut_eq phaseDesCode
  phaseDesLen valFitsW_of_natLeavesFit_and_len)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (mkSessQueryCodeAll_cap ntag_cost_65)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fig8SmDFWireBij fig8SmWireBij)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap fig8DFAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (boolPhaseDesCode boolPhaseDesLen
  boolPhaseSerCode boolPhaseSerLen leftTagBits leftTagPhaseDesCode leftTagPhaseDesLen
  nativeRC_reSampR ndesLeftTagCode ndesLeftTagCode_length ndesLeftTagLen ndesLeftTag_ok
  qfree_ndesLeftTagCode rdLeftTagTime rdLeftTagTime_le smQTagLay smQTagLay_depth smQTagLay_tagOK
  smQTagLay_tagW smQTPhaseDesCode smQTPhaseDesLen smQT_natLeavesFit smQ_bits_eq
  smQenc_layEnc_len_le smRTFitsTS smRTSerCode smRTSerLen smRT_decR unitPhaseSerCode
  unitPhaseSerLen valFitsW_of_natLeavesFit)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KSerI kFlatSer kListBits kListLoopT
  kserBase kserBool kserListGen kserListInner kserListOuter kserNat kserOpt kserPrefixed kserProd
  kserSum kserUnit spqrChainAddEpochDomSer spqrChainAddEpochDomSer_bits spqrChainKSer spqrDirKSer
  spqrEpochLinkKSer)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (encode_nat_length_le)
open Computational.Proofs.WordRAM.Session.OuterDFSimBridge (leftTagTD65 liftSessReC
  outerSessTD_covers smQTagLay_noList)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok
  reSamp_liftSessBaseRed_redOps_spqrSplit sessOkOpB sessRedGenOK1_spqrExtCode sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (fits_fig8AnsCap fits_fig8CapNat
  fits_fig8DFAnsCap fits_outerPrimCap outerDst outerFB outerHB outerSessTD outerSessTS outerSessXF
  outerSessXI outerSessXS)
open Computational.Proofs.WordRAM.Session.PrependConstIds (dynIdsBitLen encode_idKeyPair_length
  encode_pair_length)
open Computational.Proofs.WordRAM.Session.RefuseCorrB0Compile (SessHonestAns)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (dfChalAnsA_opCap dfChalQC_tight
  dfSessQueryCodeAll_opCap dfSessQueryCodeAll_opCap_ok f8ChalQC_tight35 f8SessQueryCodeAll_opCap
  f8SessQueryCodeAll_opCap_ok fig8ChalAnsA_opCap fits_sessOpAnsCap mkSessQueryCodeAll_opCap
  sessOpAnsCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileComp_sessSpqrExtCode_ok35HT
  nativeRC_finish_touched_lt nativeRC_handle_touched_lt nativeRC_init_touched_lt sessionBankSize
  sessionRAMTimeMax_four_mul_lt_bankSize)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices (RAMPhaseRawHaltsAt
  desFOKT_of_constZero_desFOKNT desOKT_of_desFOKT nativeRC_phases_haltStep_of_raw_halts)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34 (phaseDesCode_desOKT)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Clamp (nw_desFOKNT_bs)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34Fig8 (Fig8InitDesSpec
  desSerOKG_nativeRC_finish_34 desSerOKG_nativeRC_handle_34 desSerOK_nativeRC_init_34
  fig8SmSer_bool_serNatOKPT fig8SmSer_unit_serNatOKPT inOK_of_len_le_34
  shortAnsAt_le_sessWireAnsA)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34OuterDF (boolPhaseDesOKT
  ndesLeftTag_blockTouched smRT_serNatOKPT smRT_serNatOKPT_zero)
open Computational.Proofs.WordRAM.Session.SessionTouchedSlices34QueryCodes
  (dfSessAllExtCodeC_extOKCHaltOn_closed f8SessAllExtCodeC_extOKCHaltOn_closed)
open Computational.Proofs.WordRAM.Session.SpkExtCode (blockAt_finN_des blockAt_finN_ser
  blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser keep_regSt nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (mkCapTagEntry)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Re-Exports, Tight `66`-Slope `SessG ℓ` `DesOKT`, & `SessG ℓ` Output Round-Trip -/

abbrev wSessPrim := @wFig8Prim
abbrev wSessGame := @wFig8Game
abbrev sessChalQDomWhere := @AutoSessBankedStage34.sessChalQDomWhere
abbrev stageQBufOKWhere_of_sessChalQDomWhere :=
  @AutoSessBankedStage34.stageQBufOKWhere_of_sessChalQDomWhere

theorem dynSessPhaseCodecCode_ccEq {ℓ w FB tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) :
    let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 FB tD tS
    cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool = boolPhaseDesCode ℓ Pt w hw0 ∧
      cc.desLen .bool = boolPhaseDesLen ℓ Pt w hw0 ∧
      cc.des (e2eSessionCodec ℓ Pt).Q = smQTPhaseDesCode ℓ Pt w hw0 ∧
      cc.desLen (e2eSessionCodec ℓ Pt).Q = smQTPhaseDesLen ℓ Pt w hw0 ∧
      cc.ser .unit = unitPhaseSerCode ℓ Pt w ∧
      cc.serLen .unit = unitPhaseSerLen ℓ Pt w ∧
      cc.ser .bool = boolPhaseSerCode ℓ Pt w ∧
      cc.serLen .bool = boolPhaseSerLen ℓ Pt w ∧
      cc.ser (e2eSessionCodec ℓ Pt).R = smRTSerCode ℓ Pt w FB ∧
      cc.serLen (e2eSessionCodec ℓ Pt).R = smRTSerLen ℓ Pt w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem phaseDesCode_dynInUnit_desOKT_19 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw : 0 < w) (hw64 : 64 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o hb T : ℕ) (hT : w + 2 ^ 19 ≤ T)
    (hc : BlockAt p o (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit)
      ⟨⟨trivial, trivial⟩, trivial⟩ o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o
      (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩) hb T
      (dynInTy (ℓ := ℓ) (Pt := Pt) .unit)
      (fun bs v => bs = BitCodec.encode v) :=
  phaseDesCode_desOKT (spec := spec) hw hPt (dynInTy .unit) rfl M p o hb T _
    (fun bs ⟨(idA, idB), u⟩ hbs => by
      cases u; subst hbs
      have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
        rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]; rfl
      have hidFit (k : IdentityKey) : Fits w (aEnc ℓ Pt .idKey k).length := by
        have hp := encode_idKeyPair_length (k, k)
        rw [encode_pair_length] at hp; unfold dynIdsBitLen at hp
        have hk256 : (aEnc ℓ Pt .idKey k).length = 256 := by
          change (BitCodec.encode k).length = 256; omega
        rw [hk256]
        exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      refine ⟨(sLayPt_layEnc (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ ((idA, idB), ())).symm,
        ⟨⟨hidFit idA, hidFit idB⟩, trivial⟩, ?_⟩
      rw [hlen]
      have hk : layK (sLayPt ℓ Pt (dynInTy .unit) (adm_noTbl _ rfl)) ≤ 400 := by
        simp [dynInTy, sLayPt, Computational.Proofs.WordRAM.Native.SessLayPt.aFramePt,
          Option.getD, layK, Frame.size]
      dsimp only [ndesTD]; nlinarith)
    (by omega) hc

theorem dynSessInitDesSpec_dynInUnit {ℓ w FB tD tS : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (htD : w + 2 ^ 19 ≤ tD) :
    Fig8InitDesSpec ℓ Pt w hw0 (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 FB tD tS)
      (dynInTy .unit) where
  desOKT M p o hb hc := phaseDesCode_dynInUnit_desOKT_19 hw0 hw64 hPt M p o hb tD htD hc
  enc_len_le := by
    rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [encode_pair_length, encode_idKeyPair_length, encode_unit_length]; decide

theorem leftTagPhaseDesOKT_tight {S : Sig} {w : ℕ} (hw : 0 < w)
    (enc : (b : S.Base) → S.den b → List Bool)
    {t : Ty S} (T : TagLay t) (hT : TagW w T) (hnl : NoListTag T = true)
    (hdep : TagLay.depth T < 2 ^ w)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB tBudget : ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = leftTagBits (TagLay.depth T) (T.idx v) ++ tagPay enc T v ∧
      TagOK enc T v ∧ ValFitsW w enc t v ∧ 4 + leftTagTD65 T w bs.length ≤ tBudget)
    (hT3 : 3 ≤ tBudget)
    (hc : BlockAt p o (leftTagPhaseDesCode enc w hw T hT o)) :
    DesOKT (spec := spec) w M enc p o (leftTagPhaseDesLen enc w hw T hT) HB tBudget t In := by
  have hpro : BlockAt p o desPrologue := hc.left
  have hrest : BlockAt p (o + 3) ([.const regQ 0] ++
      (nwP w regC regQ ++ (ndesLeftTagCode enc hw T hT (o + 4 + 8) ++ [.load regX rR]))) := by
    simpa [desPrologue] using hc.right
  have hFOKNT : DesFOKNT (spec := spec) w M enc p (o + 4)
      (8 + ndesLeftTagLen enc hw T hT + 1) HB regC regQ regT regX (· = regSt) t
      (leftTagTD65 T w) In := by
    refine nw_desFOKNT_bs (ndesLeftTagCode enc hw T hT) (ndesLeftTagLen enc hw T hT)
      (ndesLeftTagCode_length enc hw T hT) (qfree_ndesLeftTagCode enc hw T hT)
      (ntag w enc hw T hT).alloc
      (fun v => rdLeftTagTime (TagLay.depth T) (T.idx v) + (ntag w enc hw T hT).time v)
      hw M p (o + 4) HB regC regQ regT regX (· = regSt) (leftTagTD65 T w) In
      nwRegs_regC_regQ regX_ne_regHp keep_regSt (fun bs v hin hbD => ?_)
      (by simpa [Nat.add_assoc] using hrest.right)
    obtain ⟨hbs, hl, hv, _⟩ := hIn bs v hin
    refine ⟨v, ?_, hbs ▸ ndesLeftTag_ok hw enc M p T hT hdep (o + 4 + 8) v hl hv hbD,
      hbs ▸ ndesLeftTag_blockTouched hw enc M p T hT hdep (o + 4 + 8) v hl hv hbD⟩
    have hcost := ntag_cost_65 (enc := enc) hw T hT hnl v
    have hrt := rdLeftTagTime_le (TagLay.depth T) (T.idx v)
    have hmul : 65 * (tagPay enc T v).length ≤ 65 * bs.length :=
      Nat.mul_le_mul_left 65 (by rw [hbs, List.length_append]; omega)
    unfold leftTagTD65; omega
  have hFOKT := desFOKT_of_constZero_desFOKNT (spec := spec) hw hrest.left hFOKNT (by decide)
  simpa only [leftTagPhaseDesLen] using
    desOKT_of_desFOKT (spec := spec) (T := tBudget) hpro hFOKT rfl hT3
      (fun bs v hin => by have := (hIn bs v hin).2.2.2; omega)

theorem smQT_phaseDesOKT_tight {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {w : ℕ} (hw3 : 3 ≤ w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB tD : ℕ) (In : List Bool → (smQT (ℓ := ℓ) (Pt := Pt)).denote → Prop)
    (hIn : ∀ bs v, In bs v →
      ∃ q : (SessG ℓ).Domain, bs = BitCodec.encode q ∧ v = smQenc (ℓ := ℓ) (Pt := Pt) q ∧
        Fits w (bs.length + 4) ∧ 4 + leftTagTD65 (smQTagLay ℓ Pt) w bs.length ≤ tD)
    (hT3 : 3 ≤ tD)
    (hc : BlockAt p o (smQTPhaseDesCode ℓ Pt w (by omega) o)) :
    DesOKT (spec := spec) w M (aEnc ℓ Pt) p o (smQTPhaseDesLen ℓ Pt w (by omega)) HB tD
      (smQT (ℓ := ℓ) (Pt := Pt)) In := by
  have hdep : TagLay.depth (smQTagLay ℓ Pt) < 2 ^ w := by
    rw [smQTagLay_depth]
    exact lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hw3)
  refine leftTagPhaseDesOKT_tight (by omega) (aEnc ℓ Pt) (smQTagLay ℓ Pt) (smQTagLay_tagW ℓ Pt w)
    (smQTagLay_noList ℓ Pt) hdep M p o HB tD In (fun bs v hin => ?_) hT3 hc
  obtain ⟨q, rfl, rfl, hf, htD⟩ := hIn bs v hin
  exact ⟨(smQ_bits_eq (Pt := Pt) q).symm, smQTagLay_tagOK hPt _,
    valFitsW_of_natLeavesFit_and_len _ (adm_noTbl _ rfl) _
      (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _) (fits_mono (smQenc_layEnc_len_le q) hf),
    htD⟩

theorem sessG_sigma_split {ℓ : ℕ} (gq : (SessG ℓ).Domain) (a : (SessG ℓ).Range gq) :
    BitCodec.encode (⟨gq, a⟩ : Σ q', (SessG ℓ).Range q') =
      BitCodec.encode gq ++ (OracleRangeCodec.codec (G := SessG ℓ) gq).encode a := by
  rcases gq with ((((_ | _) | _) | _) | _) <;> rfl

theorem smRT_outBits_pair_and_len {ℓ qep n : ℕ} {Pt : Type} [BitCodec Pt] (hℓ : ℓ < 10 ^ 6)
    (gq : (SessG ℓ).Domain) (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote)
    (outBits : List Bool)
    (hout : outBits =
      (OracleRangeCodec.codec (G := SessG ℓ) gq).encode ((e2eSessionCodec ℓ Pt).rdec gq v))
    (hvT : smRTFitsTS ℓ Pt (outerSessTS ℓ) gq v) :
    outBits.length ≤ sessionGameAnsBound ℓ qep n ∧
    BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ : Σ q', (SessG ℓ).Range q') =
      BitCodec.encode gq ++ outBits ∧
    (gameOf (SessG ℓ)).decR gq outBits = (e2eSessionCodec ℓ Pt).rdec gq v := by
  have hdec : (gameOf (SessG ℓ)).decR gq outBits = (e2eSessionCodec ℓ Pt).rdec gq v :=
    hout ▸ smRT_decR gq v
  have hpair : BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ :
      Σ q', (SessG ℓ).Range q') = BitCodec.encode gq ++ outBits := by
    rw [hdec, sessG_sigma_split, ← hout]
  have hlen : outBits.length ≤ sessionGameAnsBound ℓ qep n := by
    unfold smRTFitsTS outerSessTS at hvT; rw [← hout] at hvT
    have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
    have h96 : 96 * outBits.length ≤ 4096 * 1000000 + 4294967296 := by
      have : 2 ^ 32 = 4294967296 := by decide
      omega
    have h28 : outBits.length ≤ 2 ^ 28 := by norm_num; omega
    unfold sessionGameAnsBound sessionAnsSlack; omega
  exact ⟨hlen, hpair, hdec⟩

theorem smRTFitsTS_encode_rdec_le_slack0 {ℓ qep : ℕ} {Pt : Type} [BitCodec Pt] (hℓ : ℓ < 10 ^ 6)
    (gq : (SessG ℓ).Domain) (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote)
    (hvT : smRTFitsTS ℓ Pt (outerSessTS ℓ) gq v) :
    ((OracleRangeCodec.codec (G := SessG ℓ) gq).encode
      ((e2eSessionCodec ℓ Pt).rdec gq v)).length ≤ sessionGameAnsBound ℓ qep 0 :=
  (smRT_outBits_pair_and_len (qep := qep) (n := 0) hℓ gq v _ rfl hvT).1

theorem sessGameAnsBudget_le_slack0_s4 {ℓ qep : ℕ} (hℓ : ℓ < 10 ^ 6)
    (gq : (SessG ℓ).Domain) :
    sessGameAnsBudget ℓ qep gq ≤ sessionGameAnsBound ℓ qep 0 := by
  have h128 : 128 * ℓ + 2 ^ 27 ≤ 18 * ℓ + 2 ^ 28 := by
    have : 2 ^ 27 = 134217728 := by decide
    have : 2 ^ 28 = 268435456 := by decide
    omega
  rcases gq with (((_ | _) | _) | _) | _ <;>
    (dsimp only [sessGameAnsBudget, sessionGameAnsBound, sessionAnsSlack]; omega)

/-- Per-query tightening of `smRTFitsTS_encode_rdec_le_slack0` to `sessGameAnsBudget ℓ qep gq`:
on `.tr`/`.ch`/`.cr`, `smRTFitsTS ℓ Pt (outerSessTS ℓ)` already bounds `len ≤ 128 * ℓ + 2 ^ 27`;
on `.dl`/`.ij`, `ValFitsW w` (`w ≤ 192`) bounds `ep, idx < 2 ^ 192` so the encoded `RecvResult`
has length `≤ 8 * ℓ + 780 ≤ sessGameAnsBudget ℓ qep gq`. -/
theorem smRTFitsTS_encode_rdec_le_budget {ℓ qep w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (gq : (SessG ℓ).Domain) (v : (smRT (ℓ := ℓ) (Pt := Pt) GhostStT).denote)
    (hFit : ValFitsW w (aEnc ℓ Pt) (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) v)
    (hvT : smRTFitsTS ℓ Pt (outerSessTS ℓ) gq v) :
    ((OracleRangeCodec.codec (G := SessG ℓ) gq).encode
      ((e2eSessionCodec ℓ Pt).rdec gq v)).length ≤ sessGameAnsBudget ℓ qep gq := by
  have h2pow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hts_len : ((OracleRangeCodec.codec (G := SessG ℓ) gq).encode
      ((e2eSessionCodec ℓ Pt).rdec gq v)).length ≤ 128 * ℓ + 2 ^ 27 := by
    unfold smRTFitsTS outerSessTS at hvT
    have hℓ' : ℓ ≤ 1000000 := by omega
    have h96 : 96 * ((OracleRangeCodec.codec (G := SessG ℓ) gq).encode
        ((e2eSessionCodec ℓ Pt).rdec gq v)).length ≤ 4096 * 1000000 + 4294967296 := by
      have : 2 ^ 32 = 4294967296 := by decide
      omega
    have h27 : (2 : ℕ) ^ 27 = 134217728 := by decide
    omega
  rcases v with ⟨v1, v21, v22⟩
  rcases gq with (((_ | _) | _) | _) | _
  · exact hts_len
  · exact hts_len
  · dsimp only [sessGameAnsBudget]
    have hFit2 := hFit.2.1
    rcases v21 with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
    · change 1 ≤ _; omega
    · change 2 ≤ _; omega
    · obtain ⟨hep, hidx, _⟩ := hFit2
      have lep : (BitCodec.encode ep).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hep h2pow)
      have lidx : (BitCodec.encode idx).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hidx h2pow)
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        simp only [List.length_cons, List.length_append, encode_plain_len ℓ m]
        omega
  · dsimp only [sessGameAnsBudget]
    have hFit2 := hFit.2.1
    rcases v21 with _ | (⟨⟩ | ⟨ep, idx, m?⟩)
    · change 1 ≤ _; omega
    · change 2 ≤ _; omega
    · obtain ⟨hep, hidx, _⟩ := hFit2
      have lep : (BitCodec.encode ep).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hep h2pow)
      have lidx : (BitCodec.encode idx).length ≤ 2 * 192 + 2 :=
        encode_nat_length_le (lt_of_lt_of_le hidx h2pow)
      rcases m? with _ | m
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ [false]))).length ≤ _
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
      · change (true :: true :: (BitCodec.encode ep ++
          (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
        simp only [List.length_cons, List.length_append, encode_plain_len ℓ m]
        omega
  · exact hts_len.trans (by dsimp only [sessGameAnsBudget]; omega)

theorem smQenc_valFitsW_of_ramWidthOK_s4 {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {t : (SessG ℓ).Domain} (ht : (BitCodec.encode t).length ≤ n) :
    ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t) := by
  have hLogLt : (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) <
      2 ^ (Nat.log 2 ((2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by decide) _
  have hPow : (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) < 2 ^ w :=
    lt_of_lt_of_le hLogLt (Nat.pow_le_pow_right (by decide) hW)
  have hw64 : 64 ≤ w := hWin.1
  have hMul : (n + 1) * 65 ≤ (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hNFit4 : Fits w (n + 4) := by unfold Fits; omega
  exact valFitsW_of_natLeavesFit _ (adm_noTbl _ rfl) _
    (smQT_natLeavesFit (ℓ := ℓ) (w := w) (Pt := Pt) _)
    (fits_mono (smQenc_layEnc_len_le t) (fits_mono (Nat.add_le_add_right ht 4) hNFit4))

theorem idKey_valFitsW_s4 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (k : IdentityKey) : Fits w (aEnc ℓ Pt .idKey k).length := by
  have hp := encode_idKeyPair_length (k, k)
  rw [encode_pair_length] at hp
  unfold dynIdsBitLen at hp
  have hk256 : (aEnc ℓ Pt .idKey k).length = 256 := by
    change (BitCodec.encode k).length = 256; omega
  rw [hk256]
  exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)

theorem sessG_outBits_len_le_of_sigma_eq {ℓ B : ℕ} (gq : (SessG ℓ).Domain) (outBits : List Bool)
    (hPair : BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ :
      Σ q', (SessG ℓ).Range q') = BitCodec.encode gq ++ outBits)
    (hEncLe : ((OracleRangeCodec.codec (G := SessG ℓ) gq).encode
      ((gameOf (SessG ℓ)).decR gq outBits)).length ≤ B) :
    outBits.length ≤ B := by
  rw [sessG_sigma_split gq ((gameOf (SessG ℓ)).decR gq outBits)] at hPair
  exact (List.append_cancel_left hPair) ▸ hEncLe

/-! ## §2. `NoChalInLoops`, Query-Count, & `compQFit` Combinators -/

theorem queriesIn_imp_noChalInLoops {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t},
      QueriesIn U cm → NoChalInLoops U cm := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => intro _; trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => intro h; exact h

theorem queriesIn_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (U : I.Tag → Prop) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      QueriesIn U c → QueriesIn U (c.renameM ξ) := by
  intro Γ Δ ξ t c
  induction c generalizing Δ with
  | ret _ | sample _ _ => intro _; trivial
  | query _ _ => intro h; exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => intro h; exact ih _ h

theorem noChalInLoops_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (U : I.Tag → Prop) :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      NoChalInLoops U c → NoChalInLoops U (c.renameM ξ) := by
  intro Γ Δ ξ t c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => intro _; trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; exact ⟨ih1 _ h.1, ih2 _ h.2⟩
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ => intro h; exact queriesIn_renameM U _ _ h

theorem noChalInLoops_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (U : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      NoChalInLoops (I := reSampI I f) U (reSampC f c) ↔ NoChalInLoops U c := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => simp [reSampC, NoChalInLoops]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [reSampC, NoChalInLoops]; rw [ih1, ih2]
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _
  | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ =>
      dsimp only [reSampC, NoChalInLoops, QueriesIn]; exact queriesIn_reSampC f U b

@[expose] def nonChalWithOpQ {α β γ : Type} : α ⊕ (β ⊕ γ) → Prop
  | .inr (.inr _) => False
  | _ => True

private theorem queriesIn_nonChal_liftE {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      QueriesIn (I := withOpQ I Emb tbl stbl) nonChalWithOpQ (liftE I Emb tbl stbl e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      dsimp only [liftE, guardQ]; split_ifs <;> [trivial; exact ⟨ih, trivial⟩]
  | add _ b iha ihb | sub _ b iha ihb | lt _ b iha ihb | eqN _ b iha ihb | and _ b iha ihb
  | pair _ b iha ihb | cons _ b iha ihb | take _ b iha ihb | appendL _ _ b iha ihb
  | tget _ b iha ihb =>
      dsimp only [liftE, guardQ]; split_ifs <;> [trivial; exact ⟨iha, queriesIn_renameM _ _ _ ihb, trivial⟩]
  | letE _ _ iha ihb =>
      dsimp only [liftE, guardQ]; split_ifs <;> [trivial; exact ⟨iha, ihb⟩]
  | ite _ a b ihc iha ihb | caseOpt _ a b ihc iha ihb | caseSum _ a b ihc iha ihb =>
      dsimp only [liftE, guardQ]
      split_ifs <;> [trivial; exact ⟨ihc, queriesIn_renameM _ _ _ iha, queriesIn_renameM _ _ _ ihb⟩]
  | tset _ a b ihc iha ihb =>
      dsimp only [liftE, guardQ]
      split_ifs <;> [trivial; exact ⟨ihc, queriesIn_renameM _ _ _ iha, queriesIn_renameM _ _ _ ihb, trivial⟩]
  | findB _ _ p ihl ihp | anyB _ _ p ihl ihp | mapB _ _ p ihl ihp =>
      dsimp only [liftE, guardQ]; split_ifs <;> [trivial; exact ⟨ihl, queriesIn_renameM _ _ _ ihp⟩]
  | foldrB _ _ z g ihl ihz ihg =>
      dsimp only [liftE, guardQ]
      split_ifs <;> [trivial; exact ⟨ihl, trivial, queriesIn_renameM _ _ _ ihz, queriesIn_renameM _ _ _ ihg⟩]
  | op _ _ iha =>
      dsimp only [liftE, guardQ]
      split_ifs
      · exact ⟨iha, trivial, trivial⟩
      · trivial
      · exact ⟨iha, trivial⟩

private theorem queriesIn_nonChal_liftC_of_noChal {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      QueriesIn (fun _ : I.Tag => False) c →
      QueriesIn (I := withOpQ I Emb tbl stbl) nonChalWithOpQ (liftC I Emb tbl stbl c) := by
  intro Γ t c
  induction c with
  | ret e => intro _; exact queriesIn_nonChal_liftE I Emb tbl stbl e
  | query _ _ => intro h; exact False.elim h
  | sample s e =>
      intro _; dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · simp only [hs, ↓reduceDIte]
        by_cases hq : qFree tbl e = true
        · simp [hq, QueriesIn, nonChalWithOpQ]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl e, trivial⟩
      · simp only [hs]
        by_cases hq : qFree tbl e = true
        · simp [hq, QueriesIn]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl e, trivial⟩
  | bind _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩; dsimp only [liftC]
      split_ifs
      · exact ⟨ih1 h1, ih2 h2⟩
      · exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl b,
          queriesIn_renameM _ _ _ (ih1 h1), queriesIn_renameM _ _ _ (ih2 h2)⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      intro h; dsimp only [liftC]
      split_ifs
      · exact ih h
      · exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl e, queriesIn_renameM _ _ _ (ih h)⟩
  | consumeFirstM _ l _ mk ih =>
      intro h; dsimp only [liftC]
      split_ifs
      · exact ih h
      · exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl l,
          ⟨queriesIn_renameM _ _ _ (queriesIn_nonChal_liftE I Emb tbl stbl mk), trivial⟩,
          ⟨trivial, queriesIn_renameM _ _ _ (ih h)⟩, trivial⟩
  | foldM _ l z _ ih =>
      intro h; dsimp only [liftC]
      split_ifs
      · exact ih h
      · exact ⟨queriesIn_nonChal_liftE I Emb tbl stbl l,
          queriesIn_renameM _ _ _ (queriesIn_nonChal_liftE I Emb tbl stbl z),
          queriesIn_renameM _ _ _ (ih h)⟩

private theorem noChalInLoops_liftC_of_noChal {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      NoChalInLoops (fun _ : I.Tag => False) c →
      NoChalInLoops (I := withOpQ I Emb tbl stbl) nonChalWithOpQ (liftC I Emb tbl stbl c) := by
  intro Γ t c
  induction c with
  | ret e => intro _; exact queriesIn_imp_noChalInLoops (queriesIn_nonChal_liftE I Emb tbl stbl e)
  | query _ e =>
      intro _; dsimp only [liftC]
      by_cases hq : qFree tbl e = true
      · simp [hq, NoChalInLoops]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨queriesIn_imp_noChalInLoops (queriesIn_nonChal_liftE I Emb tbl stbl e), trivial⟩
  | sample s e =>
      intro _; dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · simp only [hs, ↓reduceDIte]
        by_cases hq : qFree tbl e = true
        · simp [hq, NoChalInLoops]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨queriesIn_imp_noChalInLoops (queriesIn_nonChal_liftE I Emb tbl stbl e), trivial⟩
      · simp only [hs]
        by_cases hq : qFree tbl e = true
        · simp [hq, NoChalInLoops]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte]
          exact ⟨queriesIn_imp_noChalInLoops (queriesIn_nonChal_liftE I Emb tbl stbl e), trivial⟩
  | bind _ _ ih1 ih2 => intro ⟨h1, h2⟩; exact ⟨ih1 h1, ih2 h2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      intro ⟨h1, h2⟩; dsimp only [liftC]
      split_ifs
      · exact ⟨ih1 h1, ih2 h2⟩
      · exact ⟨queriesIn_imp_noChalInLoops (queriesIn_nonChal_liftE I Emb tbl stbl b),
          noChalInLoops_renameM _ _ _ (ih1 h1), noChalInLoops_renameM _ _ _ (ih2 h2)⟩
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
      intro h; exact queriesIn_imp_noChalInLoops (queriesIn_nonChal_liftC_of_noChal I Emb tbl stbl _ h)

private theorem queriesIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      QueriesIn (I := withAtomicSmp J) U c →
      QueriesIn (I := withBaseSmp J) U (dropSamplePtC c h) := by
  intro Γ t c
  induction c with
  | ret _ => intro _ _; trivial
  | query _ _ => intro _ hq; exact hq
  | sample s _ =>
      intro h _
      rcases s with _ | _ | (_ | _ | _ | _) <;> trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h hq
      exact ⟨ih1 (Bool.and_eq_true_iff.mp h).1 hq.1, ih2 (Bool.and_eq_true_iff.mp h).2 hq.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => intro h hb; exact ih h hb

private theorem noChalInLoops_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      NoChalInLoops (I := withAtomicSmp J) U c →
      NoChalInLoops (I := withBaseSmp J) U (dropSamplePtC c h) := by
  intro Γ t c
  induction c with
  | ret _ | query _ _ => intro _ _; trivial
  | sample s _ =>
      intro h _
      rcases s with _ | _ | (_ | _ | _ | _) <;> trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h hq
      exact ⟨ih1 (Bool.and_eq_true_iff.mp h).1 hq.1, ih2 (Bool.and_eq_true_iff.mp h).2 hq.2⟩
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _
  | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ => intro h hb; exact queriesIn_dropSamplePtC U b h hb

theorem noChalInLoops_liftSessReC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (hc : NoChalInLoops (fun _ : (withAtomicSmp I).Tag => False) c) :
    NoChalInLoops (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      isNonChalTag (liftSessReC C K Dh encPt encT decT lam I hw0 c) := by
  have h1 := noChalInLoops_liftC_of_noChal (withAtomicSmp I)
    (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt W I) c hc
  have h2 := noChalInLoops_dropSamplePtC
    (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) nonChalWithOpQ _
    (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c) h1
  have hEq : (nonChalWithOpQ : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop) =
      isNonChalTag := by funext g; rcases g with _ | (_ | _) <;> rfl
  rw [hEq] at h2
  exact (noChalInLoops_reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    isNonChalTag _).mpr h2

theorem queriesIn_elimDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (SL : PureOpLift ℓ Pt O) (U : I.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t), QueriesIn U c → QueriesIn U (elimDynComp SL c) := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _; trivial
  | query _ _ => intro h; exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => intro hb; exact ih hb

theorem noChalInLoops_elimDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (SL : PureOpLift ℓ Pt O) (U : I.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps O) I Γ t), NoChalInLoops U c → NoChalInLoops U (elimDynComp SL c) := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => intro _; trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _
  | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ => intro hb; exact queriesIn_elimDynComp SL U b hb

@[expose] def noQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noQueriesB c && noQueriesB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => noQueriesB b

theorem noQueriesB_sound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      noQueriesB c = true → QueriesIn (fun _ : I.Tag => False) c
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, h => Bool.noConfusion h
  | _, _, .bind c k, h | _, _, .ite _ c k, h
  | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨noQueriesB_sound c (Bool.and_eq_true_iff.1 h).1,
       noQueriesB_sound k (Bool.and_eq_true_iff.1 h).2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => noQueriesB_sound b h

@[expose] def noChalLoopsB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      noChalLoopsB c && noChalLoopsB k
  | _, _, cm => noQueriesB cm

theorem noChalLoopsB_sound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      noChalLoopsB c = true → NoChalInLoops (fun _ : I.Tag => False) c
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, h | _, _, .ite _ c k, h
  | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨noChalLoopsB_sound c (Bool.and_eq_true_iff.1 h).1,
       noChalLoopsB_sound k (Bool.and_eq_true_iff.1 h).2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => noQueriesB_sound b h

theorem noQueriesB_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noQueriesB (c.renameM f) = noQueriesB c := by
  intro Γ₁ Γ₂ t f c; induction c generalizing Γ₂ <;> simp [Comp.renameM, noQueriesB, *]

theorem noChalLoopsB_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ₁ Γ₂ : List (Ty S)} {t : Ty S} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t),
      noChalLoopsB (c.renameM f) = noChalLoopsB c := by
  intro Γ₁ Γ₂ t f c
  induction c generalizing Γ₂ <;> simp [Comp.renameM, noChalLoopsB, noQueriesB, noQueriesB_renameM, *]

theorem noQueriesB_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      noQueriesB (liftStaticC c) = noQueriesB c := by
  intro Γ t c; induction c <;> simp [liftStaticC, noQueriesB, *]

theorem noChalLoopsB_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      noChalLoopsB (liftStaticC c) = noChalLoopsB c := by
  intro Γ t c
  induction c <;> simp [liftStaticC, noChalLoopsB, noQueriesB, noQueriesB_liftStaticC, *]

theorem noQueriesB_instDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (SL : PureOpLift ℓ Pt O) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noQueriesB (instDynComp SL idA idB c) = noQueriesB c := by
  intro Γ t c; induction c <;> simp [instDynComp, noQueriesB, *]

theorem noChalLoopsB_instDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (SL : PureOpLift ℓ Pt O) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      noChalLoopsB (instDynComp SL idA idB c) = noChalLoopsB c := by
  intro Γ t c
  induction c <;> simp [instDynComp, noChalLoopsB, noQueriesB, noQueriesB_instDynComp, *]

theorem noChalLoopsB_of_noQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      noQueriesB c = true → noChalLoopsB c = true
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, h | _, _, .ite _ c k, h
  | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      simp [noChalLoopsB, noChalLoopsB_of_noQueriesB c h1, noChalLoopsB_of_noQueriesB k h2]
  | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h
  | _, _, .consumeFirstM _ _ _ _, h | _, _, .foldM _ _ _ _, h => h

theorem elimDynComp_queries {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (SL : PureOpLift ℓ Pt O) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      (elimDynComp SL c).queries w ws = c.queries w ws := by
  intro Γ t c; induction c <;> simp [elimDynComp, Comp.queries, *]

theorem instDynComp_queries {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (SL : PureOpLift ℓ Pt O) (idA idB : IdentityKey) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      (instDynComp SL idA idB c).queries w ws = c.queries w ws := by
  intro Γ t c; induction c <;> simp [instDynComp, Comp.queries, *]

theorem liftSessReC_queries_wSessGame {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    (liftSessReC C K Dh encPt encT decT lam I hw0 c).queries
        (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) =
      c.queries (I := withAtomicSmp I) (fun _ => 1) (fun _ => 0) := by
  dsimp only [liftSessReC]
  refine (queries_reSampC (I := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) _).trans ?_
  refine (dropSamplePtC_queries (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    (wSessGame W C K Dh encPt encT decT lam I) _ _).trans ?_
  have hwEq : wSessGame W C K Dh encPt encT decT lam I =
      wOrig (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (fun _ => 1) := by
    funext g; rcases g with _ | (_ | _) <;> rfl
  exact (congrArg (fun w' => Comp.queries (I := withOpQ (withAtomicSmp I)
      (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt W I)) w' (fun _ => 0) _) hwEq).trans
    (liftC_queries_wOrig (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      (fun _ => 1) c)

theorem compQFit_and_of {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {Q₁ Q₂ Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x → Q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ c ρ → compQFit A Q₂ c ρ → compQFit A Q c ρ := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _ _ _; trivial
  | query g e => intro ρ h₁ h₂; exact hQ _ _ h₁ h₂
  | bind c k ihc ihk => intro ρ h₁ h₂; exact ⟨ihc ρ h₁.1 h₂.1, fun x hx => ihk _ (h₁.2 x hx) (h₂.2 x hx)⟩
  | ite b c d ihc ihd =>
      intro ρ h₁ h₂; simp only [compQFit] at h₁ h₂ ⊢
      split
      · next hb => rw [hb] at h₁ h₂; exact ihc ρ h₁ h₂
      · next hb => simp only [hb] at h₁ h₂; exact ihd ρ h₁ h₂
  | caseOpt e n s ihn ihs =>
      intro ρ h₁ h₂; simp only [compQFit] at h₁ h₂ ⊢
      rcases hx : e.eval ρ with _ | x
      · rw [hx] at h₁ h₂; exact ihn ρ h₁ h₂
      · rw [hx] at h₁ h₂; exact ihs _ h₁ h₂
  | caseSum e l r ihl ihr =>
      intro ρ h₁ h₂; simp only [compQFit] at h₁ h₂ ⊢
      rcases hx : e.eval ρ with x | x
      · rw [hx] at h₁ h₂; exact ihl _ h₁ h₂
      · rw [hx] at h₁ h₂; exact ihr _ h₁ h₂
  | iter _ _ _ ihb => intro ρ h₁ h₂ j hj a ha; exact ihb _ (h₁ j hj a ha) (h₂ j hj a ha)
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp | consumeFirstM _ _ _ _ ihp =>
      intro ρ h₁ h₂ x hx; exact ihp _ (h₁ x hx) (h₂ x hx)
  | foldM _ _ _ _ ihf =>
      intro ρ h₁ h₂ j hj x hx acc hacc; exact ihf _ (h₁ j hj x hx acc hacc) (h₂ j hj x hx acc hacc)

theorem compQFit_mono_Q {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, Q₁ g x → Q₂ g x) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ)
    (h : compQFit A Q₁ cm ρ) : compQFit A Q₂ cm ρ :=
  compQFit_and_of A (fun g x h1 _ => hQ g x h1) cm ρ h (compQFit_true A cm ρ)

@[expose] def sessChalQPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (qPredOut : W.Domain → Prop) :
    ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop
  | .inr (.inr g₀), x => qPredOut (hI.toQ g₀ x)
  | _, _ => True

theorem sessChalQDomWhere_of {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (n_out : ℕ)
    (qPredOut : W.Domain → Prop) :
    ∀ g x, sessChalQDom (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out g x →
      sessChalQPred (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI qPredOut g x →
      sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut g x
  | .inr (.inr _), _, h₁, h₂ => ⟨h₁, h₂⟩
  | .inl _, _, _, _ => trivial
  | .inr (.inl _), _, _, _ => trivial

theorem compQFit_liftSessReC_where_of_noChalQueries {ℓ w n_out : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (hw0 : 0 < w)
    (qPredOut : W.Domain → Prop)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (hNoChal : QueriesIn (I := withAtomicSmp I) (fun _ : I.Tag => False) c) (ρ : Env Γ) :
    compQFit (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
      A (sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hI n_out qPredOut)
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) ρ := by
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  have h1 := queriesIn_nonChal_liftC_of_noChal (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c hNoChal
  have h2 := queriesIn_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
    nonChalWithOpQ _ (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c) h1
  have h3 : QueriesIn (I := reSampI J f) nonChalWithOpQ
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) :=
    (queriesIn_reSampC (I := J) f nonChalWithOpQ _).2 h2
  refine compQFit_mono_Q (I := reSampI J f) (fun g _ hg => ?_) _ ρ
    (compQFit_of_queriesIn (I := reSampI J f) _ ρ h3)
  rcases g with _ | (_ | _) <;> trivial

/-! ## §3. All-32-`SessOp` `1024`-Divisor `wtStageExtra` Bound (`mul_1024_wtStageExtra_le_all_opCap_XQ`) -/

private theorem kFlatSer_bits_32_le {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}
    {w : ℕ} {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool) (v : t.denote),
      32 * ((kFlatSer (w := w) (enc := enc) h13 t h π).bits v).length ≤
        2 * (kFlatSer (w := w) (enc := enc) h13 t h π).time v
  | .base _, _, _, _ => by simp only [kFlatSer, kserBase]; omega
  | .unit, _, _, _ => by simp only [kFlatSer, kserUnit, List.length_nil]; omega
  | .bool, _, _, _ => by simp only [kFlatSer, kserBool, List.length_singleton]; omega
  | .nat, _, _, _ => by simp only [kFlatSer, kserNat]; omega
  | .opt _, _, _, none => by simp only [kFlatSer, kserOpt, List.length_singleton]; omega
  | .opt t, h, π, some a => by
      have ih := kFlatSer_bits_32_le (enc := enc) (w := w) h13 t h (π ++ [false]) a
      simp only [kFlatSer, kserOpt, List.length_cons]; omega
  | .prod t u, h, π, v => by
      have ih1 := kFlatSer_bits_32_le (enc := enc) (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]) v.1
      have ih2 := kFlatSer_bits_32_le (enc := enc) (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) v.2
      simp only [kFlatSer, kserProd, List.length_append]; omega
  | .sum t _, h, π, .inl a => by
      have ih := kFlatSer_bits_32_le (enc := enc) (w := w) h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]) a
      simp only [kFlatSer, kserSum, List.length_cons]; omega
  | .sum _ u, h, π, .inr b => by
      have ih := kFlatSer_bits_32_le (enc := enc) (w := w) h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]) b
      simp only [kFlatSer, kserSum, List.length_cons]; omega
  | .list _, h, _, _ | .tbl _, h, _, _ => Bool.noConfusion h

private theorem kListBits_32_le_loopT {α : Type} (eb : α → List Bool) (et : α → ℕ)
    (hle : ∀ a, 32 * (eb a).length ≤ 2 * et a) :
    ∀ l : List α, 32 * (kListBits eb l).length ≤ 2 * kListLoopT et l + 30
  | [] => by simp [kListBits, kListLoopT]
  | a :: l => by
      have h1 := hle a; have ih := kListBits_32_le_loopT eb et hle l
      simp only [kListBits, kListLoopT, List.length_cons, List.length_append]; omega

private theorem spqrDirKSer_bits_32_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool)
    (d : (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    32 * ((spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π).bits d).length ≤
      2 * (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π).time d := by
  rcases d with ⟨u, b1, prevs, b2⟩
  have hu := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 ReductionDsl.U32 rfl (π ++ [false]) u
  have hb1 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 (ReductionDsl.B 32) rfl ((π ++ [true]) ++ [false]) b1
  have hb2 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 (ReductionDsl.B 35) rfl (((π ++ [true]) ++ [true]) ++ [true]) b2
  have hp := kListBits_32_le_loopT _ _
    (fun e => kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 spqrPrevEntryT rfl [false] e) prevs
  simp only [spqrDirKSer, kserProd, KSerI.liftLvl, kserListInner, kserListGen, List.length_append]
  omega

private theorem spqrEpochLinkKSer_bits_32_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (π : List Bool)
    (lk : (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote) :
    32 * ((spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π).bits lk).length ≤
      2 * (spqrEpochLinkKSer (ℓ := ℓ) (Pt := Pt) w h13 π).time lk := by
  rcases lk with ⟨d1, d2⟩
  cases d1 with
  | none =>
      cases d2 with
      | none =>
          simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_singleton]
          omega
      | some a2 =>
          have h2 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13 ((π ++ [true]) ++ [false]) a2
          simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_cons, List.length_nil]
          omega
  | some a1 =>
      have h1 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13 ((π ++ [false]) ++ [false]) a1
      cases d2 with
      | none =>
          simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_cons, List.length_nil]
          omega
      | some a2 =>
          have h2 := spqrDirKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13 ((π ++ [true]) ++ [false]) a2
          simp only [spqrEpochLinkKSer, kserProd, kserOpt, List.length_append, List.length_cons]
          omega

private theorem spqrChainAddEpochDomSer_bits_32_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val) (pre : List Bool)
    (x : (sessDomTy ℓ Pt (.spqr .spqrChainAddEpoch)).denote) :
    32 * ((spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).bits x).length ≤
      2 * (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).time x := by
  rcases x with ⟨⟨v0, e0, links, next, e1, params⟩, ep, sec⟩
  have hv0 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 ReductionDsl.U32 rfl ([false] ++ [false]) v0
  have he0 := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 ReductionDsl.U64 rfl (([false] ++ [true]) ++ [false]) e0
  have htail := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13
    (.prod (ReductionDsl.B 32) (.prod ReductionDsl.U64 (.opt spqrParamsT)))
    rfl ((([false] ++ [true]) ++ [true]) ++ [true]) (next, (e1, params))
  have hep := kFlatSer_bits_32_le (enc := aEnc ℓ Pt) (w := w) h13 (.prod ReductionDsl.U64 BV256) rfl [true] (ep, sec)
  have hlk := kListBits_32_le_loopT _ _
    (fun lk => spqrEpochLinkKSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) h13 [false] lk) links
  simp only [spqrChainAddEpochDomSer, KSerI.toNSerI, kserPrefixed, kserProd, spqrChainKSer,
    KSerI.liftLvl, kserListOuter, kserListGen, List.length_append]
  omega

theorem mul_1024_wtStageExtra_le_all_opCap_XQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw0 : 0 < w)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (chalQC : QueryCode I)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let qc := reSampQC f (mkSessQueryCodeAll_opCap hI w hw0 (sessOpAnsCap ℓ) chalQC)
    ∀ (g : J_re.Tag) (x : (J_re.dom g).denote),
      1024 * wtStageExtra (G := W) w bPrim 512 (BR.toQ g x) ≤ qc.XQ g x := by
  intro f J_re BR qc g x
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, h⟩ | (⟨s, h⟩ | g₀)
  · exact nomatch h
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 .ptEnc rfl x ⟨.ptEnc, x⟩ (hbPrim _)
      (ptEncDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x) PK trivial (fun h' => nomatch h')
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.sym o) rfl x
      ⟨.sym o, Computational.Proofs.ReductionDsl.OpQuerySess.symIn ℓ Pt o x⟩ (hbPrim _)
      (symOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x) _
      (adm_noTbl _ (symCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.grp o) rfl x
      ⟨.grp o, Computational.Proofs.ReductionDsl.OpQuerySess.grpIn ℓ Pt o x⟩ (hbPrim _)
      (grpOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o x) _
      (adm_noTbl _ (grpCod_adm o)) (fun h' => by cases o <;> cases h')
  · exact wtStageExtra_1024_le_ser_des (W := W) hw64 .ptDec rfl x ⟨.ptDec, x⟩ (hbPrim _)
      (ptDecDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] x) (.opt PtT) trivial (fun h' => nomatch h')
  · cases o with
    | decEncCheck =>
        exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.curve .decEncCheck) rfl x
          ⟨.curve .decEncCheck, x⟩ (hbPrim _)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .decEncCheck x) .bool trivial (fun h' => nomatch h')
    | checkRatchetKeyOnCurve =>
        exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.curve .checkRatchetKeyOnCurve) rfl x
          ⟨.curve .checkRatchetKeyOnCurve, x⟩ (hbPrim _)
          (curveOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] .checkRatchetKeyOnCurve x) .bool trivial (fun h' => nomatch h')
  · by_cases ho : spqrOpFlat o = true
    · dsimp only [qc, reSampQC, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap,
        OuterDFNativeKitSpqr.mkSessQueryCodeAll, sessOpOfBaseTag]
      simp only [ho, ↓reduceDIte]
      exact wtStageExtra_1024_le_ser_des (W := W) hw64 (.spqr o) ho x
        ⟨.spqr o, Computational.Proofs.ReductionDsl.OpQuerySess.spqrIn ℓ Pt o x⟩ (hbPrim _)
        (spqrFlatOpDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] o ho x) _
        (adm_noTbl _ (spqrCod_adm o)) (fun h' => by cases o <;> cases h')
    · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
      subst ho'
      have hf : spqrOpFlat .spqrChainAddEpoch = false := rfl
      let pq : (sessPrimSpec ℓ Pt).Domain :=
        ⟨.spqr .spqrChainAddEpoch,
          Computational.Proofs.ReductionDsl.OpQuerySess.spqrIn ℓ Pt .spqrChainAddEpoch x⟩
      have hXEq : qc.XQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x =
          2 * (5 + (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).time x + 5) +
            ((BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain)).length +
              sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch)) +
            4 + ndesTD (sLayPt ℓ Pt _ (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))) w
              (sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch)) + 12 := by
        dsimp only [qc, reSampQC, mkSessQueryCodeAll_opCap, mkSessQueryCodeAll_cap,
          OuterDFNativeKitSpqr.mkSessQueryCodeAll, sessOpOfBaseTag, mkCapTagEntry]
        simp only [hf, Bool.false_eq_true, ↓reduceDIte]; rfl
      rw [hXEq]
      have hBR : BR.toQ (.inl ⟨.inr .spqrChainAddEpoch, h⟩) x = .inl pq := rfl
      rw [hBR]; dsimp only [wtStageExtra]
      by_cases hle : primCallWords w bPrim pq ≤ 512
      · have hz : primCallWords w bPrim pq - 512 = 0 := by omega
        rw [hz]; omega
      · have hdiv := primCallWords_le_div hw64 bPrim pq
        have hser := spqrChainAddEpochDomSer_bits_32_le (ℓ := ℓ) (Pt := Pt) (w := w) regQ_ge13 [false] x
        have hbits : (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false]).bits x =
            BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain) :=
          spqrChainAddEpochDomSer_bits w regQ_ge13 [false] x
        rw [hbits] at hser
        have hlenInl : (BitCodec.encode (.inl pq : (sessPrimSpec ℓ Pt + W).Domain)).length =
            (BitCodec.encode pq).length + 1 := rfl
        have hdes := sessCod_cap_16_le_ndesTD (ℓ := ℓ) (Pt := Pt) (w := w) _
          (adm_noTbl _ (spqrCod_adm .spqrChainAddEpoch))
          (sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch)) (fun h' => nomatch h')
        have hb : bPrim pq ≤ sessOpAnsCap ℓ (.spqr .spqrChainAddEpoch) := hbPrim pq
        have hq32 : 32 * ((BitCodec.encode pq).length / 32) ≤ (BitCodec.encode pq).length := Nat.mul_div_le _ 32
        have hb64 : 64 * (bPrim pq / 64) ≤ bPrim pq := Nat.mul_div_le _ 64
        omega
  · rcases s with _ | _ | (_ | _ | _ | _)
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · cases x
      exact wtStageExtra_1024_le_ser_des (W := W) hw64 .samplePt rfl () ⟨.samplePt, ()⟩ (hbPrim _)
        (samplePtDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [false] ()) PtT trivial (fun h' => nomatch h')
  · dsimp only [BR, sessReSampWireBij, Fig8Compile.sessPtWireBij, sessBaseWireBij, wtStageExtra]
    exact Nat.zero_le _

/-! ## §4. `outerSess` Budgets & Master 3-Phase Closers (`dynOuterSess_{df,f8}_phases_closed`) -/

theorem outerSess_wPrimExtra_sum_le {ℓ n_red qep q : ℕ} (hℓ : ℓ < 10 ^ 6) :
    outerSessXI ℓ / 1024 + q * (outerSessXS ℓ n_red q / 1024) + outerSessXF / 1024 ≤
      64 * ratchetCostBudgetN q (qep + 1) + 4 * (q + 1) * (n_red + 1) := by
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 102400000 * (q + 1) ^ 2 ≤ ratchetCostBudgetN q (qep + 1) := by
    unfold ratchetCostBudgetN; rw [hJumps]; norm_num
    nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hXI : outerSessXI ℓ / 1024 ≤ 1024000000 + 67108864 := by dsimp only [outerSessXI]; norm_num; omega
  have hXS : outerSessXS ℓ n_red q / 1024 ≤ n_red + 1024000000 + 4294967296 * (q + 2) := by
    dsimp only [outerSessXS]; norm_num; omega
  have hXF : outerSessXF / 1024 = 32768 := by decide
  have hqXS : q * (outerSessXS ℓ n_red q / 1024) ≤ q * (n_red + 1024000000 + 4294967296 * (q + 2)) :=
    Nat.mul_le_mul_left q hXS
  nlinarith

theorem outerSess_bankCeiling_lt_bankSz {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q + outerSessTS ℓ <
      bankSz w := by
  have hBank := sessionRAMTimeMax_four_mul_lt_bankSize hWin.1 hW
  have hSzEq : sessionBankSize w = bankSz w := rfl
  rw [hSzEq] at hBank
  have hJumps : maxForwardJumps = 25000 := rfl
  have hRatch : 102400000 * (q + 3) ^ 2 ≤ ratchetCostBudgetN (q + 2) (qep + 1) := by
    unfold ratchetCostBudgetN; rw [hJumps]; norm_num
    nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]
  have hTimeGe : 65536 * (102400000 * (q + 3) ^ 2) + 1024 * (q + 3) * (n + 1) ≤
      sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; nlinarith
  have hCeil : Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
      outerSessTS ℓ ≤ 4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) := by
    dsimp only [Hmax, outerHB, outerFB, outerSessTD, outerSessXS, outerSessTS, sessQueryMaxF8]
    have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
    have hqℓ : ℓ * (q + 2) ≤ 1000000 * (q + 2) := Nat.mul_le_mul_right _ hℓ'
    norm_num at *
    nlinarith [Nat.zero_le (q * q), Nat.zero_le (q * n), Nat.zero_le q, Nat.zero_le n,
      Nat.zero_le ℓ, Nat.zero_le (q * ℓ)]
  exact lt_of_le_of_lt hCeil hBank

theorem outerSess_hWidth {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (Hmax (outerHB ℓ n) (outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q) q +
      outerSessTS ℓ) :=
  lt_of_lt_of_le (outerSess_bankCeiling_lt_bankSz hWin hℓ hW)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem outerSess_hQMaxFit {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fits w (n + 4) := by
  refine fits_mono ?_ (outerSess_hWidth hWin hℓ hW)
  dsimp only [Hmax, outerHB, outerFB, sessQueryMaxF8]; omega

private theorem compileRedB_nativeRC_tEq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec S G}
    {rIn aIn aOut out : Ty S} (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : ℕ) :
    let Tr := compileRedB B w E EC R (nativeRC E EC R cc FB HB dst xI xS xF)
    Tr.tInit = (1 + (cc.tD + 5)) + (B * R.init.cost + xI) + (7 + (2 + cc.tS)) + 1 ∧
    Tr.tStep = (cc.tD + 5) + (B * R.handle.cost + xS) + (7 + (2 + cc.tS)) + 1 ∧
    Tr.tFin = (cc.tD + 5) + (B * R.finish.cost + xF) + (3 + (2 + cc.tS)) + 1 :=
  ⟨rfl, rfl, rfl⟩

private theorem compileRedB_nativeRC_tGe {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec S G}
    {rIn aIn aOut out : Ty S} (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : ℕ) :
    let rc := nativeRC E EC R cc FB HB dst xI xS xF
    let Tr := compileRedB B w E EC R rc
    rc.init.tPre + (B * R.init.cost + xI) + rc.init.tSuf + 1 ≤ Tr.tInit ∧
    rc.step.tPre + (B * R.handle.cost + xS) + rc.step.tSuf + 1 ≤ Tr.tStep ∧
    rc.fin.tPre + (B * R.finish.cost + xF) + rc.fin.tSuf + 1 ≤ Tr.tFin :=
  ⟨le_rfl, le_rfl, le_rfl⟩

theorem outerSess_totalTime_le_std {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hcI : (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).init.cost ≤ 2 ^ 34 * (q + 2))
    (hcS : (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).handle.cost ≤ 2 ^ 34 * (q + 2))
    (hcF : (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).finish.cost ≤ 2 ^ 34 * (q + 2)) :
    let T := compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc R
    T.tInit + q * T.tStep + T.tFin ≤
      65536 * ratchetCostBudgetN q (qep + 1) + 8 * 2 ^ 40 * (q + 3) ^ 2 +
        2 ^ 24 * (q + 2) * (ℓ + 1) + 1024 * (q + 1) * (n + 1) + 1024 := by
  intro T
  obtain ⟨htI, htS, htF⟩ := compileRedB_nativeRC_tEq 35 w
    (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w))
    (sessBaseExtCodeC w hw0 qc) (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    (dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n) (outerSessTS ℓ))
    (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF
  change T.tInit = _ at htI; change T.tStep = _ at htS; change T.tFin = _ at htF
  rw [htI, htS, htF]
  have h35I : 35 * (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).init.cost ≤ 2 ^ 40 * (q + 2) := by
    have := Nat.mul_le_mul_left 35 hcI; norm_num at this ⊢; omega
  have h35S : 35 * (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).handle.cost ≤ 2 ^ 40 * (q + 2) := by
    have := Nat.mul_le_mul_left 35 hcS; norm_num at this ⊢; omega
  have h35F : 35 * (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R).finish.cost ≤ 2 ^ 40 * (q + 2) := by
    have := Nat.mul_le_mul_left 35 hcF; norm_num at this ⊢; omega
  dsimp only [dynSessPhaseCodecCode, outerSessTD, outerSessTS, outerSessXI, outerSessXS, outerSessXF]
  norm_num
  nlinarith [Nat.zero_le (ratchetCostBudgetN q (qep + 1)), Nat.zero_le (q * n),
    Nat.zero_le (q * ℓ), Nat.zero_le (q * q), Nat.zero_le q, Nat.zero_le n, Nat.zero_le ℓ,
    Nat.mul_le_mul_left q h35S]

private theorem outerSess_phases_haltStep_tight {ℓ w qCap q tD tS FB HB dst xI xS xF Δ B bankSize : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (cc : CodecCode (atomicSig ℓ Pt))
    (hccEq : cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool = boolPhaseDesCode ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.desLen .bool = boolPhaseDesLen ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.des (e2eSessionCodec ℓ Pt).Q =
        smQTPhaseDesCode ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.desLen (e2eSessionCodec ℓ Pt).Q =
        smQTPhaseDesLen ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.ser .unit = unitPhaseSerCode ℓ Pt w ∧
      cc.serLen .unit = unitPhaseSerLen ℓ Pt w ∧
      cc.ser .bool = boolPhaseSerCode ℓ Pt w ∧
      cc.serLen .bool = boolPhaseSerLen ℓ Pt w ∧
      cc.ser (e2eSessionCodec ℓ Pt).R = smRTSerCode ℓ Pt w FB ∧
      cc.serLen (e2eSessionCodec ℓ Pt).R = smRTSerLen ℓ Pt w)
    (hrIn : Fig8InitDesSpec ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc rIn)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (x : rIn.denote) (Q_in : (SessG ℓ).Domain → Prop)
    (hQin : ∀ t, Q_in t → (BitCodec.encode t).length ≤ qCap)
    (hQMaxFit : Fits w (qCap + 4)) (htD_bool : w + 72 ≤ tD)
    (htD : 4 + leftTagTD65 (smQTagLay ℓ Pt) w qCap ≤ tD) (htS_min : 142 ≤ tS)
    (hFB1 : FB + 1 < HB) (hHB512 : 513 ≤ HB) (hHBq : qCap + 1 ≤ HB)
    (hB : Hmax HB Δ q + tS ≤ B) (hBank : B ≤ bankSize) (hWH : Fits w (Hmax HB Δ q + tS))
    {ιC : Type} {W_chal : OracleSpec ιC}
    [BitCodec W_chal.Domain] [BitCodec (Σ q' : W_chal.Domain, W_chal.Range q')] :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    let T_re := compileRedB 35 w E EC_re R_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF)
    ∀ (Ans : AnsPred J_re) (e : WireIso (wireSpec J_re) W_chal) (ansW : W_chal.Domain → ℕ),
      ShortAnsNonemptyAt W_chal ansW →
      ExtOKCHaltOn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ))
        (fun _ => True) w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re →
      LayoutOK FB HB dst (compReq E EC_re R_re.init) →
      LayoutOK FB HB dst (compReq E EC_re R_re.handle) →
      LayoutOK FB HB dst (compReq E EC_re R_re.finish) →
      tD + (35 * R_re.init.cost + xI) ≤ Δ →
      tD + (35 * R_re.handle.cost + xS) ≤ Δ →
      tD + (35 * R_re.finish.cost + xF) ≤ Δ →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [rIn] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI) (_ : XI (.cons x .nil) ≤ xI)
        (XS : Env [R_re.σ, (e2eSessionCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
        (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ xS)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ xF),
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        smRTFitsTS ℓ Pt tS t v.1) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      ∀ {tInit tHandle tFinish qInit qHandle qFinish : ℕ}
        {PostInit : List Bool → R_re.σ.denote → Prop}
        {PostStep : List Bool → List Bool → R_re.σ.denote → R_re.σ.denote → Prop}
        {PostFin : List Bool → R_re.σ.denote → List Bool → Prop},
      RAMPhaseRawHaltsAt W_chal w RAMMacros.none T_re.initP tInit qInit ansW
        (fun out snap => ∃ s, PostInit out s ∧
          (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q snap s ∧ Reach q s))
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) →
      (∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_ : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s)
          {bs : List Bool} (_ : ∃ t : (SessG ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t),
        RAMPhaseRawHaltsAt W_chal w RAMMacros.none T_re.handleP tHandle qHandle ansW
          (fun out snap' => ∃ s', PostStep bs out s s' ∧
            (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap' s' ∧ Reach k s')) snap bs) →
      (∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_ : InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s)
          {bs : List Bool} (_ : ∃ b : Bool, bs = BitCodec.encode b),
        RAMPhaseRawHaltsAt W_chal w RAMMacros.none T_re.finishP tFinish qFinish ansW
          (fun out _ => PostFin bs s out) snap bs) →
      let InvT := fun k snap s =>
        (InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s ∧ Reach k s) ∧ ∀ a ∈ snap.touched, a < B
      RAMPhaseHaltsStepAt W_chal w T_re.initP tInit qInit bankSize ansW
        (fun s => ∀ a ∈ s, a < bankSize) (fun out snap => ∃ s, PostInit out s ∧ InvT q snap s)
        (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
      (∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_ : InvT (k + 1) snap s) {bs : List Bool}
          (_ : ∃ t : (SessG ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t),
        RAMPhaseHaltsStepAt W_chal w T_re.handleP tHandle qHandle bankSize ansW
          (fun s => ∀ a ∈ s, a < bankSize)
          (fun out snap' => ∃ s', PostStep bs out s s' ∧ InvT k snap' s') snap bs) ∧
      (∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote}
          (_ : InvT k snap s) {bs : List Bool} (_ : ∃ b : Bool, bs = BitCodec.encode b),
        RAMPhaseHaltsStepAt W_chal w T_re.finishP tFinish qFinish bankSize ansW
          (fun s => ∀ a ∈ s, a < bankSize) (fun out _ => PostFin bs s out) snap bs) := by
  intro hw0 f J J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re R_re T_re Ans e ansW hNE hEC hLI hLS hLF hΔI hΔS hΔF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le hOutM hFitsI hFitsS hFitsF
    tInit tHandle tFinish qInit qHandle qFinish PostInit PostStep PostFin hInitH hStepH hFinH InvT
  obtain ⟨htDEq, htSEq, hdesB, hdesLenB, hdesQ, hdesLenQ, hserU, hserLenU, hserB, hserLenB,
    hserR, hserLenR⟩ := hccEq
  have hw3 : 3 ≤ w := le_trans (by decide : 3 ≤ 64) hWin.1
  let P_wire := ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)
  have hROps := reSamp_liftSessBaseRed_redOps_spqrSplit f hOps
  have hGenI := compileComp_sessSpqrExtCode_ok35HT P_wire hWin EC_re hEC hXI hROps.1 (queriesIn_true R_re.init)
  have hGenS := compileComp_sessSpqrExtCode_ok35HT P_wire hWin EC_re hEC hXS hROps.2.1 (queriesIn_true R_re.handle)
  have hGenF := compileComp_sessSpqrExtCode_ok35HT P_wire hWin EC_re hEC hXF hROps.2.2 (queriesIn_true R_re.finish)
  have hWH' : Fits w (Hmax HB Δ q + cc.tS) := htSEq ▸ hWH
  have hB' : Hmax HB Δ q + cc.tS ≤ B := htSEq ▸ hB
  have hdstB : FB + dst < B := by have hHB_lt : HB < B := by unfold Hmax at hB; omega
                                  have hfb := hLI.2.2; omega
  refine nativeRC_phases_haltStep_of_raw_halts W_chal hw0 hNE hBank hInitH ?_ hStepH ?_ hFinH ?_
  · have hFit512 : Fits w 512 := lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
    have hInI : InOK w HB (BitCodec.encode x) := inOK_of_len_le_34 hw0 (hrIn.enc_len_le x) hFit512 hHB512
    have hDesI := hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none
      (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).init R_re.init) 1 HB
      (blockAt_initN_des w E EC_re R_re cc FB HB dst xI xS xF)
    have hlI := hGenI.1 [1] dst (1 + cc.desLen rIn + 5)
    have hblkSI := blockAt_initN_ser w E EC_re R_re cc FB HB dst xI xS xF hlI
    rw [hserU] at hblkSI
    have hSerI : ∀ lo, SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).init R_re.init)
        (1 + cc.desLen rIn + 5 + compLen E EC_re R_re.init + 7 + 2) (cc.serLen .unit) lo
        (Hmax HB Δ q) cc.tS .unit (fun _ => True) (fun _ => True) (fun bs u => bs = BitCodec.encode u) := by
      intro _; rw [hserLenU]; exact fig8SmSer_unit_serNatOKPT hw0 (by rw [htSEq]; omega) hblkSI
    have hDSI := desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc FB HB
      dst xI xS xF Δ q (35 * R_re.init.cost + xI) hlI (fun bs v => bs = BitCodec.encode v)
      (fun _ => ()) (fun bs u => bs = BitCodec.encode u) hWH' hLI (htDEq ▸ hΔI) hDesI.1
      (hSerI HB).toSerNatOKP (fun _ _ _ => rfl) (BitCodec.encode x) x hInI rfl
    intro outBits c_end
    exact nativeRC_init_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q hB' hWH' hLI
      (htDEq ▸ hΔI) hDSI hInI rfl hDesI (fun _ _ => trivial) (hSerI 0) hXI_le hGenI hFitsI tInit hdstB
  · intro k hk snap s ⟨hinv, hR⟩ htch bs ⟨t, ht, hbs⟩; subst hbs
    have hInS : InOK w HB (BitCodec.encode t) :=
      inOK_of_len_le_34 hw0 (hQin t ht) (fits_mono (by have := hQin t ht; omega) hQMaxFit) hHBq
    have hblkDS := blockAt_stepN_des w E EC_re R_re cc FB HB dst xI xS xF
    rw [hdesQ] at hblkDS
    have hDesS0 := smQT_phaseDesOKT_tight (spec := wireSpec J_re) hw3 hPt RAMMacros.none
      (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle) 0 HB cc.tD
      (fun bs' vR => ∃ t' : (SessG ℓ).Domain, Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (e2eSessionCodec ℓ Pt).qenc t')
      (fun bs' vR ⟨t', ht', hbs', hvR⟩ => by
        have hl' := hQin t' ht'
        refine ⟨t', hbs', hvR, fits_mono (by rw [hbs']; omega) hQMaxFit, ?_⟩
        rw [htDEq, hbs']
        have : leftTagTD65 (smQTagLay ℓ Pt) w (BitCodec.encode t').length ≤ leftTagTD65 (smQTagLay ℓ Pt) w qCap := by
          unfold leftTagTD65; omega
        omega)
      (by rw [htDEq]; omega) hblkDS
    have hDesS : DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        0 (cc.desLen (e2eSessionCodec ℓ Pt).Q) HB cc.tD (e2eSessionCodec ℓ Pt).Q
        (fun bs' vR => ∃ t' : (SessG ℓ).Domain, Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (e2eSessionCodec ℓ Pt).qenc t') := by
      rw [hdesLenQ]; exact hDesS0
    have hlS := hGenS.1 [0, 1] dst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5)
    have hblkSS := blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS
    rw [hserR] at hblkSS
    have hSerS0 : SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
        (cc.serLen (e2eSessionCodec ℓ Pt).R) 0 (Hmax HB Δ q) cc.tS (e2eSessionCodec ℓ Pt).R
        (smRTFitsTS ℓ Pt cc.tS t)
        (fun c => HB ≤ c.data.regs regHp ∧
          Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem (e2eSessionCodec ℓ Pt).Q
            ((e2eSessionCodec ℓ Pt).qenc t) (c.data.mem (FB + 1)))
        (fun bs' r => bs' = (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r)) := by
      rw [hserLenR]; exact smRT_serNatOKPT_zero hw3 FB _ HB (Hmax HB Δ q) cc.tS hFB1 t hblkSS
    have hSerSHB : SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
        (cc.serLen (e2eSessionCodec ℓ Pt).R) HB (Hmax HB Δ q) cc.tS (e2eSessionCodec ℓ Pt).R
        (smRTFitsTS ℓ Pt cc.tS t)
        (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem (e2eSessionCodec ℓ Pt).Q
          ((e2eSessionCodec ℓ Pt).qenc t) (c.data.mem (FB + 1)))
        (fun bs' r => bs' = (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r)) := by
      rw [hserLenR]; exact smRT_serNatOKPT hw3 FB _ HB (Hmax HB Δ q) cc.tS hFB1 t hblkSS
    have hDSS := desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.handle.cost + xS) hlS
      (fun bs' vR => ∃ t' : (SessG ℓ).Domain, Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (e2eSessionCodec ℓ Pt).qenc t')
      ((e2eSessionCodec ℓ Pt).rdec t) ((gameOf (SessG ℓ)).decR t) (smRTFitsTS ℓ Pt cc.tS t)
      (fun bs' r => bs' = (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r))
      hWH' hLS (htDEq ▸ hΔS) hDesS.1 k hk snap s hinv (BitCodec.encode t) ((e2eSessionCodec ℓ Pt).qenc t)
      hInS ⟨t, ht, rfl, rfl⟩ (fun v hv => htSEq ▸ hOutM k t s hk ht hR v hv)
      hSerSHB.toSerNatOKP (fun bs' v _ hbs' => hbs' ▸ smRT_decR t v.1)
    intro outBits c_end
    exact nativeRC_handle_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q hB' hWH'
      hLS (htDEq ▸ hΔS) hk ⟨hinv, htch⟩ hDSS hInS ⟨t, ht, rfl, rfl⟩ hDesS
      (fun c ⟨hHBc, hRc⟩ => by obtain ⟨_, _, eHp, _, _, _, eMem⟩ := serPreCode_exec c; exact ⟨eHp ▸ hHBc, eHp ▸ eMem ▸ hRc⟩)
      (fun c hRc hHBc => by obtain ⟨_, _, eHp, _, eMem⟩ := pairLoadCode_exec dst c; exact ⟨eHp ▸ hHBc, eHp ▸ eMem ▸ hRc⟩)
      (fun v hv => htSEq ▸ hOutM k t s hk ht hR v hv)
      hSerS0 (hXS_le k t s hk ht hR) hGenS (hFitsS k t s hk ht hR) tHandle hdstB
  · intro k hk snap s ⟨hinv, hR⟩ htch bs ⟨b, hbs⟩; subst hbs
    have hInF : InOK w HB (BitCodec.encode b) :=
      inOK_of_len_le_34 (n := 1) hw0 (by rw [encode_bool_length]) (fits_one hw0) (by omega)
    have hblkDF := blockAt_finN_des w E EC_re R_re cc FB HB dst xI xS xF
    rw [hdesB] at hblkDF
    have hDesF0 := boolPhaseDesOKT (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
      0 HB cc.tD (htDEq ▸ htD_bool) hblkDF
    have hDesF : DesOKT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
        0 (cc.desLen .bool) HB cc.tD .bool (fun bs' b' => bs' = BitCodec.encode b') := by
      rw [hdesLenB]
      exact ⟨fun bs' b' hbs' => hDesF0.1 bs' b' (by cases b' <;> exact hbs'),
        fun bs' b' hbs' => hDesF0.2 bs' b' (by cases b' <;> exact hbs')⟩
    have hlF := hGenF.1 [0, 1] dst (cc.desLen .bool + 5)
    have hblkSF := blockAt_finN_ser w E EC_re R_re cc FB HB dst xI xS xF hlF
    rw [hserB] at hblkSF
    have hSerF : ∀ lo, SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re (nativeRC E EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
        (cc.desLen .bool + 5 + compLen E EC_re R_re.finish + 3 + 2) (cc.serLen .bool) lo
        (Hmax HB Δ q) cc.tS .bool (fun _ => True) (fun _ => True) (fun bs' v => bs' = BitCodec.encode v) := by
      intro _; rw [hserLenB]; exact fig8SmSer_bool_serNatOKPT hw0 (htSEq ▸ htS_min) hblkSF
    have hDSF := desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.finish.cost + xF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH' hLF (htDEq ▸ hΔF) hDesF.1 k hk snap s hinv
      (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) (hSerF HB).toSerNatOKP
      (fun bs' v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)
    intro outBits c_end
    exact nativeRC_finish_touched_lt e ansW E EC_re R_re cc FB HB dst xI xS xF Δ q hB' hWH' hLF
      (htDEq ▸ hΔF) hk ⟨hinv, htch⟩ hDSF hInF rfl hDesF (fun _ _ => trivial) (hSerF 0)
      (hXF_le k s b hk hR) hGenF (hFitsF k s b hk hR) tFinish hdstB

attribute [local irreducible]
  Computational.Proofs.WordRAM.Native.SessLayPt.sLayPtDesCode
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.sLayPtDesCodeCap
  Computational.Proofs.WordRAM.Compile.QueryGN.codeQueryN
  Computational.Proofs.WordRAM.Session.Fig8ChallCodecs.codeQueryNPost
  mkSessQueryCodeAll_opCap
  dfChalQC_tight
  f8ChalQC_tight35
  sessSpqrExtCode
  atomicSpqrStateSplitTbl

/-- Compact 3-phase satisfaction predicate for outer `SessG ℓ` transducers. -/
@[expose] def OuterSessPhaseTriple {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW) [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
    (ansG_in : (SessG ℓ).Domain → ℕ) (ansG_out : W.Domain → ℕ)
    (Q_init Q_step Q_fin : PhaseQSpec)
    (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
    (Q_in : (SessG ℓ).Domain → Prop)
    (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
    (qBufOK : ℕ → List Bool → Prop) (T : OracleRAMTransducer) : Prop :=
  ∃ Inv : ℕ → RAMSnapshot T.r → Prop,
    (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.initP T.tInit Q_init.qTotal
      (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
      (fun aBits snap₀ => BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv q snap₀)
      (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
     RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w qBufOK T.initP T.tInit
      (ansBudgetSum bPrim ansG_out) (RAMSnapshot.empty T.r) (BitCodec.encode x) ∧
     StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.initP T.tInit Q_init
      (RAMSnapshot.empty T.r) (BitCodec.encode x)) ∧
    (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv (fuel + 1) snap →
      ∀ gq : (SessG ℓ).Domain, Q_in gq →
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.handleP T.tStep Q_step.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun outBits snap' =>
            outBits.length ≤ ansG_in gq ∧
            BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ :
              Σ q', (SessG ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
            ansPredIn gq ((gameOf (SessG ℓ)).decR gq outBits) ∧ Inv fuel snap')
          snap (BitCodec.encode gq) ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w qBufOK T.handleP T.tStep
          (ansBudgetSum bPrim ansG_out) snap (BitCodec.encode gq) ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.handleP T.tStep
          Q_step snap (BitCodec.encode gq)) ∧
    (∀ (fuel : ℕ) (snap : RAMSnapshot T.r), Inv fuel snap →
      ∀ b : Bool,
        RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + W) w T.finishP T.tFin Q_fin.qTotal
          (bankSz w) (ansBudgetSum bPrim ansG_out) (fun s => ∀ a ∈ s, a < bankSz w)
          (fun _ _ => True) snap [b] ∧
        RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + W) w qBufOK T.finishP T.tFin
          (ansBudgetSum bPrim ansG_out) snap [b] ∧
        StagePhaseQBound (sessPrimSpec ℓ Pt) W w bPrim ansG_out T.finishP T.tFin
          Q_fin snap [b])

private theorem outerSess_desSerOKG_bundles {ℓ w qCap q tD tS FB HB dst xI xS xF Δ : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {O : Ops (atomicSig ℓ Pt)} {ιJ : Type} {T_J : OracleSpec ιJ} {J_re : Iface (atomicSig ℓ Pt) T_J}
    [BitCodec (Σ g : J_re.Tag, (J_re.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : J_re.Tag, (J_re.dom g).denote), (wireSpec J_re).Range q')]
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (E : ExtCode O) (EC_re : ExtCodeC O J_re)
    (R_re : CostedReduction O J_re (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (cc : CodecCode (atomicSig ℓ Pt))
    (hccEq : cc.tD = tD ∧ cc.tS = tS ∧
      cc.des .bool = boolPhaseDesCode ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.desLen .bool = boolPhaseDesLen ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.des (e2eSessionCodec ℓ Pt).Q =
        smQTPhaseDesCode ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.desLen (e2eSessionCodec ℓ Pt).Q =
        smQTPhaseDesLen ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) ∧
      cc.ser .unit = unitPhaseSerCode ℓ Pt w ∧
      cc.serLen .unit = unitPhaseSerLen ℓ Pt w ∧
      cc.ser .bool = boolPhaseSerCode ℓ Pt w ∧
      cc.serLen .bool = boolPhaseSerLen ℓ Pt w ∧
      cc.ser (e2eSessionCodec ℓ Pt).R = smRTSerCode ℓ Pt w FB ∧
      cc.serLen (e2eSessionCodec ℓ Pt).R = smRTSerLen ℓ Pt w)
    (hrIn : Fig8InitDesSpec ℓ Pt w (Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1) cc rIn)
    (Ans : AnsPred J_re) (hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re)
    (x : rIn.denote) (Q_in : (SessG ℓ).Domain → Prop)
    (hQin : ∀ t, Q_in t → (BitCodec.encode t).length ≤ qCap)
    (hQMaxFit : Fits w (qCap + 4)) (htD_bool : w + 72 ≤ tD)
    (htD : 4 + leftTagTD65 (smQTagLay ℓ Pt) w qCap ≤ tD) (htS_min : 142 ≤ tS)
    (hFB1 : FB + 1 < HB) (hHB512 : 513 ≤ HB) (hHBq : qCap + 1 ≤ HB)
    (hWH : Fits w (Hmax HB Δ q + tS))
    (hLI : LayoutOK FB HB dst (compReq E EC_re R_re.init))
    (hLS : LayoutOK FB HB dst (compReq E EC_re R_re.handle))
    (hLF : LayoutOK FB HB dst (compReq E EC_re R_re.finish))
    (hΔI : tD + (35 * R_re.init.cost + xI) ≤ Δ)
    (hΔS : tD + (35 * R_re.handle.cost + xS) ≤ Δ)
    (hΔF : tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (Reach : ℕ → R_re.σ.denote → Prop)
    {XI : Env [rIn] → ℕ} (hXI : CompXB Ans E EC_re R_re.init XI)
    {XS : Env [R_re.σ, (e2eSessionCodec ℓ Pt).Q] → ℕ} (hXS : CompXB Ans E EC_re R_re.handle XS)
    {XF : Env [R_re.σ, .bool] → ℕ} (hXF : CompXB Ans E EC_re R_re.finish XF)
    (hOutM : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      smRTFitsTS ℓ Pt tS t v.1) :
    let rc_re := nativeRC E EC_re R_re cc FB HB dst xI xS xF
    DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.init
      (compilePhase w E EC_re rc_re.init R_re.init) (compLen E EC_re R_re.init)
      (35 * R_re.init.cost + xI) (RAMSnapshot.empty numRegs) (BitCodec.encode x) R_re.init
      (.cons x .nil) id (fun p z => (() = z.1) ∧ InvN w (aEnc ℓ Pt) HB Δ q R_re.σ q p.2 z.2) ∧
    (∀ (k : ℕ) (_ : k < q) (snap : RAMSnapshot numRegs) (s : R_re.σ.denote),
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ (k + 1) snap s → Reach (k + 1) s →
      ∀ (t : (SessG ℓ).Domain), Q_in t →
        DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.step
          (compilePhase w E EC_re rc_re.step R_re.handle) (compLen E EC_re R_re.handle)
          (35 * R_re.handle.cost + xS) snap (BitCodec.encode t) R_re.handle
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) id
          (fun p v => p.1 = (OracleRangeCodec.codec (G := SessG ℓ) t).encode
              ((e2eSessionCodec ℓ Pt).rdec t v.1) ∧
            InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k p.2 v.2)) ∧
    (∀ (k : ℕ) (_ : k ≤ q) (snap : RAMSnapshot numRegs) (s : R_re.σ.denote),
      InvN w (aEnc ℓ Pt) HB Δ q R_re.σ k snap s → ∀ (b : Bool),
        DesSerOKG J_re w RAMMacros.none (aEnc ℓ Pt) Ans rc_re.fin
          (compilePhase w E EC_re rc_re.fin R_re.finish) (compLen E EC_re R_re.finish)
          (35 * R_re.finish.cost + xF) snap (BitCodec.encode b) R_re.finish
          (.cons s (.cons b .nil)) id (fun p o => (nativeWire false).decodeOut p.1 = o)) := by
  intro rc_re
  obtain ⟨htDEq, htSEq, hdesB, hdesLenB, hdesQ, hdesLenQ, hserU, hserLenU, hserB, hserLenB,
    hserR, hserLenR⟩ := hccEq
  have hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 64) hWin.1
  have hw3 : 3 ≤ w := le_trans (by decide : 3 ≤ 64) hWin.1
  have hWH' : Fits w (Hmax HB Δ q + cc.tS) := htSEq ▸ hWH
  have hFit512 : Fits w 512 := lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
  refine ⟨?_, ?_, ?_⟩
  · have hInI : InOK w HB (BitCodec.encode x) := inOK_of_len_le_34 hw0 (hrIn.enc_len_le x) hFit512 hHB512
    have hDesI := hrIn.desOKT (spec := wireSpec J_re) RAMMacros.none
      (compilePhase w E EC_re rc_re.init R_re.init) 1 HB (blockAt_initN_des w E EC_re R_re cc FB HB dst xI xS xF)
    have hlI := (hGen.init hXI).1 [1] dst (1 + cc.desLen rIn + 5)
    have hblkSI := blockAt_initN_ser w E EC_re R_re cc FB HB dst xI xS xF hlI
    rw [hserU] at hblkSI
    have hSerIHB : SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.init R_re.init)
        (1 + cc.desLen rIn + 5 + compLen E EC_re R_re.init + 7 + 2) (cc.serLen .unit) HB
        (Hmax HB Δ q) cc.tS .unit (fun _ => True) (fun _ => True) (fun bs u => bs = BitCodec.encode u) := by
      rw [hserLenU]; exact fig8SmSer_unit_serNatOKPT hw0 (by rw [htSEq]; omega) hblkSI
    exact desSerOKG_of_desSerOK (Ans := Ans) (cm := R_re.init)
      (desSerOK_nativeRC_init_34 w hw0 RAMMacros.none (aEnc ℓ Pt) E EC_re R_re cc FB HB
        dst xI xS xF Δ q (35 * R_re.init.cost + xI) hlI (fun bs v => bs = BitCodec.encode v)
        (fun _ => ()) (fun bs u => bs = BitCodec.encode u) hWH' hLI (htDEq ▸ hΔI) hDesI.1
        hSerIHB.toSerNatOKP (fun _ _ _ => rfl) (BitCodec.encode x) x hInI rfl)
  · intro k hk snap s hinv hR t ht
    have hInS : InOK w HB (BitCodec.encode t) :=
      inOK_of_len_le_34 hw0 (hQin t ht) (fits_mono (by have := hQin t ht; omega) hQMaxFit) hHBq
    have hblkDS := blockAt_stepN_des w E EC_re R_re cc FB HB dst xI xS xF
    rw [hdesQ] at hblkDS
    have hDesS0 := smQT_phaseDesOKT_tight (spec := wireSpec J_re) hw3 hPt RAMMacros.none
      (compilePhase w E EC_re rc_re.step R_re.handle) 0 HB cc.tD
      (fun bs' vR => ∃ t' : (SessG ℓ).Domain, Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (e2eSessionCodec ℓ Pt).qenc t')
      (fun bs' vR ⟨t', ht', hbs', hvR⟩ => by
        have hl' := hQin t' ht'
        refine ⟨t', hbs', hvR, fits_mono (by rw [hbs']; omega) hQMaxFit, ?_⟩
        rw [htDEq, hbs']
        have : leftTagTD65 (smQTagLay ℓ Pt) w (BitCodec.encode t').length ≤ leftTagTD65 (smQTagLay ℓ Pt) w qCap := by
          unfold leftTagTD65; omega
        omega)
      (by rw [htDEq]; omega) hblkDS
    have hDesS : DesOK (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.step R_re.handle) 0 (cc.desLen (e2eSessionCodec ℓ Pt).Q) HB cc.tD
        (e2eSessionCodec ℓ Pt).Q
        (fun bs' vR => ∃ t' : (SessG ℓ).Domain, Q_in t' ∧ bs' = BitCodec.encode t' ∧ vR = (e2eSessionCodec ℓ Pt).qenc t') := by
      rw [hdesLenQ]; exact hDesS0.1
    have hlS := (hGen.handle hXS).1 [0, 1] dst (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5)
    have hblkSS := blockAt_stepN_ser w E EC_re R_re cc FB HB dst xI xS xF hlS
    rw [hserR] at hblkSS
    have hSerSHB : SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.step R_re.handle)
        (cc.desLen (e2eSessionCodec ℓ Pt).Q + 5 + compLen E EC_re R_re.handle + 7 + 2)
        (cc.serLen (e2eSessionCodec ℓ Pt).R) HB (Hmax HB Δ q) cc.tS (e2eSessionCodec ℓ Pt).R
        (smRTFitsTS ℓ Pt cc.tS t)
        (fun c => Repr w (aEnc ℓ Pt) HB (c.data.regs regHp) c.data.mem (e2eSessionCodec ℓ Pt).Q
          ((e2eSessionCodec ℓ Pt).qenc t) (c.data.mem (FB + 1)))
        (fun bs' r => bs' = (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r)) := by
      rw [hserLenR]; exact smRT_serNatOKPT hw3 FB _ HB (Hmax HB Δ q) cc.tS hFB1 t hblkSS
    exact desSerOKG_nativeRC_handle_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.handle.cost + xS) hlS _
      (fun r => (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r)) id
      (smRTFitsTS ℓ Pt cc.tS t)
      (fun bs' r => bs' = (OracleRangeCodec.codec (G := SessG ℓ) t).encode ((e2eSessionCodec ℓ Pt).rdec t r))
      hWH' hLS (htDEq ▸ hΔS) hDesS k hk snap s hinv (BitCodec.encode t) ((e2eSessionCodec ℓ Pt).qenc t)
      hInS ⟨t, ht, rfl, rfl⟩ (fun v hv => htSEq ▸ hOutM k t s hk ht hR v hv)
      hSerSHB.toSerNatOKP (fun _ _ _ hbs' => hbs')
  · intro k hk snap s hinv b
    have hInF : InOK w HB (BitCodec.encode b) :=
      inOK_of_len_le_34 (n := 1) hw0 (by rw [encode_bool_length]) (fits_one hw0) (by omega)
    have hblkDF := blockAt_finN_des w E EC_re R_re cc FB HB dst xI xS xF
    rw [hdesB] at hblkDF
    have hDesF0 := boolPhaseDesOKT (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      (compilePhase w E EC_re rc_re.fin R_re.finish) 0 HB cc.tD (htDEq ▸ htD_bool) hblkDF
    have hDesF : DesOK (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.fin R_re.finish) 0 (cc.desLen .bool) HB cc.tD .bool
        (fun bs' b' => bs' = BitCodec.encode b') := by
      rw [hdesLenB]; exact fun bs' b' hbs' => hDesF0.1 bs' b' (by cases b' <;> exact hbs')
    have hlF := (hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)
    have hblkSF := blockAt_finN_ser w E EC_re R_re cc FB HB dst xI xS xF hlF
    rw [hserB] at hblkSF
    have hSerFHB : SerNatOKPT (spec := wireSpec J_re) w RAMMacros.none (aEnc ℓ Pt)
        (compilePhase w E EC_re rc_re.fin R_re.finish)
        (cc.desLen .bool + 5 + compLen E EC_re R_re.finish + 3 + 2) (cc.serLen .bool) HB
        (Hmax HB Δ q) cc.tS .bool (fun _ => True) (fun _ => True) (fun bs' v => bs' = BitCodec.encode v) := by
      rw [hserLenB]; exact fig8SmSer_bool_serNatOKPT hw0 (htSEq ▸ htS_min) hblkSF
    exact desSerOKG_nativeRC_finish_34 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re cc
      FB HB dst xI xS xF Δ q (35 * R_re.finish.cost + xF) hlF
      (fun bs' b' => bs' = BitCodec.encode b') (nativeWire false).decodeOut (fun _ => True)
      (fun bs' v => bs' = BitCodec.encode v) hWH' hLF (htDEq ▸ hΔF) hDesF k hk snap s hinv
      (BitCodec.encode b) b hInF rfl (fun _ _ => trivial) hSerFHB.toSerNatOKP
      (fun _ v _ hbs' => hbs' ▸ nativeWire_decodeOut_eq lawfulBitCodec_bool false v)

private theorem dynOuterSess_phases_closed_gen {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    [OracleRangeCodec W]
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp I) (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ} {ansG_in : (SessG ℓ).Domain → ℕ}
    (hansG_in : ∀ gq, sessionGameAnsBound ℓ qep n ≤ ansG_in gq)
    {ansG_out : W.Domain → ℕ} :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    letI := BR.domCodec; letI := BR.pairCodec
    let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    let T := compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc R
    let e := WireIso.ofBij BR
    let ansW := ansBudgetSum bPrim ansG_out
    let Q_init : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.init
        qGame := Comp.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.init
        bPrimWords := 512, wPrimExtra := outerSessXI ℓ / 1024 }
    let Q_step : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.handle
        qGame := Comp.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.handle
        bPrimWords := 512, wPrimExtra := outerSessXS ℓ n q / 1024 }
    let Q_fin : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.finish
        qGame := Comp.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.finish
        bPrimWords := 512, wPrimExtra := outerSessXF / 1024 }
    ∀ (Ans A₀ : AnsPred J_re)
      (clFn : (g : J_re.Tag) → (J_re.dom g).denote → (J_re.cod g).denote → (J_re.cod g).denote),
      ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + W) ansW →
      (∀ g x' y', ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x'⟩ y' → A₀ g x' y') →
      (∀ g x' y', A₀ g x' y' → Ans g x' (clFn g x' y')) →
      (∀ (g : J_re.Tag) x' y', isNonChalTag g → (A₀ g x' y' ↔ Ans g x' y')) →
      (∀ (g : J_re.Tag) x' y', isNonChalTag g → clFn g x' y' = y') →
      QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        w RAMMacros.none (aEnc ℓ Pt) Ans 35 (fun _ => True) (reSampQC f qc) →
      QueryCodeClampOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
        A₀ clFn w (aEnc ℓ Pt) Ans 35 (fun _ => True) (reSampQC f qc) →
      ExtOKCHaltOn (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ))
        (fun _ => True) w RAMMacros.none (aEnc ℓ Pt) Ans 35 E EC_re →
      (∀ g x', 1024 * wtStageExtra (G := W) w bPrim 512 (e.toQ ⟨g, x'⟩) ≤ (reSampQC f qc).XQ g x') →
      NoChalInLoops isNonChalTag R_re.init →
      NoChalInLoops isNonChalTag R_re.handle →
      NoChalInLoops isNonChalTag R_re.finish →
      ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote)
        (Q_in : (SessG ℓ).Domain → Prop)
        (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
        (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop)
        (qBufOK : ℕ → List Bool → Prop),
        Computational.Proofs.WordRAM.Compile.CanonQueries.QueryCodeCanonOn
          (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)) Q_dom qBufOK w (aEnc ℓ Pt) Ans 35
          (fun _ => True) (reSampQC f qc) →
        (∀ t, Q_in t → (BitCodec.encode t).length ≤ n) →
        LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.init) →
        LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.handle) →
        LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.finish) →
        35 * R_re.init.cost + outerSessXI ℓ ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q →
        35 * R_re.handle.cost ≤ 2 ^ 40 * (q + 2) →
        35 * R_re.finish.cost + outerSessXF ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q →
        ∀ (Reach : ℕ → R_re.σ.denote → Prop)
          (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
          (_ : XI (.cons x .nil) ≤ outerSessXI ℓ)
          (XS : Env [R_re.σ, (e2eSessionCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
          (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
            XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ outerSessXS ℓ n q)
          (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
          (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ outerSessXF),
        (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
        (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          ∀ v ∈ gsupp J_re Ans
            (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          smRTFitsTS ℓ Pt (outerSessTS ℓ) t v.1 ∧
          ansPredIn t ((e2eSessionCodec ℓ Pt).rdec t v.1) ∧ Reach k v.2) →
        compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
        (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) →
        (∀ k s b, k ≤ q → Reach k s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
        WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
        (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          WireQDom J_re Ans Q_dom
            (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) →
        (∀ k s b, k ≤ q → Reach k s →
          WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
        OuterSessPhaseTriple (w := w) (q := q) W bPrim ansG_in ansG_out Q_init Q_step Q_fin
          x Q_in ansPredIn qBufOK T := by
  intro hw0 f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re R_re T e ansW Q_init Q_step Q_fin
    Ans A₀ clFn hNE hPA₀ hA_clamp hAnsEq hClEq hqcOK hqcClamp hEC_ht hXQ1024
    hNoI hNoS hNoF x Q_in ansPredIn Q_dom qBufOK hqcCan hQin hLI hLS hLF hcI hcS hcF
    Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
    hReachI hOutM hFitsI hFitsS hFitsF hQfI hQfS hQfF
  have hPt := (ptBitsOf_spec hPtF).2
  let cc := dynSessPhaseCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerFB ℓ n) (outerSessTD n) (outerSessTS ℓ)
  let rc_re := nativeRC E EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
    (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF
  let T_re := compileRedB 35 w E EC_re R_re rc_re
  have hTeq : T = T_re := by
    change compileRedB 35 w E _ (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) _ = _
    exact (compileRedB_reSampR f 35 w E _ _ _).symm.trans
      (congrArg _ (nativeRC_reSampR f E _ _ cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF).symm)
  rw [hTeq]
  have hrIn := dynSessInitDesSpec_dynInUnit (ℓ := ℓ) (Pt := Pt) (FB := outerFB ℓ n)
    (tD := outerSessTD n) (tS := outerSessTS ℓ) hw0 hWin.1 hPt (by have := hWin.2; dsimp only [outerSessTD]; omega)
  have hSpqrOK := atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hWin.1
  have hSpqrCov := atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w
  have hGen : RedGenOK1 35 w RAMMacros.none (aEnc ℓ Pt) Ans E EC_re R_re :=
    sessRedGenOK1_spqrExtCode hWin.1 hWin.2 (atomicSpqrStateSplitTbl ℓ Pt w) hSpqrOK hSpqrCov hI qc R hOps hqcOK
  have hExpr := fun {Γ' t'} (e' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') he' =>
    compileExpr_sessSpqrExtCode_ok (M := RAMMacros.none) hWin.1 (B := 35) (by decide)
      (by have := hWin.2; omega) (atomicSpqrStateSplitTbl ℓ Pt w) hSpqrOK hSpqrCov e' he'
  have hQMaxFit := outerSess_hQMaxFit hWin hℓ hW
  have hWH := outerSess_hWidth hWin hℓ hW
  have hBank := Nat.le_of_lt (outerSess_bankCeiling_lt_bankSz hWin hℓ hW)
  obtain ⟨htD_bool, htD_tag⟩ := outerSessTD_covers (ℓ := ℓ) (Pt := Pt) (n := n) hWin.2
  have htS_min : 142 ≤ outerSessTS ℓ := by dsimp only [outerSessTS]; omega
  have hFB1 : outerFB ℓ n + 1 < outerHB ℓ n := by dsimp only [outerHB]; omega
  have hHB512 : 513 ≤ outerHB ℓ n := by dsimp only [outerHB, outerFB]; omega
  have hHBq : n + 1 ≤ outerHB ℓ n := by dsimp only [outerHB, outerFB, sessQueryMaxF8]; omega
  let Δ := outerSessTD n + 2 ^ 40 * (q + 2) + outerSessXS ℓ n q
  let B_ceil := Hmax (outerHB ℓ n) Δ q + outerSessTS ℓ
  have hΔI : outerSessTD n + (35 * R_re.init.cost + outerSessXI ℓ) ≤ Δ := by dsimp only [Δ]; omega
  have hΔS : outerSessTD n + (35 * R_re.handle.cost + outerSessXS ℓ n q) ≤ Δ := by dsimp only [Δ]; omega
  have hΔF : outerSessTD n + (35 * R_re.finish.cost + outerSessXF) ≤ Δ := by dsimp only [Δ]; omega
  obtain ⟨htGeI, htGeS, htGeF⟩ := compileRedB_nativeRC_tGe 35 w E EC_re R_re cc
    (outerFB ℓ n) (outerHB ℓ n) outerDst (outerSessXI ℓ) (outerSessXS ℓ n q) outerSessXF
  obtain ⟨hDSGI, hStepBundle, hFinBundle⟩ :=
    outerSess_desSerOKG_bundles hWin hPt E EC_re R_re cc (dynSessPhaseCodecCode_ccEq hw0) hrIn Ans
      hGen x Q_in hQin hQMaxFit htD_bool htD_tag htS_min hFB1 hHB512 hHBq hWH hLI hLS hLF
      hΔI hΔS hΔF Reach hXI hXS hXF (fun k t s hk ht hR v hv => (hOutM k t s hk ht hR v hv).1)
  have hROps := reSamp_liftSessBaseRed_redOps_spqrSplit f hOps
  have hSampOK := atomicSampCodeR_ok35' (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (I := J_re) (qc := BR.domCodec) (ac := BR.pairCodec) (M := RAMMacros.none) Ans hWin.1 rfl
  have hEC_eq : EC_re = concreteExtCodeC (atomicSampCodeR (I := J_re) w hw0 rfl) (reSampQC f qc) :=
    reSampEC_sessBaseExtCodeC_eq (ℓ := ℓ) (Pt := Pt) w hw0 qc
  have hClampI := ecEq_clampOKOn_exprOn (I := J_re) (A := Ans) (A₀ := A₀) (clampTag := clFn)
    hAnsEq hClEq E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcClamp le_rfl hXI hROps.1 (queriesIn_true R_re.init) hNoI
  have hClampS := ecEq_clampOKOn_exprOn (I := J_re) (A := Ans) (A₀ := A₀) (clampTag := clFn)
    hAnsEq hClEq E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcClamp le_rfl hXS hROps.2.1 (queriesIn_true R_re.handle) hNoS
  have hClampF := ecEq_clampOKOn_exprOn (I := J_re) (A := Ans) (A₀ := A₀) (clampTag := clFn)
    hAnsEq hClEq E EC_re _ _ hEC_eq hExpr hSampOK hqcOK hqcClamp le_rfl hXF hROps.2.2 (queriesIn_true R_re.finish) hNoF
  obtain ⟨hWtP, hWtG, hWtSum⟩ := wtStage_toQ_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 hI
  have hRawI : RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + W) w RAMMacros.none T_re.initP
      T_re.tInit Q_init.qTotal ansW
      (fun _ snap => ∃ s, True ∧ (InvN w (aEnc ℓ Pt) (outerHB ℓ n) Δ q R_re.σ q snap s ∧ Reach q s))
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) :=
    desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) Ans A₀ clFn (fun _ _ => True)
      rc_re.init R_re.init hClampI le_rfl (35 * R_re.init.cost + outerSessXI ℓ) T_re.tInit
      Q_init.qTotal htGeI ansW (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil)
      (Nat.add_le_add_left hXI_le _) id _ _ hFitsI hDSGI
      (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
      (compQFit_true Ans R_re.init _) (comp_queries_le_add hWtSum R_re.init)
      (fun _ _ v hv ⟨_, hinv⟩ => ⟨v.2, trivial, hinv, hReachI v hv⟩)
  have hRawS : ∀ {k : ℕ} (_ : k < q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) (outerHB ℓ n) Δ q R_re.σ (k + 1) snap s ∧ Reach (k + 1) s →
      ∀ {bs : List Bool}, (∃ t : (SessG ℓ).Domain, Q_in t ∧ bs = BitCodec.encode t) →
        RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + W) w RAMMacros.none T_re.handleP
          T_re.tStep Q_step.qTotal ansW
          (fun outBits snap' => ∃ s',
            (∀ gq, bs = BitCodec.encode gq → Q_in gq →
              outBits.length ≤ ansG_in gq ∧
              BitCodec.encode (⟨gq, (gameOf (SessG ℓ)).decR gq outBits⟩ :
                Σ q', (SessG ℓ).Range q') = BitCodec.encode gq ++ outBits ∧
              ansPredIn gq ((gameOf (SessG ℓ)).decR gq outBits)) ∧
            (InvN w (aEnc ℓ Pt) (outerHB ℓ n) Δ q R_re.σ k snap' s' ∧ Reach k s')) snap bs := by
    intro k hk snap s ⟨hinv, hR⟩ bs ⟨t, ht, hbs⟩; subst hbs
    refine desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) Ans A₀ clFn (fun _ _ => True)
      rc_re.step R_re.handle hClampS le_rfl (35 * R_re.handle.cost + outerSessXS ℓ n q) T_re.tStep
      Q_step.qTotal htGeS ansW snap (BitCodec.encode t)
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
      (Nat.add_le_add_left (hXS_le k t s hk ht hR) _) id _ _ (hFitsS k t s hk ht hR)
      (hStepBundle k hk snap s hinv hR t ht)
      (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
      (compQFit_true Ans R_re.handle _) (comp_queries_le_add hWtSum R_re.handle) ?_
    intro outBits _ v hv ⟨hout, hinv'⟩
    obtain ⟨hvT, hansP, hR'⟩ := hOutM k t s hk ht hR v hv
    refine ⟨v.2, fun gq hgq _ => ?_, hinv', hR'⟩
    have ht_eq : gq = t := by
      have h1 := lawful_sessG_domain ℓ gq []; have h2 := lawful_sessG_domain ℓ t []
      rw [List.append_nil] at h1 h2; rw [hgq, h1] at h2
      exact congrArg Prod.fst (Option.some.inj h2)
    subst ht_eq
    obtain ⟨hlen, hpair, hdec⟩ := smRT_outBits_pair_and_len (qep := qep) (n := n) hℓ gq v.1 outBits hout hvT
    exact ⟨hlen.trans (hansG_in gq), hpair, hdec ▸ hansP⟩
  have hRawF : ∀ {k : ℕ} (_ : k ≤ q) {snap : RAMSnapshot numRegs} {s : R_re.σ.denote},
      InvN w (aEnc ℓ Pt) (outerHB ℓ n) Δ q R_re.σ k snap s ∧ Reach k s →
      ∀ {bs : List Bool}, (∃ b : Bool, bs = BitCodec.encode b) →
        RAMPhaseRawHaltsAt (sessPrimSpec ℓ Pt + W) w RAMMacros.none T_re.finishP
          T_re.tFin Q_fin.qTotal ansW (fun _ _ => True) snap bs := by
    intro k hk snap s ⟨hinv, hR⟩ bs ⟨b, hbs⟩; subst hbs
    exact desSerOKG_clamped_rawHalts_wireIso e w (aEnc ℓ Pt) Ans A₀ clFn (fun _ _ => True)
      rc_re.fin R_re.finish hClampF le_rfl (35 * R_re.finish.cost + outerSessXF) T_re.tFin
      Q_fin.qTotal htGeF ansW snap (BitCodec.encode b) (.cons s (.cons b .nil))
      (Nat.add_le_add_left (hXF_le k s b hk hR) _) id _ _ (hFitsF k s b hk hR)
      (hFinBundle k hk snap s hinv b)
      (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
      (compQFit_true Ans R_re.finish _) (comp_queries_le_add hWtSum R_re.finish)
      (fun _ _ _ _ _ => trivial)
  obtain ⟨hHaltI, hHaltS, hHaltF⟩ :=
    outerSess_phases_haltStep_tight (ℓ := ℓ) (w := w) (qCap := n) (q := q)
      (tD := outerSessTD n) (tS := outerSessTS ℓ) (FB := outerFB ℓ n) (HB := outerHB ℓ n)
      (dst := outerDst) (xI := outerSessXI ℓ) (xS := outerSessXS ℓ n q) (xF := outerSessXF)
      (Δ := Δ) (B := B_ceil) (bankSize := bankSz w)
      hWin hPt hI cc (dynSessPhaseCodecCode_ccEq hw0) hrIn qc R hOps x Q_in hQin hQMaxFit
      htD_bool htD_tag htS_min hFB1 hHB512 hHBq le_rfl hBank hWH Ans e ansW hNE hEC_ht
      hLI hLS hLF hΔI hΔS hΔF Reach XI hXI hXI_le XS hXS hXS_le XF hXF hXF_le
      (fun k t s hk ht hR v hv => (hOutM k t s hk ht hR v hv).1) hFitsI hFitsS hFitsF
      hRawI hRawS hRawF
  have hCanI := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXI hROps.1 (queriesIn_true R_re.init)
  have hCanS := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXS hROps.2.1 (queriesIn_true R_re.handle)
  have hCanF := ecEq_canonOn_exprOn E EC_re _ _ hEC_eq hExpr hSampOK hqcCan le_rfl hXF hROps.2.2 (queriesIn_true R_re.finish)
  have h1024Pos : 0 < (1024 : ℕ) := Nat.succ_pos 1023
  refine ⟨fun k snap => k ≤ q ∧ ∃ s,
      (InvN w (aEnc ℓ Pt) (outerHB ℓ n) Δ q R_re.σ k snap s ∧ Reach k s) ∧
      ∀ a ∈ snap.touched, a < B_ceil,
    ⟨ramPhaseHaltsStepAt_mono_post (fun _ _ ⟨s, _, hI⟩ => ⟨rfl, le_rfl, s, hI⟩) hHaltI,
     ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK
      rc_re.init R_re.init hCanI le_rfl (35 * R_re.init.cost + outerSessXI ℓ) T_re.tInit
      (RAMSnapshot.empty numRegs) (BitCodec.encode x) (.cons x .nil)
      (Nat.add_le_add_left hXI_le _) id _ hFitsI hQfI hDSGI,
     stagePhaseQBound_of_desSerOKG_clamped_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans A₀
      clFn (fun _ _ => True) rc_re.init R_re.init hClampI le_rfl
      (35 * R_re.init.cost + outerSessXI ℓ) T_re.tInit htGeI (RAMSnapshot.empty numRegs)
      (BitCodec.encode x) (.cons x .nil) (Nat.add_le_add_left hXI_le _) id _ hFitsI hDSGI
      (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
      (compQFit_true Ans R_re.init _) _ _ hWtP hWtG (outerSessXI ℓ / 1024)
      (wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq h1024Pos
          (fun g _ x' => hXQ1024 g x') hXI (queriesIn_true R_re.init) (.cons x .nil))
        (Nat.div_le_div_right hXI_le))⟩,
    fun fuel snap ⟨hfuel, s, hInvT⟩ gq hq_in => by
      have hk : fuel < q := by omega
      exact ⟨ramPhaseHaltsStepAt_mono_post
          (fun _ _ ⟨s', hp, hI'⟩ => let ⟨h1, h2, h3⟩ := hp gq rfl hq_in; ⟨h1, h2, h3, Nat.le_of_lt hk, s', hI'⟩)
          (hHaltS hk hInvT ⟨gq, hq_in, rfl⟩),
        ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK
          rc_re.step R_re.handle hCanS le_rfl (35 * R_re.handle.cost + outerSessXS ℓ n q)
          T_re.tStep snap (BitCodec.encode gq) (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))
          (Nat.add_le_add_left (hXS_le fuel gq s hk hq_in hInvT.1.2) _) id _
          (hFitsS fuel gq s hk hq_in hInvT.1.2) (hQfS fuel gq s hk hq_in hInvT.1.2)
          (hStepBundle fuel hk snap s hInvT.1.1 hInvT.1.2 gq hq_in),
        stagePhaseQBound_of_desSerOKG_clamped_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans A₀
          clFn (fun _ _ => True) rc_re.step R_re.handle hClampS le_rfl
          (35 * R_re.handle.cost + outerSessXS ℓ n q) T_re.tStep htGeS snap (BitCodec.encode gq)
          (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc gq) .nil))
          (Nat.add_le_add_left (hXS_le fuel gq s hk hq_in hInvT.1.2) _) id _
          (hFitsS fuel gq s hk hq_in hInvT.1.2) (hStepBundle fuel hk snap s hInvT.1.1 hInvT.1.2 gq hq_in)
          (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
          (compQFit_true Ans R_re.handle _) _ _ hWtP hWtG (outerSessXS ℓ n q / 1024)
          (wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq h1024Pos
              (fun g _ x' => hXQ1024 g x') hXS (queriesIn_true R_re.handle) _)
            (Nat.div_le_div_right (hXS_le fuel gq s hk hq_in hInvT.1.2)))⟩,
    fun fuel snap ⟨hfuel, s, hInvT⟩ b =>
      ⟨hHaltF hfuel hInvT ⟨b, rfl⟩,
       ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso e ansW w (aEnc ℓ Pt) Ans Q_dom qBufOK
        rc_re.fin R_re.finish hCanF le_rfl (35 * R_re.finish.cost + outerSessXF) T_re.tFin
        snap (BitCodec.encode b) (.cons s (.cons b .nil))
        (Nat.add_le_add_left (hXF_le fuel s b hfuel hInvT.1.2) _) id _
        (hFitsF fuel s b hfuel hInvT.1.2) (hQfF fuel s b hfuel hInvT.1.2)
        (hFinBundle fuel hfuel snap s hInvT.1.1 b),
       stagePhaseQBound_of_desSerOKG_clamped_wireIso e bPrim ansG_out w (aEnc ℓ Pt) Ans A₀
        clFn (fun _ _ => True) rc_re.fin R_re.finish hClampF le_rfl
        (35 * R_re.finish.cost + outerSessXF) T_re.tFin htGeF snap (BitCodec.encode b)
        (.cons s (.cons b .nil)) (Nat.add_le_add_left (hXF_le fuel s b hfuel hInvT.1.2) _) id _
        (hFitsF fuel s b hfuel hInvT.1.2) (hFinBundle fuel hfuel snap s hInvT.1.1 b)
        (fun g x' a _ hS => hPA₀ g x' a hS) (fun g x' a _ ha => hA_clamp g x' a ha)
        (compQFit_true Ans R_re.finish _) _ _ hWtP hWtG (outerSessXF / 1024)
        (wCost_mono_rem (ecEq_wCost_of_compXB_div E EC_re _ _ hEC_eq h1024Pos
            (fun g _ x' => hXQ1024 g x') hXF (queriesIn_true R_re.finish) _)
          (Nat.div_le_div_right (hXF_le fuel s b hfuel hInvT.1.2)))⟩⟩

theorem dynOuterSess_df_phases_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIfaceDF ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (SessG ℓ).Domain → ℕ} (hansG_in : ∀ gq, sessionGameAnsBound ℓ qep n ≤ ansG_in gq)
    {ansG_out : (Fig8DFG Pt ℓ).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq)
    (hansG_hi : ∀ g₀ x', ansG_out ((fig8SmDFWireBij ℓ Pt).toQ g₀ x') ≤ fig8DFAnsCap ℓ q n g₀) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := dfSessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8DFAnsCap ℓ q n) fig8CapNat
    let f := sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      w hw0 (fig8SmDFWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) R)
    let Ans : AnsPred J_re := dfChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat
    let T := compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0 n q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc R
    let Q_init : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wSessPrim (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) (fun _ => 0) R_re.init
        qGame := Comp.queries (I := J_re) (wSessGame (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) (fun _ => 0) R_re.init
        bPrimWords := 512, wPrimExtra := outerSessXI ℓ / 1024 }
    let Q_step : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wSessPrim (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) (fun _ => 0) R_re.handle
        qGame := Comp.queries (I := J_re) (wSessGame (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) (fun _ => 0) R_re.handle
        bPrimWords := 512, wPrimExtra := outerSessXS ℓ n q / 1024 }
    let Q_fin : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wSessPrim (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) (fun _ => 0) R_re.finish
        qGame := Comp.queries (I := J_re) (wSessGame (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)) (fun _ => 0) R_re.finish
        bPrimWords := 512, wPrimExtra := outerSessXF / 1024 }
    NoChalInLoops isNonChalTag R_re.init → NoChalInLoops isNonChalTag R_re.handle →
    NoChalInLoops isNonChalTag R_re.finish →
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_in : (SessG ℓ).Domain → Prop)
      (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
      (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ t, Q_in t → (BitCodec.encode t).length ≤ n) →
      (∀ (g : J_re.Tag) x', Q_dom g x' →
        qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.init) →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.handle) →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.finish) →
      35 * R_re.init.cost + outerSessXI ℓ ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q →
      35 * R_re.handle.cost ≤ 2 ^ 40 * (q + 2) →
      35 * R_re.finish.cost + outerSessXF ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
        (_ : XI (.cons x .nil) ≤ outerSessXI ℓ)
        (XS : Env [R_re.σ, (e2eSessionCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
        (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ outerSessXS ℓ n q)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ outerSessXF),
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        smRTFitsTS ℓ Pt (outerSessTS ℓ) t v.1 ∧ ansPredIn t ((e2eSessionCodec ℓ Pt).rdec t v.1) ∧ Reach k v.2) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        WireQDom J_re Ans Q_dom (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) →
      (∀ k s b, k ≤ q → Reach k s →
        WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
      OuterSessPhaseTriple (w := w) (q := q) (Fig8DFG Pt ℓ) bPrim ansG_in ansG_out Q_init Q_step Q_fin
        x Q_in ansPredIn qBufOK T := by
  intro hw0 qc f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re R_re Ans T Q_init Q_step Q_fin hNoI hNoS hNoF x Q_in ansPredIn Q_dom qBufOK hQin hqBuf
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fig8DFAnsCap hWin hℓ hq32 hW
  have hcapNat := fits_fig8CapNat hWin
  let e := WireIso.ofBij BR
  let ansW := ansBudgetSum bPrim ansG_out
  have hCapOp_ans := sessOpOfBaseTag_ansB_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 (fig8SmDFWireBij ℓ Pt) hbPrim_le ansG_out
  have hNonChal := shortAnsAt_opCap_nonChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt)
    hbPrim_le ansG_out
  have hPA₀ : ∀ g x' y', ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x'⟩ y' →
      dfAnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) g x' y' := by
    rintro (g₁ | (g₂ | g₀)) x' y' hS
    · exact hNonChal.1 g₁ x' y' hS
    · exact hNonChal.2 g₂ x' y' hS
    · exact shortAnsAt_le_sessWireAnsA hw0 fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) e ansW
        (.inr (.inr g₀)) (fig8DFAnsCap ℓ q n g₀) (hansG_hi g₀) x' y' hS
  have hqcCC := dfSessQueryCodeAll_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  exact dynOuterSess_phases_closed_gen hWin hPtF hℓ hW C K Dh encPt encT decT lam
    (fig8SmDFWireBij ℓ Pt) qc R hOps hansG_in Ans _
    (dfClampFn (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 fig8CapNat)
    (shortAnsNonemptyAt_sum hbPrim_ne (shortAnsNonemptyAt_optRange fig8DFG_sigma_split
      (fun gq => by rcases gq with ((((_ | _) | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
      hansG_lo))
    hPA₀ (dfAnsA₀_to_A_clamp hw0 hcapTag hcapNat)
    (dfAnsA₀_eq_on_nonChal (w := w) (capNat := fig8CapNat) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n))
    (dfClampFn_eq_on_nonChal (capNat := fig8CapNat) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)
    (dfSessQueryCodeAll_opCap_ok (ℓ := ℓ) (B := 35) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none)
    hqcCC.1
    (dfSessAllExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none E _
      (fun g x' y' o ho hS => shortAnsAt_le_sessWireAnsA hw0 fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) e ansW
        g (sessOpAnsCap ℓ o) (fun z => hCapOp_ans g z o ho) x' y' hS)
      (fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA hw0 fig8DFG_sigma_split (fig8SmDFWireBij ℓ Pt) e ansW
        (.inr (.inr g₀)) (fig8DFAnsCap ℓ q n g₀) (hansG_hi g₀) x' y' hS))
    (mul_1024_wtStageExtra_le_all_opCap_XQ (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hWin.1 hw0 (fig8SmDFWireBij ℓ Pt)
      (dfChalQC_tight w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat) hbPrim_le)
    hNoI hNoS hNoF x Q_in ansPredIn Q_dom qBufOK
    (hqcCC.2 (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)) Q_dom qBufOK hqBuf) hQin

theorem dynOuterSess_f8_phases_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (fig8SmIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim_ne : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hbPrim_le : ∀ pq, bPrim pq ≤ sessOpAnsCap ℓ pq.1)
    {ansG_in : (SessG ℓ).Domain → ℕ} (hansG_in : ∀ gq, sessionGameAnsBound ℓ qep n ≤ ansG_in gq)
    {ansG_out : (Fig8G Pt ℓ).Domain → ℕ}
    (hansG_lo : ∀ gq, 1 ≤ ansG_out gq)
    (hansG_hi : ∀ g₀ x', ansG_out ((fig8SmWireBij ℓ Pt).toQ g₀ x') ≤ fig8AnsCap ℓ q n g₀) :
    let hw0 := pos_of_ramWordWindow hWin
    let qc := f8SessQueryCodeAll_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fig8AnsCap ℓ q n) fig8CapNat
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      w hw0 (fig8SmWireBij ℓ Pt)
    letI := BR.domCodec; letI := BR.pairCodec
    let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) R)
    let Ans : AnsPred J_re := fig8ChalAnsA_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) fig8CapNat
    let T := compileDynOuterSessRed C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0 n q
      (atomicSpqrStateSplitTbl ℓ Pt w) qc R
    let Q_init : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wSessPrim (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.init
        qGame := Comp.queries (I := J_re) (wSessGame (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.init
        bPrimWords := 512, wPrimExtra := outerSessXI ℓ / 1024 }
    let Q_step : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wSessPrim (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.handle
        qGame := Comp.queries (I := J_re) (wSessGame (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.handle
        bPrimWords := 512, wPrimExtra := outerSessXS ℓ n q / 1024 }
    let Q_fin : PhaseQSpec :=
      { qPrim := Comp.queries (I := J_re) (wSessPrim (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.finish
        qGame := Comp.queries (I := J_re) (wSessGame (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)) (fun _ => 0) R_re.finish
        bPrimWords := 512, wPrimExtra := outerSessXF / 1024 }
    NoChalInLoops isNonChalTag R_re.init → NoChalInLoops isNonChalTag R_re.handle →
    NoChalInLoops isNonChalTag R_re.finish →
    ∀ (x : (dynInTy (ℓ := ℓ) (Pt := Pt) .unit).denote) (Q_in : (SessG ℓ).Domain → Prop)
      (ansPredIn : (gq : (SessG ℓ).Domain) → (SessG ℓ).Range gq → Prop)
      (Q_dom : ∀ g : J_re.Tag, (J_re.dom g).denote → Prop) (qBufOK : ℕ → List Bool → Prop),
      (∀ t, Q_in t → (BitCodec.encode t).length ≤ n) →
      (∀ (g : J_re.Tag) x', Q_dom g x' →
        qBufOK (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain)).length
          (BitCodec.encode (⟨g, x'⟩ : (wireSpec J_re).Domain))) →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.init) →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.handle) →
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E EC_re R_re.finish) →
      35 * R_re.init.cost + outerSessXI ℓ ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q →
      35 * R_re.handle.cost ≤ 2 ^ 40 * (q + 2) →
      35 * R_re.finish.cost + outerSessXF ≤ 2 ^ 40 * (q + 2) + outerSessXS ℓ n q →
      ∀ (Reach : ℕ → R_re.σ.denote → Prop)
        (XI : Env [dynInTy .unit] → ℕ) (_ : CompXB Ans E EC_re R_re.init XI)
        (_ : XI (.cons x .nil) ≤ outerSessXI ℓ)
        (XS : Env [R_re.σ, (e2eSessionCodec ℓ Pt).Q] → ℕ) (_ : CompXB Ans E EC_re R_re.handle XS)
        (_ : ∀ k t s, k < q → Q_in t → Reach (k + 1) s →
          XS (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ outerSessXS ℓ n q)
        (XF : Env [R_re.σ, .bool] → ℕ) (_ : CompXB Ans E EC_re R_re.finish XF)
        (_ : ∀ k s b, k ≤ q → Reach k s → XF (.cons s (.cons b .nil)) ≤ outerSessXF),
      (∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons x .nil)), Reach q v.2) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        smRTFitsTS ℓ Pt (outerSessTS ℓ) t v.1 ∧ ansPredIn t ((e2eSessionCodec ℓ Pt).rdec t v.1) ∧ Reach k v.2) →
      compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons x .nil) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) →
      (∀ k s b, k ≤ q → Reach k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) →
      WireQDom J_re Ans Q_dom (wireEval R_re.init (.cons x .nil)) →
      (∀ k t s, k < q → Q_in t → Reach (k + 1) s →
        WireQDom J_re Ans Q_dom (wireEval R_re.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))) →
      (∀ k s b, k ≤ q → Reach k s →
        WireQDom J_re Ans Q_dom (wireEval R_re.finish (.cons s (.cons b .nil)))) →
      OuterSessPhaseTriple (w := w) (q := q) (Fig8G Pt ℓ) bPrim ansG_in ansG_out Q_init Q_step Q_fin
        x Q_in ansPredIn qBufOK T := by
  intro hw0 qc f J_re BR; let _ := BR.domCodec; let _ := BR.pairCodec
  intro E EC_re R_re Ans T Q_init Q_step Q_fin hNoI hNoS hNoF x Q_in ansPredIn Q_dom qBufOK hQin hqBuf
  have hPt := (ptBitsOf_spec hPtF).2
  have hcapOp := fits_sessOpAnsCap (ℓ := ℓ) (fits_outerPrimCap hWin hℓ)
  have hcapTag := fits_fig8AnsCap hWin hℓ hq32 hW
  have hcapNat := fits_fig8CapNat hWin
  let e := WireIso.ofBij BR
  let ansW := ansBudgetSum bPrim ansG_out
  have hCapOp_ans := sessOpOfBaseTag_ansB_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 (fig8SmWireBij ℓ Pt) hbPrim_le ansG_out
  have hNonChal := shortAnsAt_opCap_nonChal (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) hw0 fig8G_sigma_split (fig8SmWireBij ℓ Pt)
    hbPrim_le ansG_out
  have hPA₀ : ∀ g x' y', ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ) ⟨g, x'⟩ y' →
      fig8AnsA₀_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n) g x' y' := by
    rintro (g₁ | (g₂ | g₀)) x' y' hS
    · exact hNonChal.1 g₁ x' y' hS
    · exact hNonChal.2 g₂ x' y' hS
    · exact shortAnsAt_le_sessWireAnsA hw0 fig8G_sigma_split (fig8SmWireBij ℓ Pt) e ansW
        (.inr (.inr g₀)) (fig8AnsCap ℓ q n g₀) (hansG_hi g₀) x' y' hS
  have hqcCC := f8SessQueryCodeAll_opCap_canonClamp (ℓ := ℓ) (B := 35) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt
  exact dynOuterSess_phases_closed_gen hWin hPtF hℓ hW C K Dh encPt encT decT lam
    (fig8SmWireBij ℓ Pt) qc R hOps hansG_in Ans _
    (fig8ClampFn (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw0 fig8CapNat)
    (shortAnsNonemptyAt_sum hbPrim_ne (shortAnsNonemptyAt_optRange fig8G_sigma_split
      (fun gq => by rcases gq with (((_ | _) | _) | _) | _ <;> exact ⟨none, by rw [encode_option_none_len]⟩)
      hansG_lo))
    hPA₀ (fig8AnsA₀_to_A_clamp hw0 hcapTag hcapNat)
    (fig8AnsA₀_eq_on_nonChal (w := w) (capNat := fig8CapNat) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (sessOpAnsCap ℓ) (fig8AnsCap ℓ q n))
    (fig8ClampFn_eq_on_nonChal (capNat := fig8CapNat) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0)
    (f8SessQueryCodeAll_opCap_ok (ℓ := ℓ) (B := 35) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none)
    hqcCC.1
    (f8SessAllExtCodeC_extOKCHaltOn_closed hWin hcapOp hcapTag hcapNat hLaw hPt RAMMacros.none E _
      (fun g x' y' o ho hS => shortAnsAt_le_sessWireAnsA hw0 fig8G_sigma_split (fig8SmWireBij ℓ Pt) e ansW
        g (sessOpAnsCap ℓ o) (fun z => hCapOp_ans g z o ho) x' y' hS)
      (fun g₀ x' y' hS => shortAnsAt_le_sessWireAnsA hw0 fig8G_sigma_split (fig8SmWireBij ℓ Pt) e ansW
        (.inr (.inr g₀)) (fig8AnsCap ℓ q n g₀) (hansG_hi g₀) x' y' hS))
    (mul_1024_wtStageExtra_le_all_opCap_XQ (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hWin.1 hw0 (fig8SmWireBij ℓ Pt)
      (f8ChalQC_tight35 w hw0 (fig8AnsCap ℓ q n) fig8CapNat) hbPrim_le)
    hNoI hNoS hNoF x Q_in ansPredIn Q_dom qBufOK
    (hqcCC.2 (ShortAnsAt (wireSpec J_re) (ansW ∘ e.toQ)) Q_dom qBufOK hqBuf) hQin

/-! ## §5. Shared Outer-`SessG ℓ` Slack `SessAdv1Spec` Assembler (`#51` & `#52`) -/

theorem fits_min_qep_succ {w qep q : ℕ} (hWin : RAMWordWindow w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    Fits w (min qep (q + 4) + 1) := by
  dsimp only [Fits]
  have h1 : min qep (q + 4) + 1 < 2 ^ 64 := by have := Nat.min_le_right qep (q + 4); omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hWin.1)

theorem sessionAllPrimCap_eq (ℓ : ℕ) (o : SessionPrim.SessOp) :
    Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ o =
      sessAllPrimCap ℓ o := by
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> rfl
  · cases grpOp <;> rfl
  · cases spqrOp <;> rfl
  all_goals rfl

/-- Shared outer-`SessG ℓ` `SessAdv1Spec` assembler for `#51` (`simFig8`) and `#52`
(`simDeliverForge`) at arbitrary per-query `ansSess` dominating `ansBase`. -/
theorem dynOuterSess_sessAdv1Spec_budget_core {ℓ w n qep q n_out : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (ansBase ansSess : (SessG ℓ).Domain → ℕ) (hAns : ∀ gq, ansBase gq ≤ ansSess gq)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (ansG_out : W.Domain → ℕ) (qPredOut : W.Domain → Prop)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (R_dyn : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      (SessG ℓ) (e2eSessionCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hStatic : Computational.Proofs.WordRAM.Session.SessStaticOKGeneric.SessStaticOK
      (compileDynOuterSessRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn))
    (hQBounds :
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_dyn)
      R_re.init.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) +
        q * R_re.handle.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) +
        R_re.finish.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) ≤
        ratchetCostBudgetN q (qep + 1) ∧
      R_re.init.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) = 0 ∧
      R_re.handle.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) ≤ 1 ∧
      R_re.finish.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) = 0)
    (hCostLift :
      let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_dyn
      RL.init.cost ≤ 2 ^ 34 * (q + 2) ∧ RL.handle.cost ≤ 2 ^ 34 * (q + 2) ∧
      RL.finish.cost ≤ 2 ^ 34 * (q + 2))
    (hAllX : ∀ x : (IdentityKey × IdentityKey) × Unit,
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_dyn)
      let T := compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn
      let Q_init : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.init
          qGame := Comp.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.init
          bPrimWords := 512, wPrimExtra := outerSessXI ℓ / 1024 }
      let Q_step : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.handle
          qGame := Comp.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.handle
          bPrimWords := 512, wPrimExtra := outerSessXS ℓ n q / 1024 }
      let Q_fin : PhaseQSpec :=
        { qPrim := Comp.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.finish
          qGame := Comp.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.finish
          bPrimWords := 512, wPrimExtra := outerSessXF / 1024 }
      OuterSessPhaseTriple (ℓ := ℓ) (Pt := Pt) (w := w) (q := q) W (fun pq => sessAllPrimCap ℓ pq.1)
        ansBase ansG_out Q_init Q_step Q_fin x
        (fun t => (BitCodec.encode t).length ≤ n) (SessHonestAns (sessRefuseCtCap ℓ) w)
        (stageQBufOKWhere (sessPrimSpec ℓ Pt) W n_out qPredOut) T) :
    SessAdv1Spec ℓ Pt (SessG ℓ) W ansSess n ansG_out n_out
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n q q (ratchetCostBudgetN q (qep + 1))
      (sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n)
      primImpl
      (compileDynOuterSessRed C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn)
      (fun _ => True) qPredOut (SessHonestAns (sessRefuseCtCap ℓ) w)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  refine sessAdv1Spec_mono_ansG_in hAns ?_
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
  let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_dyn)
  let T := compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q
    (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn
  let Q_init : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.init
      qGame := Comp.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.init
      bPrimWords := 512, wPrimExtra := outerSessXI ℓ / 1024 }
  let Q_step : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.handle
      qGame := Comp.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.handle
      bPrimWords := 512, wPrimExtra := outerSessXS ℓ n q / 1024 }
  let Q_fin : PhaseQSpec :=
    { qPrim := Comp.queries (I := J_re) (wSessPrim W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.finish
      qGame := Comp.queries (I := J_re) (wSessGame W C K Dh encPt encT decT lam I) (fun _ => 0) R_re.finish
      bPrimWords := 512, wPrimExtra := outerSessXF / 1024 }
  obtain ⟨hqPrimSum, hqGI, hqGS, hqGF⟩ := hQBounds
  obtain ⟨hcI_lift, hcS_lift, hcF_lift⟩ := hCostLift
  have hTime : T.tInit + q * T.tStep + T.tFin ≤
      sessPhaseTimeStd ℓ q q (ratchetCostBudgetN q (qep + 1)) n :=
    outerSess_totalTime_le_std (qep := qep) C K Dh encPt encT decT lam I hw0 qc R_dyn
      hcI_lift hcS_lift hcF_lift
  let Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T.r → Prop :=
    fun x => Classical.choose (hAllX x)
  have hInvSpec := fun x => Classical.choose_spec (hAllX x)
  obtain ⟨hTr, htStepK⟩ := compileDynOuterSessRed_r_tStepK C K Dh encPt encT decT lam I w hw0 n q
    (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn
  have htS : ∀ gq : (SessG ℓ).Domain, True → (BitCodec.encode gq).length ≤ n →
      T.tStep ≤ stepFuel w T.tStep T.tStepK (gameOf (SessG ℓ)) gq := by
    intro gq _ _
    change T.tStep ≤ stepFuel w T.tStep
      (compileDynOuterSessRed C K Dh encPt encT decT lam I w hw0 n q
        (atomicSpqrStateSplitTbl ℓ Pt w) qc R_dyn).tStepK (gameOf (SessG ℓ)) gq
    rw [htStepK]; simp [stepFuel]
  have hQG_sum : Q_init.qGame + q * Q_step.qGame + Q_fin.qGame ≤ q := by
    change R_re.init.queries _ _ + q * R_re.handle.queries _ _ + R_re.finish.queries _ _ ≤ q
    rw [hqGI, hqGF, Nat.zero_add, Nat.add_zero]
    exact le_trans (Nat.mul_le_mul_left q hqGS) (Nat.mul_one q).le
  refine
    { hr_lo := by rw [show T.r = 16 from hTr]; decide
      hr_hi := by rw [show T.r = 16 from hTr]; decide
      hProgBits := hStatic.1
      hProgLen := hStatic.2
      hQOutSem := sessAdv1Spec_hQOutSem_of_qGame_le (Inv := Inv) le_rfl htS le_rfl hQG_sum
        (fun x _ => by
          obtain ⟨hI, hS, hF⟩ := hInvSpec x
          exact ⟨⟨ramPhaseHaltsStepAt_mono_post (fun _ _ h => h.2) hI.1, hI.2.2⟩,
            fun fuel snap hInv gq _ hgq => let h := hS fuel snap hInv gq hgq; ⟨h.1, h.2.2⟩,
            fun fuel snap hInv b => let h := hF fuel snap hInv b; ⟨h.1, h.2.2⟩⟩)
      hPhases := ⟨T.tInit, T.tStep, T.tFin, Q_init, Q_step, Q_fin, Inv,
        le_rfl, htS, le_rfl, hTime, hqPrimSum,
        by change R_re.init.queries _ _ ≤ 4; rw [hqGI]; decide,
        le_trans hqGS (by decide),
        by change R_re.finish.queries _ _ ≤ 4; rw [hqGF]; decide,
        le_rfl, le_rfl, le_rfl, outerSess_wPrimExtra_sum_le hℓ,
        fun x _ => by
          obtain ⟨hI, hS, hF⟩ := hInvSpec x
          exact ⟨hI, fun fuel snap hInv gq _ hgq => hS fuel snap hInv gq hgq, hF⟩⟩ }

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS4SessCore
