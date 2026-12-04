/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsCongrClose  -- proof-setup: allow-public-import FsAdv2PhaseSimRW, FsCoin2PhaseSimRW, and RedHoles2NYBT appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsIterSum  -- proof-setup: allow-public-import CompXBSum, RedGenOKSum, and sampleIdealBlocksC appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import GenOKC, ExtCodeC, compLen, compReq appear in RedHoles2NYBTSum
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import RedCode2 and PreRel appear in RedHoles2NYBTSum
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import DesSerOKG, AllGameQueries, compQFit appear in RedHoles2NYBTSum and Fs*PhaseSimRW
public import Computational.Proofs.WordRAM.Compile.ExprCompileOn  -- proof-setup: allow-public-import ExtOKOn appears in RedHoles2NYBTSum
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsStage
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoop
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Native.Bits
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SpkExtCode

/-!
# Phase-Granular 2-Stage FS Simulation & Concrete `HybridCosted` Instantiation (`FsSim2Inst`, SC2)

**Not trusted.** Discharges all four 2-stage simulation obligations of `FsSimW.FsInstSimRW` at
`FsCodeDefs.fsCompileCodeInst` (`prgRedZero`, `prgRedAuth`, `multiRed`, `multiRedAuth`) and exports
phase-granular 2-stage simulation bundles (`FsAdv2PhaseSimRW`, `FsCoin2PhaseSimRW`) shared with
`FsCongrInst` (`RamAdv2CongrAt` / `RamCoin2CongrAt`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (lAeadR lChainPRG lIdeal lPubOf)
open CryptoVerification.E2E (Bytes idsOf)
open CryptoVerification.E2E.RAM (FsPubG SessPrimArgs SlotG advDflt advWire2 coinDflt coinWire2
  fsQ gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (fsSlotCount)
open MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMCfg RAMMacros
  RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow TwoStageWireSpec)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSymOp B BV256 Comp Env Expr GameCodec Iface
  OTCCATag Ops PK PlainT PtT Sig TwoStageCostedReduction Ty U32 U64 UniformSamplerTag anyML
  atomicFsOps atomicPureOps atomicSig coinOnlyBaseIface consumeFirstML fig8PubAdOfV fig8PubAdT
  findML foldML fsaeadRatchetCodec iterM lctT lpubOfV mapML slotAdOfV slotAdT slotOtccaTargetIface
  toLEBytes wireSaltCtOfV wireSaltCtT wireSignalHdrT)
open SessionPrim (SessOp SessPrimQuery instBitCodecSessCod instInhabitedSessCod sessPrimImpl
  sessPrimSpec symEval)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_bitVec lawfulBitCodec_bool
  lawfulBitCodec_list lawfulBitCodec_nat lawfulBitCodec_option lawfulBitCodec_prod
  lawfulBitCodec_unit lawfulBitCodec_vector)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (chainGenExpr_size compCostBoundUB
  compCostBound_le_UB exprCostBoundUB exprWkTop1_size hybHandlePreC_cost_le hybOpCU
  hybOpMacro_cost_le hybOpMacro_size_le hybResumeC_cost_le lHeaderExpr_size multiQC
  multiQueryMacro_cost_le multiSC multiSampMacro_cost_le prgSC prgSampMacro_cost_le
  saltOfSlotAdExpr_size signalEncodeSerOnlyExpr_size)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsMultiRedAtomic
  fsMultiRedAuthAtomic fsPrgRedAuthAtomic fsPrgRedZeroAtomic hybBaseTy hybOpMacro
  multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compCostBound compWkTop1
  compilePureComp compilePureExpr compilePureTwoStageRed exprCostBound)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr
  eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym
  optBytesEqExpr optPtEqExpr pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed
  guardTwoStageRed_pos mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl TEmbed
  guardQ inlRed2 inlRed2_eval1 inlRed2_eval2 inlRed2_totalCost liftC liftC_cost_le_add liftE
  liftE_cost_le_add liftRed2 ovC ovE ovG postC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (SessCover coinEmb fsCov padRest padRestC
  padRestL primEmbR sessCodIn sessCodOut sessCodOut_in sessCodTy sessDomIn)
open Computational.Proofs.ReductionDsl.OpQuerySess (fsTbl noStbl symIn symOut symOutInv_symOut)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC_extRC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp genC_bind)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompGen (genC_caseOpt genC_caseSum genC_ite genC_sample)
open Computational.Proofs.WordRAM.Compile.CompIter (JSpec_loopN JSpec_ofPointwise codeIter
  finPost_mid_in fits_iter guard_loopN gsupp_iterM_succ iterDec iterDec_facts iterDec_length
  iterDec_safe iterInit iterInit_facts iterInit_length iterInit_safe iterM_succ' iterModel
  iterRound mid_upd wireEval_iter)
open Computational.Proofs.WordRAM.Compile.CompLoop (LoopExit loopT)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_anyM genC_findM)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compMFOpB_covers compMFTbl compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries DesSerOKG WireQueriesWithin
  compQFit run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.Compose (FinPost FramePre.mono_head Mid disc_repr
  pre_of_mid seq_det straight_det)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX exactX_le_dynX_size)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast exprExtra
  exprReq loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  QueryR SampCode SampCodeOK asmExtCodeC asmExtRC concreteCompMapCfmCode concreteCompMapCfmCode_R
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (inlineE)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr Slots
  ValFitsW ansGuard exprFitsW gsupp numRegs regFp regHp wireBridge wireCoins wireEval wireEvalA
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono navCode)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK Hmax InOK InvN LayoutOK regX stStoreCode)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_transfer SafeAll execs execs_append
  safeAll_append)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query regQ)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG CompOKGAt CompOKG_ret JSpec guardRun_obind
  guardRun_pure obind_pure_comp)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (JSpec_pre)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length copyFin_spec
  pre_fits r2 r3)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel simulateQ_wireEval1
  simulateQ_wireEval2 wireChDone wireEval1 wireEval2 wireRun1 wireRunFuel)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.DslBitCodecProofs (atomicSig_lawful encode_nat_length_le
  encode_vector_const_length lawfulBitCodec_bytes lawfulBitCodec_publicKey lawfulBitCodec_via)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLay (adm sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt
  sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (bitCodec_slotAd flatSer_time_le
  flatTimeConst otccaChalPrefix prefixedFlatSer prefixedFlatSer_bits prefixedFlatSer_time_le
  regQ_ge13 sEnc_eq_aEnc sessDomSer sessDomSer_bits sessDomTy sessOpTagBits slotOtccaChalSer tyFlat
  tyFlat_noTbl)
open Computational.Proofs.WordRAM.RamLib.Instr (condHolds goto_data)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockAt.singleton)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv2Code fsCovAdv fsCovCoin fsLiftRest2
  fsPadIface fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (cdPCN fin2PCN fsCoinQC fsCompileCodeInst
  fsCovPrimCode fsDst fsFB fsHB fsOtherTD fsOtherTS fsOtherXMax fsPrimAnsCap fsRatchet2StageRC
  fsRatchetPreBitTSer fsRatchetPreBitTSer_bits_inl fsRatchetPreBitTSer_bits_inr fsSlotAnsCap
  fsWF_slot nativeRC2 prePCN resPCN serNatOKP_of_nwTSerCode slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (ExtCode.sumInl compileExpr_sumInl_okOn
  fsAdvSampCode fsAdvSampCode_R fsAdvSampCode_ok35 fsCoinSampCode fsCoinSampCode_R
  fsCoinSampCode_ok35 fsEMF fsEMF0 fsEMF0_extR fsEMF0_opTableOKSize fsOpB multiRedAuthR_ops
  multiRedR_ops prgRedAuthR_ops prgRedZeroR_ops)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (assoc6Val assoc6Val_fsRatchetQLOfQ
  flatNSer flatNSer_bits fsRatchetQL fsRatchetQLOfQ fsRatchetQL_adm fsRatchetQL_layEnc
  fsRatchetRTSer fsRatchetRTSer_bits_arm0 fsRatchetRTSer_bits_arm1 fsRatchetRTSer_bits_arm2
  fsRatchetRTSer_bits_arm3 fsRatchetRTSer_bits_inl_none nwTSerCode nwTSerCode_length ofNSerI
  phaseDesAssoc6Code phaseDesAssoc6Code_length phaseDesAssoc6Len phaseDesCode phaseDesCode_length
  phaseDesLen singlePhaseCodecCode)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotOtccaWireBij)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR coinOnlyBaseIfaceR fsCoinBijR
  fsCoinPadIfaceR fsLiftCoin2R fsSampFn liftC_reSampC_cost liftRed2_reSampR2_totalCost
  slotOtccaTargetIfaceR slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSimBase (blockAt_rc2_cd_des blockAt_rc2_cd_ser
  blockAt_rc2_fin_des blockAt_rc2_fin_ser blockAt_rc2_init_des blockAt_rc2_init_ser
  blockAt_rc2_post_des blockAt_rc2_post_ser blockAt_rc2_pre_des blockAt_rc2_pre_ser
  blockAt_rc2_res_des blockAt_rc2_res_ser coinDomCodecR coinPairCodecR desSerOKG_cdN
  desSerOKG_fin2N desSerOKG_preN desSerOKG_resN flatDesConst fsCoinPadA fsCoinQC_ok fsCovPrimAns
  fsEMF_extOKOn_false fsPure_extOK35 fsSlotPadA padDomCodec padPairCodec
  phaseDesAssoc6Code_desOK_flat phaseDesCode_desOK_flat redQueriesIn2_liftRestRed2_isLeft
  slotOtccaQC_ok slotOtcca_ans_layEnc valFitsW_of_fsCoinPadA valFitsW_of_fsSlotPadA)
open Computational.Proofs.WordRAM.Session.FsSimW (AllTargetQueries ReachOK2QYT RedHoles2NYBT)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (pubQueryFit sessQueryMaxPub sessQueryMaxSlot
  sessQueryMaxSlot_fits_headroom sessSendMaxPub sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.FsLiftCost (cleanC liftC_compilePureComp_cost_le5
  loopFreeE noOpE ovE_le_nine_mul_size postC_fsTbl qFree_renameM)
open Computational.Proofs.WordRAM.Session.SpkExtCode (SerNatOKP desSerOKG_handleN desSerOK_initN
  handlePCN initPCN sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)

open Computational.Proofs.WordRAM.Session.FsCongrClose (FsAdv2PhaseSimRW FsCoin2PhaseSimRW)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum NatCodecHoles2RBTSum RedGenOKSum
  compXBSum_sampleIdealBlocksC envRen iterSum multiRedAuth_gen_sum_session multiRed_gen_sum_session
  prgRedAuth_gen_sum_session prgRedZero_gen_sum_session sampleIdealBlocksC sampleIdealBlocksC_gsupp_len
  sampleIdealBlocksC_iterM_len)

namespace Computational.Proofs.WordRAM.Session.FsSim2Base

/-! ## 2. Shared infrastructure: `fsEMF0` identity, `compQFit` / `AllTargetQueries`, answer fits -/

/-- `compMFTbl` already covers `.signalMsgParse`, so `orElse atomicSignalMsgParseTbl` is idempotent. -/
theorem compMFTbl_orElse_sigParse (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    (compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w) = compMFTbl ℓ Pt w := by
  funext o
  cases o with
  | signalMsgParse | isValidSignalWire => rfl
  | _ =>
    dsimp only [InlineTbl.orElse, atomicSignalMsgParseTbl]
    cases compMFTbl ℓ Pt w _ <;> rfl

/-- `fsEMF` at `atomicSignalMsgParseTbl` coincides definitionally on all entries with `fsEMF0`. -/
theorem fsEMF_sigParse_eq_fsEMF0 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) :
    fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w) = fsEMF0 ℓ Pt C encT w := by
  dsimp only [fsEMF, fsEMF0]
  rw [compMFTbl_orElse_sigParse]
  rfl

/-- Any `Comp` whose static query tags all satisfy `U₀` satisfies `compQFit A Q` unconditionally
whenever `U₀ g → Q g x`. -/
theorem compQFit_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {U₀ : I.Tag → Prop} (hUQ : ∀ g x, U₀ g → Q g x)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hc : QueriesIn U₀ c) :
    ∀ ρ : Env Γ, compQFit A Q c ρ := by
  induction c with
  | ret _ | sample _ _ => intro _; trivial
  | query g a => intro ρ; exact hUQ g (a.eval ρ) hc
  | bind _ _ ih₁ ih₂ => intro ρ; exact ⟨ih₁ hc.1 ρ, fun _ _ => ih₂ hc.2 _⟩
  | ite b _ _ iht ihf =>
    intro ρ
    dsimp only [compQFit]
    cases b.eval ρ <;> [exact ihf hc.2 ρ; exact iht hc.1 ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ
    dsimp only [compQFit]
    cases e.eval ρ <;> [exact ihn hc.1 ρ; exact ihs hc.2 _]
  | caseSum e _ _ ihl ihr =>
    intro ρ
    dsimp only [compQFit]
    cases e.eval ρ <;> [exact ihl hc.1 _; exact ihr hc.2 _]
  | iter _ _ _ ih => intro _ _ _ _ _; exact ih hc _
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    intro _ _ _; exact ih hc _
  | foldM _ _ _ _ ih => intro _ _ _ _ _ _ _; exact ih hc _

theorem queriesIn_inlR_isLeft {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (L : RestQ S T) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    QueriesIn (fun (g : (Iface.addRest I L).Tag) => g.isLeft = true) (Comp.inlR I L c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => trivial
  | bind _ _ ih₁ ih₂ | ite _ _ _ ih₁ ih₂ | caseOpt _ _ _ ih₁ ih₂ | caseSum _ _ _ ih₁ ih₂ =>
    exact ⟨ih₁, ih₂⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    exact ih

theorem compQFit_inlR_isLeft {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (L : RestQ S T) (A : AnsPred (Iface.addRest I L))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ) :
    compQFit A (fun g' _ => g'.isLeft = true) (Comp.inlR I L c) ρ :=
  compQFit_of_queriesIn A (fun g' _ => g'.isLeft = true) (fun _ _ h => h)
    (Comp.inlR I L c) (queriesIn_inlR_isLeft L c) ρ

private theorem allTargetQueries_pure {ι : Type} {T : OracleSpec ι} {QT : ι → Prop}
    {α : Type} (a : α) : AllTargetQueries (T := T) QT (pure a) := by
  simp [AllTargetQueries, construct_pure]

private theorem allTargetQueries_bind {ι : Type} {T : OracleSpec ι} {QT : ι → Prop}
    {α β : Type} {oa : OracleComp T α} {k : α → OracleComp T β}
    (h₁ : AllTargetQueries QT oa) (h₂ : ∀ a, AllTargetQueries QT (k a)) :
    AllTargetQueries QT (oa >>= k) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using h₂ a
  | query_bind i mx ih =>
    simp only [AllTargetQueries, construct_query_bind] at h₁
    rw [bind_assoc]
    simp only [AllTargetQueries, construct_query_bind]
    exact ⟨h₁.1, fun u => ih u (h₁.2 u)⟩

private theorem allTargetQueries_map {ι : Type} {T : OracleSpec ι} {QT : ι → Prop}
    {α β : Type} (f : α → β) {oa : OracleComp T α} (h : AllTargetQueries QT oa) :
    AllTargetQueries QT (f <$> oa) := by
  rw [map_eq_bind_pure_comp]
  exact allTargetQueries_bind h fun a => allTargetQueries_pure (f a)

private theorem allTargetQueries_query {ι : Type} {T : OracleSpec ι} {QT : ι → Prop}
    (i : ι) (hi : QT i) : AllTargetQueries QT (liftM (T.query i) : OracleComp T (T i)) := by
  simp [AllTargetQueries, hi]

private theorem wireQueriesWithin_zero_pure {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {α : Type} (a : α) :
    WireQueriesWithin I Q (fun _ => 0) (pure a) 0 := by
  simp [WireQueriesWithin]

private theorem wireQueriesWithin_zero_bind {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {α β : Type}
    {oa : OracleComp (unifSpec + wireSpec I) α}
    {k : α → OracleComp (unifSpec + wireSpec I) β}
    (h₁ : WireQueriesWithin I Q (fun _ => 0) oa 0)
    (h₂ : ∀ a, WireQueriesWithin I Q (fun _ => 0) (k a) 0) :
    WireQueriesWithin I Q (fun _ => 0) (oa >>= k) 0 :=
  WireQueriesWithin.bind h₁ fun a _ => h₂ a

private theorem wireQueriesWithin_zero_inl {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} (u : ℕ) :
    WireQueriesWithin I Q (fun _ => 0)
      (liftM ((unifSpec + wireSpec I).query (.inl u)) :
        OracleComp (unifSpec + wireSpec I) (unifSpec.Range u)) 0 := by
  unfold WireQueriesWithin
  rw [← bind_pure (liftM ((unifSpec + wireSpec I).query (.inl u))), construct_query_bind]
  intro v
  simp [construct_pure]

private theorem wireQueriesWithin_wireEval_of_queriesIn {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec ι} {I : Iface S T} {U₀ : I.Tag → Prop}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (hc : QueriesIn U₀ c) :
    ∀ ρ : Env Γ, WireQueriesWithin I (fun g _ => U₀ g) (fun _ => 0) (wireEval c ρ) 0 := by
  induction c with
  | ret _ => intro _; exact wireQueriesWithin_zero_pure _
  | bind _ _ ih₁ ih₂ =>
    intro ρ
    exact wireQueriesWithin_zero_bind (ih₁ hc.1 ρ) fun x => ih₂ hc.2 (.cons x ρ)
  | ite b _ _ iht ihf =>
    intro ρ
    dsimp only [wireEval]
    cases b.eval ρ <;> [exact ihf hc.2 ρ; exact iht hc.1 ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ
    dsimp only [wireEval]
    cases e.eval ρ <;> [exact ihn hc.1 ρ; exact ihs hc.2 _]
  | caseSum e _ _ ihl ihr =>
    intro ρ
    dsimp only [wireEval]
    cases e.eval ρ <;> [exact ihl hc.1 _; exact ihr hc.2 _]
  | sample s a =>
    intro ρ
    dsimp only [wireEval]
    have hsim : ∀ {α : Type} (p : ProbComp α),
        WireQueriesWithin I (fun g _ => U₀ g) (fun _ => 0) (simulateQ (wireCoins I) p) 0 := by
      intro α p
      induction p using OracleComp.inductionOn with
      | pure x => simpa using wireQueriesWithin_zero_pure x
      | query_bind u mx ih =>
        rw [simulateQ_bind, simulateQ_spec_query]
        exact wireQueriesWithin_zero_bind (wireQueriesWithin_zero_inl u) ih
    exact hsim _
  | query g a =>
    intro ρ
    change WireQueriesWithin I (fun g' _ => U₀ g') (fun _ => 0)
      (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, a.eval ρ⟩))) 0
    unfold WireQueriesWithin
    rw [← bind_pure (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, a.eval ρ⟩))),
      construct_query_bind]
    exact ⟨le_rfl, hc, fun y => by simp [construct_pure]⟩
  | iter n init body ih =>
    intro ρ
    dsimp only [wireEval]
    have hloop : ∀ k, WireQueriesWithin I (fun g _ => U₀ g) (fun _ => 0)
        (iterM (fun a => wireEval body (.cons a ρ)) k (init.eval ρ)) 0 := by
      intro k
      induction k with
      | zero => exact wireQueriesWithin_zero_pure _
      | succ k' ihk =>
        rw [Computational.Proofs.WordRAM.Compile.CompIter.iterM_succ']
        exact wireQueriesWithin_zero_bind ihk fun a => ih hc (.cons a ρ)
    exact hloop n
  | findM K l _ ih =>
    intro ρ
    dsimp only [wireEval]
    induction (l.eval ρ).take K with
    | nil => exact wireQueriesWithin_zero_pure _
    | cons x xs ihxs =>
      refine wireQueriesWithin_zero_bind (ih hc (.cons x ρ)) fun b => ?_
      cases b <;> [exact ihxs; exact wireQueriesWithin_zero_pure _]
  | anyM K l _ ih =>
    intro ρ
    dsimp only [wireEval]
    induction (l.eval ρ).take K with
    | nil => exact wireQueriesWithin_zero_pure _
    | cons x xs ihxs =>
      refine wireQueriesWithin_zero_bind (ih hc (.cons x ρ)) fun b => ?_
      cases b <;> [exact ihxs; exact wireQueriesWithin_zero_pure _]
  | mapM K l _ ih =>
    intro ρ
    dsimp only [wireEval]
    induction (l.eval ρ).take K with
    | nil => exact wireQueriesWithin_zero_pure _
    | cons x xs ihxs =>
      dsimp only [mapML]
      refine wireQueriesWithin_zero_bind (ih hc (.cons x ρ)) fun y => ?_
      exact wireQueriesWithin_zero_bind ihxs fun ys => wireQueriesWithin_zero_pure (y :: ys)
  | consumeFirstM K l _ _ ih =>
    intro ρ
    dsimp only [wireEval]
    induction (l.eval ρ).take K with
    | nil => exact wireQueriesWithin_zero_pure _
    | cons x xs ihxs =>
      dsimp only [consumeFirstML]
      refine wireQueriesWithin_zero_bind (ih hc (.cons x ρ)) fun b => ?_
      cases b
      · exact wireQueriesWithin_zero_bind ihxs fun r => wireQueriesWithin_zero_pure _
      · exact wireQueriesWithin_zero_pure _
  | foldM K l z body ih =>
    intro ρ
    dsimp only [wireEval]
    have hloop : ∀ xs acc, WireQueriesWithin I (fun g _ => U₀ g) (fun _ => 0)
        (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ))) acc xs) 0 := by
      intro xs
      induction xs with
      | nil => intro _; exact wireQueriesWithin_zero_pure _
      | cons x xs' ihxs =>
        intro acc
        exact wireQueriesWithin_zero_bind (ih hc (.cons x (.cons acc ρ))) ihxs
    exact hloop ((l.eval ρ).take K) (z.eval ρ)

private theorem allTargetQueries_simulateQ_wireBridge {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {QT : ι → Prop} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hU : ∀ u, AllTargetQueries QT (I.fwdU u))
    (hQ : ∀ g x, Q g x → QT (I.enc g x))
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α)
    (hw : WireQueriesWithin I Q (fun _ => 0) oa 0) :
    AllTargetQueries QT (simulateQ (wireBridge I) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using allTargetQueries_pure a
  | query_bind qy mx ih =>
    simp only [WireQueriesWithin, construct_query_bind] at hw
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases qy with u | ⟨g, x⟩
    · exact allTargetQueries_bind (hU u) fun v => ih v (hw v)
    · refine allTargetQueries_bind
        (allTargetQueries_map _ (allTargetQueries_query (I.enc g x) (hQ g x hw.2.1)))
        fun y => ih y (hw.2.2 y)

private theorem allTargetQueries_twoStage {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O J G Cd rIn aIn aOut ch rIn2 out)
    {QT : ι → Prop} {U₀ : J.Tag → Prop}
    (hU : ∀ u, AllTargetQueries QT (J.fwdU u))
    (hQ : ∀ g x, U₀ g → QT (J.enc g x))
    (hInit : QueriesIn U₀ R.init) (hPre : QueriesIn U₀ R.handlePre)
    (hCD : QueriesIn U₀ R.chDone) (hRes : QueriesIn U₀ R.resume)
    (hPost : QueriesIn U₀ R.handlePost) (hFin : QueriesIn U₀ R.finish)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (x : rIn.denote) (y : rIn2.denote) (q₁ q₂ : ℕ) (d : aOut.denote) :
    AllTargetQueries QT (R.eval1 A x q₁ d >>= fun o => R.eval2 o.2 y q₂ d) := by
  rw [← simulateQ_wireEval1]
  conv => enter [2, 2, o]; rw [← simulateQ_wireEval2]
  rw [← simulateQ_bind]
  refine allTargetQueries_simulateQ_wireBridge hU hQ _ ?_
  have hS2 : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (s : R.σ.denote),
      WireQueriesWithin J (fun g _ => U₀ g) (fun _ => 0)
        (wireRunFuel R.handlePost d oa fuel s) 0 := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b => intro _ _; exact wireQueriesWithin_zero_pure _
    | query_bind qy mx ih =>
      intro fuel s
      rcases qy with u | t
      · rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRunFuel_inl]
        exact wireQueriesWithin_zero_bind (wireQueriesWithin_zero_inl u) fun v => ih v fuel s
      · cases fuel with
        | zero =>
          rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRunFuel_inr_zero]
          exact wireQueriesWithin_zero_pure _
        | succ fuel' =>
          rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRunFuel_inr_succ, map_eq_bind_pure_comp, bind_assoc]
          exact wireQueriesWithin_zero_bind
            (wireQueriesWithin_wireEval_of_queriesIn R.handlePost hPost _)
            fun p => by simpa using ih (Cd.rdec t p.1) fuel' p.2
  have hE2 : ∀ mid, WireQueriesWithin J (fun g _ => U₀ g) (fun _ => 0)
      (wireEval2 R mid y q₂ d) 0 := by
    intro mid
    rcases mid with ⟨b, s⟩ | ⟨t, _, pv, s, k⟩
    · dsimp only [wireEval2]
      rw [pure_bind]
      exact wireQueriesWithin_wireEval_of_queriesIn R.finish hFin _
    · dsimp only [wireEval2]
      rw [map_eq_bind_pure_comp, bind_assoc]
      refine wireQueriesWithin_zero_bind
        (wireQueriesWithin_wireEval_of_queriesIn R.resume hRes _) fun p => ?_
      dsimp only [Function.comp_apply]
      rw [pure_bind]
      exact wireQueriesWithin_zero_bind (hS2 (k (Cd.rdec t p.1)) q₂ p.2) fun _ =>
        wireQueriesWithin_wireEval_of_queriesIn R.finish hFin _
  have hS1 : ∀ (oa : OracleComp (unifSpec + G) aOut.denote) (fuel : ℕ) (s : R.σ.denote),
      WireQueriesWithin J (fun g _ => U₀ g) (fun _ => 0) (wireRun1 R d oa fuel s) 0 := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure b =>
      intro _ s
      rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRun1_pure]
      exact wireQueriesWithin_zero_pure _
    | query_bind qy mx ih =>
      intro fuel s
      rcases qy with u | t
      · rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRun1_inl]
        exact wireQueriesWithin_zero_bind (wireQueriesWithin_zero_inl u) fun v => ih v fuel s
      · cases fuel with
        | zero =>
          rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRun1_inr_zero]
          exact wireQueriesWithin_zero_pure _
        | succ fuel' =>
          rw [Computational.Proofs.WordRAM.Compile.TwoStage.wireRun1_inr_succ]
          refine wireQueriesWithin_zero_bind
            (wireQueriesWithin_wireEval_of_queriesIn R.handlePre hPre _) fun r => ?_
          rcases r with ⟨ans, s'⟩ | ⟨chv, pv, s'⟩
          · exact ih (Cd.rdec t ans) fuel' s'
          · exact wireQueriesWithin_zero_pure _
  refine wireQueriesWithin_zero_bind ?_ fun o => hE2 o.2
  refine wireQueriesWithin_zero_bind
    (wireQueriesWithin_wireEval_of_queriesIn R.init hInit _) fun p => ?_
  refine wireQueriesWithin_zero_bind (hS1 (A p.1) q₁ p.2) fun m => ?_
  rcases m with ⟨b, s'⟩ | ⟨_, c, _, _, _⟩
  · dsimp only [wireChDone]
    exact wireQueriesWithin_zero_bind
      (wireQueriesWithin_wireEval_of_queriesIn R.chDone hCD _) fun c' =>
      wireQueriesWithin_zero_pure (c', _)
  · exact wireQueriesWithin_zero_pure _

theorem allTargetQueries_fsLiftRest2_isLeft {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) I G Cd .unit .unit .bool .unit .unit
      .bool)
    (X : OracleComp (unifSpec + G) Bool) (qF : ℕ) :
    let J := fsPadIface ℓ Pt C encT W I
    let R_lift := fsLiftRest2 ℓ Pt C encT W I R
    AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true)
      (R_lift.eval1 (fun _ => X) () qF false >>= fun o => R_lift.eval2 o.2 () qF false) := by
  intro J R_lift
  let L := padRestL ℓ Pt W fsCov
  have hU : ∀ u, AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true)
      (J.fwdU u) := by
    intro u
    have hfwd : J.fwdU u =
        (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) :
          OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) (unifSpec.Range u)) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u) = _
      rw [hIU u]
      simp [TEmbed.impl, TEmbed.mid]
    rw [hfwd]
    refine allTargetQueries_query (Sum.inl u) fun g' x' he => ?_
    rcases g' with _ | r
    · rfl
    · cases he
  have hInlQ : ∀ g x, (∀ g' x', J.enc g' x' = J.enc (.inl g) x → g'.isLeft = true) := by
    rintro (o | ⟨_, hs⟩ | g₀) x g' x' he
    · rcases g' with _ | r
      · rfl
      · exfalso
        have ho : J.enc (.inl (.inl o)) x =
            .inr (.inl ((fsCovAdv ℓ Pt C encT W).toP o.1 o.2 x)) :=
          (fsCovAdv ℓ Pt C encT W).q_eq o.1 o.2 x
        have hr : J.enc (.inr r) x' = .inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x'⟩) := rfl
        rw [ho, hr] at he
        injection he with he₁
        injection he₁ with he₂
        have heOp : r.1 = ((fsCovAdv ℓ Pt C encT W).toP o.1 o.2 x).1 := congrArg Sigma.fst he₂
        have hcov1 : fsCov ((fsCovAdv ℓ Pt C encT W).toP o.1 o.2 x).1 = true :=
          (fsCovAdv ℓ Pt C encT W).cov_toP o.1 o.2 x
        have hcov2 : fsCov r.1 = false := r.2
        rw [heOp, hcov1] at hcov2
        cases hcov2
    · exact nomatch hs
    · rcases g' with _ | r
      · rfl
      · exfalso
        have hr : J.enc (.inr r) x' = .inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x'⟩) := rfl
        have hg : ∃ z, J.enc (.inl (.inr (.inr g₀))) x = z ∧ z ≠ .inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x'⟩) := by
          refine ⟨(TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x), rfl, ?_⟩
          rcases h : I.enc g₀ x with u | t <;> simp [TEmbed.mid]
        obtain ⟨z, hz, hne⟩ := hg
        exact hne (hz ▸ he.symm.trans hr)
  have hTagQ : ∀ g' x', (g'.isLeft = true) →
      (∀ g'' x'', J.enc g'' x'' = J.enc g' x' → g''.isLeft = true) := by
    rintro (g | r) x' hg
    · exact hInlQ g x'
    · cases hg
  exact allTargetQueries_twoStage R_lift hU hTagQ
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (fun _ => X) () () qF qF false

theorem allTargetQueries_fsLiftCoin2R_isLeft {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {κ : Type} {w : ℕ} {hw : 0 < w}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (rc : BitVec 256 × BitVec 256) (X : OracleComp (unifSpec + G) Bool) (qF : ℕ) :
    let J := fsCoinPadIfaceR ℓ Pt C encT w hw
    let R_lift := fsLiftCoin2R ℓ Pt C encT w hw R
    AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true)
      (R_lift.eval1 (fun _ => X) rc qF false >>= fun o => R_lift.eval2 o.2 () qF false) := by
  intro J R_lift
  let L := padRestC ℓ Pt fsCov
  have hU : ∀ u, AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → g'.isLeft = true)
      (J.fwdU u) := by
    intro u
    have hfwd : J.fwdU u =
        (liftM ((unifSpec + sessPrimSpec ℓ Pt).query (.inl u)) :
          OracleComp (unifSpec + sessPrimSpec ℓ Pt) (unifSpec.Range u)) := by
      change simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl
        ((coinOnlyBaseIfaceR ℓ Pt w hw).fwdU u) = _
      change simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl
        (liftM (unifSpec.query u) : OracleComp unifSpec (unifSpec.Range u)) = _
      simp [TEmbed.impl, coinEmb]
    rw [hfwd]
    refine allTargetQueries_query (Sum.inl u) fun g' x' he => ?_
    rcases g' with _ | r
    · rfl
    · cases he
  have hTagQ : ∀ g' x', (g'.isLeft = true) →
      (∀ g'' x'', J.enc g'' x'' = J.enc g' x' → g''.isLeft = true) := by
    rintro ((o | ⟨_, hs⟩ | g₀) | r) x' hg
    · intro g'' x'' he
      rcases g'' with _ | r
      · rfl
      · exfalso
        have ho : J.enc (.inl (.inl o)) x' = .inr ((fsCovCoin ℓ Pt C encT).toP o.1 o.2 x') :=
          (fsCovCoin ℓ Pt C encT).q_eq o.1 o.2 x'
        have hr : J.enc (.inr r) x'' = .inr ⟨r.1, sessDomIn ℓ Pt r.1 x''⟩ := rfl
        rw [ho, hr] at he
        injection he with he₁
        have heOp : r.1 = ((fsCovCoin ℓ Pt C encT).toP o.1 o.2 x').1 := congrArg Sigma.fst he₁
        have hcov1 : fsCov ((fsCovCoin ℓ Pt C encT).toP o.1 o.2 x').1 = true :=
          (fsCovCoin ℓ Pt C encT).cov_toP o.1 o.2 x'
        have hcov2 : fsCov r.1 = false := r.2
        rw [heOp, hcov1] at hcov2
        cases hcov2
    · exact nomatch hs
    · exact nomatch g₀
    · cases hg
  exact allTargetQueries_twoStage R_lift hU hTagQ
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (queriesIn_inlR_isLeft L _) (queriesIn_inlR_isLeft L _)
    (fun _ => X) rc () qF qF false

/-! ### Unconditional primitive/challenger answer-fit & `GsuppFiniteAll` lemmas -/

private theorem encode_bv_length (k : ℕ) (v : BitVec k) :
    (BitCodec.encode v).length = k := by
  simp [BitCodec.encode]

private theorem encode_bytes_length : ∀ bs : Bytes,
    (BitCodec.encode bs).length = 9 * bs.length + 1
  | [] => rfl
  | b :: bs => by
      change (true :: (BitCodec.encode b ++ BitCodec.encode bs)).length = 9 * (b :: bs).length + 1
      simp only [List.length_cons, List.length_append, encode_bv_length 8 b,
        encode_bytes_length bs]
      omega

private theorem encode_vec8_length {k : ℕ} (v : List.Vector (BitVec 8) k) :
    (BitCodec.encode v).length = 8 * k := by
  have hlist : ∀ xs : List (BitVec 8), (xs.flatMap BitCodec.encode).length = 8 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, encode_bv_length 8 x, ih, List.length_cons]
      omega
  change (v.toList.flatMap BitCodec.encode).length = 8 * k
  rw [hlist, v.toList_length]

private theorem encode_pk_length (pk : PublicKey) :
    (BitCodec.encode pk).length = 256 :=
  encode_vec8_length pk.bytes

private theorem sessCod_ptEnc_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (n : ℕ) (pk : PublicKey) :
    ((instBitCodecSessCod ℓ Pt .ptEnc).encode pk).length ≤ fsPrimAnsCap ℓ n .ptEnc := by
  have h := encode_pk_length pk
  change (BitCodec.encode pk).length ≤ 2 ^ 12
  omega

private theorem sessCod_sym_dflt_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] (n : ℕ)
    (symOp : AtomicSymOp) :
    letI : Inhabited (SessionPrim.SessOp.Cod ℓ Pt (.sym symOp)) :=
      instInhabitedSessCod ℓ Pt (.sym symOp)
    ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
      (default : SessionPrim.SessOp.Cod ℓ Pt (.sym symOp))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp) := by
  cases symOp with
  | sessionKeyPairGen =>
    rcases (default : PublicKey × BitVec 256) with ⟨pk, sk⟩
    change (BitCodec.encode pk ++ BitCodec.encode sk).length ≤ 2 ^ 12
    rw [List.length_append, encode_pk_length, encode_bv_length]
    decide
  | sessionRootCreateChain =>
    change (BitCodec.encode (none : Option (BitVec 256 × BitVec 256))).length ≤ 2 ^ 12
    decide
  | chainStep =>
    change (BitCodec.encode (none : Option ((BitVec 256 × BitVec 32) × BitVec 256))).length ≤ 2 ^ 12
    decide
  | deriveMsgKeys =>
    rcases (default : BitVec 256 × BitVec 256 × BitVec 128 × BitVec 32) with ⟨k1, k2, iv, ctr⟩
    change (BitCodec.encode k1 ++ (BitCodec.encode k2 ++ (BitCodec.encode iv ++ BitCodec.encode ctr))).length ≤ 2 ^ 12
    simp only [List.length_append, encode_bv_length]
    decide
  | aes256CbcEnc =>
    change (BitCodec.encode ([] : Bytes)).length ≤ 24 * ℓ + 2 ^ 16
    have : (BitCodec.encode ([] : Bytes)).length = 1 := rfl
    omega
  | aes256CbcDec =>
    change (BitCodec.encode (none : Option (CryptoGames.CBC.Plain ℓ))).length ≤ 9 * ℓ + 2 ^ 12
    have : (BitCodec.encode (none : Option (CryptoGames.CBC.Plain ℓ))).length = 1 := rfl
    omega
  | signalMsgEncode =>
    change (BitCodec.encode ([] : Bytes)).length ≤ 24 * ℓ + 2 ^ 16
    have : (BitCodec.encode ([] : Bytes)).length = 1 := rfl
    omega
  | signalMsgVerifyMac =>
    change (BitCodec.encode false).length ≤ 2 ^ 12
    decide
  | hmacSha256Op _ =>
    change (BitCodec.encode (0#256)).length ≤ 2 ^ 12
    rw [encode_bv_length]
    decide
  | aes256EncBlock =>
    change (BitCodec.encode (0#128)).length ≤ 2 ^ 12
    rw [encode_bv_length]
    decide
  | aes256DecBlock =>
    change (BitCodec.encode (0#128)).length ≤ 2 ^ 12
    rw [encode_bv_length]
    decide

private theorem sessCod_symEval_fit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (n : ℕ) (C : Crypto)
    (symOp : AtomicSymOp) (x : SessionPrim.symDom ℓ symOp) :
    ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode (symEval ℓ C symOp x)).length ≤
      fsPrimAnsCap ℓ n (.sym symOp) := by
  cases symOp with
  | sessionKeyPairGen =>
    rcases symEval ℓ C .sessionKeyPairGen x with ⟨pk, sk⟩
    change (BitCodec.encode pk ++ BitCodec.encode sk).length ≤ 2 ^ 12
    rw [List.length_append, encode_pk_length, encode_bv_length]
    decide
  | sessionRootCreateChain =>
    rcases symEval ℓ C .sessionRootCreateChain x with _ | ⟨rk, ck⟩
    · change 1 ≤ 2 ^ 12; decide
    · change (true :: (BitCodec.encode rk ++ BitCodec.encode ck)).length ≤ 2 ^ 12
      simp only [List.length_cons, List.length_append, encode_bv_length]
      decide
  | chainStep =>
    rcases symEval ℓ C .chainStep x with _ | ⟨⟨ck, idx⟩, sd⟩
    · change 1 ≤ 2 ^ 12; decide
    · change (true :: ((BitCodec.encode ck ++ BitCodec.encode idx) ++ BitCodec.encode sd)).length ≤ 2 ^ 12
      simp only [List.length_cons, List.length_append, encode_bv_length]
      decide
  | deriveMsgKeys =>
    rcases symEval ℓ C .deriveMsgKeys x with ⟨k1, k2, iv, ctr⟩
    change (BitCodec.encode k1 ++ (BitCodec.encode k2 ++ (BitCodec.encode iv ++ BitCodec.encode ctr))).length ≤ 2 ^ 12
    simp only [List.length_append, encode_bv_length]
    decide
  | aes256CbcEnc =>
    rcases x with ⟨k, iv, pt⟩
    have htake : (symEval ℓ C .aes256CbcEnc (k, (iv, pt))).length ≤ 32 * (ℓ / 32 + 2) :=
      List.length_take_le _ _
    have hlen := encode_bytes_length (symEval ℓ C .aes256CbcEnc (k, (iv, pt)))
    change (BitCodec.encode (symEval ℓ C .aes256CbcEnc (k, (iv, pt)))).length ≤ 24 * ℓ + 2 ^ 16
    omega
  | aes256CbcDec =>
    rcases symEval ℓ C .aes256CbcDec x with _ | m
    · change 1 ≤ 9 * ℓ + 2 ^ 12; omega
    · change (true :: BitCodec.encode m).length ≤ 9 * ℓ + 2 ^ 12
      rw [List.length_cons, encode_vec8_length m]
      omega
  | signalMsgEncode =>
    rcases x with ⟨⟨msgVer, senderRk, ctr, prevCtr⟩, ct, pqMsg, addr?, idS, idR, macKey⟩
    dsimp only [symEval, fsPrimAnsCap]
    set bs := (CryptoGames.LibsignalSession.SignalMessage.new C.F protoSignalCodec msgVer macKey
      addr? senderRk ctr prevCtr ct idS idR pqMsg).serialized.take (32 * (2 * (ℓ / 32) + 24))
    have htake : bs.length ≤ 32 * (2 * (ℓ / 32) + 24) := List.length_take_le _ _
    have hlen := encode_bytes_length bs
    change (BitCodec.encode bs).length ≤ 24 * ℓ + 2 ^ 16
    omega
  | signalMsgVerifyMac =>
    rcases symEval ℓ C .signalMsgVerifyMac x with _ | _ <;> (change 1 ≤ 2 ^ 12; decide)
  | hmacSha256Op _ =>
    change (BitCodec.encode (symEval ℓ C _ x)).length ≤ 2 ^ 12
    rw [encode_bv_length]
    decide
  | aes256EncBlock =>
    change (BitCodec.encode (symEval ℓ C .aes256EncBlock x)).length ≤ 2 ^ 12
    rw [encode_bv_length]
    decide
  | aes256DecBlock =>
    change (BitCodec.encode (symEval ℓ C .aes256DecBlock x)).length ≤ 2 ^ 12
    rw [encode_bv_length]
    decide

theorem fsSlotPadA_advDflt {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (g' : (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)).Tag)
    (x' : ((fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)).dom g').denote)
    (hq : g'.isLeft = true) :
    let J := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
    fsSlotPadA ℓ Pt C encT w hw n g' x' (J.dec g' x' (advDflt ℓ Pt (SlotG Pt ℓ) (J.enc g' x'))) := by
  intro J
  rcases g' with (⟨_ | ptOp | symOp, ho⟩ | ⟨_, hs⟩ | g₀) | _
  · exact nomatch ho
  · cases ptOp
    exact sessCod_ptEnc_fit ℓ Pt n default
  · let d₀ : SessionPrim.SessOp.Cod ℓ Pt (.sym symOp) :=
      @default _ (instInhabitedSessCod ℓ Pt (.sym symOp))
    change ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
        (sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp d₀))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp)
    have hinv : sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp d₀) = d₀ :=
      symOutInv_symOut ℓ Pt symOp d₀
    rw [hinv]
    exact sessCod_sym_dflt_fit ℓ Pt n symOp
  · exact nomatch hs
  · rcases g₀ with _ | _ <;> rcases x' with ⟨a, m⟩
    · change (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod .enc) _) none).length ≤
        fsSlotAnsCap ℓ .enc
      rw [slotOtcca_ans_layEnc .enc (a, m) none]
      change 1 ≤ fsSlotAnsCap ℓ .enc
      dsimp only [fsSlotAnsCap]; omega
    · change (layEnc (aEnc ℓ Pt)
          (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod .dec) _) none).length ≤
        fsSlotAnsCap ℓ .dec
      rw [slotOtcca_ans_layEnc .dec (a, m) none]
      change 1 ≤ fsSlotAnsCap ℓ .dec
      dsimp only [fsSlotAnsCap]; omega
  · cases hq

theorem fsSlotPadA_simAdv {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) (hw : 0 < w)
    (o : { o : (atomicFsOps ℓ Pt P.C P.encT).Op //
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ) o).isSome = true })
    (x' : ((fsPadIface ℓ Pt P.C P.encT (SlotG Pt ℓ)
      (slotOtccaTargetIfaceR ℓ Pt w hw)).dom (.inl (.inl o))).denote)
    (u : (unifSpec + (sessPrimSpec ℓ Pt + SlotG Pt ℓ))
      ((fsPadIface ℓ Pt P.C P.encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw)).enc (.inl (.inl o)) x'))
    (hu : u ∈ support (P.simAdv (SlotG Pt ℓ)
      ((fsPadIface ℓ Pt P.C P.encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw)).enc (.inl (.inl o)) x'))) :
    fsSlotPadA ℓ Pt P.C P.encT w hw n (.inl (.inl o)) x'
      ((fsPadIface ℓ Pt P.C P.encT (SlotG Pt ℓ)
        (slotOtccaTargetIfaceR ℓ Pt w hw)).dec (.inl (.inl o)) x' u) := by
  rcases o with ⟨_ | ptOp | symOp, ho⟩
  · exact nomatch ho
  · cases ptOp
    exact sessCod_ptEnc_fit ℓ Pt n _
  · let x₀ : (AtomicSymOp.dom ℓ Pt symOp).denote := x'
    let u₀ : SessionPrim.symCod ℓ symOp := u
    have hu' : u₀ = symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀) := by
      have hu0 : u₀ ∈ support (liftM (pure (symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀)) : ProbComp _) :
          OracleComp (unifSpec + (sessPrimSpec ℓ Pt + SlotG Pt ℓ)) (SessionPrim.symCod ℓ symOp)) := hu
      exact Set.mem_singleton_iff.mp (by simpa [liftM, monadLift_pure, support_pure] using hu0)
    have hinv : sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp u₀) = u₀ :=
      symOutInv_symOut ℓ Pt symOp u₀
    change ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
        (sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp u₀))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp)
    rw [hinv, hu']
    exact sessCod_symEval_fit ℓ Pt n P.C symOp (symIn ℓ Pt symOp x₀)

theorem fsSlotPadA_chal {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (g₀ : OTCCATag)
    (x' : ((slotOtccaTargetIfaceR ℓ Pt w hw).dom g₀).denote)
    (y : (SlotG Pt ℓ).Range ((slotOtccaWireSurjR ℓ Pt w hw).toQ g₀ x'))
    (hwf : fsWF_slot Pt ℓ w ((slotOtccaWireSurjR ℓ Pt w hw).toQ g₀ x') y) :
    fsSlotPadA ℓ Pt C encT w hw n (.inl (.inr (.inr g₀))) x'
      ((slotOtccaWireSurjR ℓ Pt w hw).ansBack g₀ x' y) := by
  change (layEnc (aEnc ℓ Pt)
      (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g₀)
        (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)))
      ((slotOtccaWireBij ℓ Pt).ansBack g₀ x' y)).length ≤
    fsSlotAnsCap ℓ g₀
  rw [slotOtcca_ans_layEnc g₀ x', (slotOtccaWireBij ℓ Pt).fwd_back g₀ x' y]
  have h2 := hwf.2
  change ((OracleRangeCodec.codec (G := SlotG Pt ℓ) ((slotOtccaWireBij ℓ Pt).toQ g₀ x')).encode
      y).length ≤
    fsSlotAnsCap ℓ ((slotOtccaWireBij ℓ Pt).ofQ ((slotOtccaWireBij ℓ Pt).toQ g₀ x')).1 at h2
  rwa [(slotOtccaWireBij ℓ Pt).ofQ_toQ g₀ x'] at h2

theorem fsCoinPadA_coinDflt {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (g' : (fsCoinPadIfaceR ℓ Pt C encT w hw).Tag)
    (x' : ((fsCoinPadIfaceR ℓ Pt C encT w hw).dom g').denote)
    (hq : g'.isLeft = true) :
    let J := fsCoinPadIfaceR ℓ Pt C encT w hw
    fsCoinPadA ℓ Pt C encT w hw n g' x' (J.dec g' x' (coinDflt ℓ Pt (J.enc g' x'))) := by
  intro J
  rcases g' with (⟨_ | ptOp | symOp, ho⟩ | ⟨_, hs⟩ | g₀) | _
  · exact nomatch ho
  · cases ptOp
    exact sessCod_ptEnc_fit ℓ Pt n default
  · let d₀ : SessionPrim.SessOp.Cod ℓ Pt (.sym symOp) :=
      @default _ (instInhabitedSessCod ℓ Pt (.sym symOp))
    change ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
        (sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp d₀))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp)
    have hinv : sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp d₀) = d₀ :=
      symOutInv_symOut ℓ Pt symOp d₀
    rw [hinv]
    exact sessCod_sym_dflt_fit ℓ Pt n symOp
  · exact nomatch hs
  · exact nomatch g₀
  · cases hq

theorem fsCoinPadA_simCoin {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) (hw : 0 < w)
    (g' : (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).Tag)
    (x' : ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dom g').denote)
    (hq : g'.isLeft = true)
    (u : (unifSpec + sessPrimSpec ℓ Pt) ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x'))
    (hu : u ∈ support (P.simCoin ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x'))) :
    fsCoinPadA ℓ Pt P.C P.encT w hw n g' x'
      ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' u) := by
  rcases g' with (⟨_ | ptOp | symOp, ho⟩ | ⟨_, hs⟩ | g₀) | _
  · exact nomatch ho
  · cases ptOp
    exact sessCod_ptEnc_fit ℓ Pt n _
  · let x₀ : (AtomicSymOp.dom ℓ Pt symOp).denote := x'
    let u₀ : SessionPrim.symCod ℓ symOp := u
    have hu' : u₀ = symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀) := by
      have hu0 : u₀ ∈ support (liftM (pure (symEval ℓ P.C symOp (symIn ℓ Pt symOp x₀)) : ProbComp _) :
          OracleComp (unifSpec + sessPrimSpec ℓ Pt) (SessionPrim.symCod ℓ symOp)) := hu
      exact Set.mem_singleton_iff.mp (by simpa [liftM, monadLift_pure, support_pure] using hu0)
    have hinv : sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp u₀) = u₀ :=
      symOutInv_symOut ℓ Pt symOp u₀
    change ((instBitCodecSessCod ℓ Pt (.sym symOp)).encode
        (sessCodIn ℓ Pt (.sym symOp) (symOut ℓ Pt symOp u₀))).length ≤
      fsPrimAnsCap ℓ n (.sym symOp)
    rw [hinv, hu']
    exact sessCod_symEval_fit ℓ Pt n P.C symOp (symIn ℓ Pt symOp x₀)
  · exact nomatch hs
  · exact nomatch g₀
  · cases hq

private theorem finite_bool_lists_le : ∀ k : ℕ, {bs : List Bool | bs.length ≤ k}.Finite
  | 0 => by
    refine (Set.finite_singleton ([] : List Bool)).subset fun bs hbs => ?_
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hbs)
  | k + 1 => by
    have ih := finite_bool_lists_le k
    refine ((Set.finite_singleton ([] : List Bool)).union
      (((ih.image (false :: ·)).union (ih.image (true :: ·))))).subset fun bs hbs => ?_
    rcases bs with _ | ⟨b, tl⟩
    · exact Or.inl rfl
    · have hbs' : (b :: tl).length ≤ k + 1 := hbs
      have htl : tl.length ≤ k := by simp only [List.length_cons] at hbs'; omega
      cases b
      · exact Or.inr (Or.inl ⟨tl, htl, rfl⟩)
      · exact Or.inr (Or.inr ⟨tl, htl, rfl⟩)

private theorem finite_of_inj_encode {α : Type} (enc : α → List Bool)
    (hinj : Function.Injective enc) (cap : ℕ) :
    {y : α | (enc y).length ≤ cap}.Finite :=
  (finite_bool_lists_le cap).preimage hinj.injOn

private theorem inj_of_lawfulBitCodec {α : Type} [c : BitCodec α] (hL : @LawfulBitCodec α c) :
    Function.Injective c.encode := by
  intro x y hxy
  have hx := hL x []
  have hy := hL y []
  rw [List.append_nil] at hx hy
  rw [hxy, hy] at hx
  exact (Prod.mk.inj (Option.some.inj hx)).1.symm

private theorem symCod_lawful (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (symOp : AtomicSymOp) :
    @LawfulBitCodec (SessionPrim.SessOp.Cod ℓ Pt (.sym symOp)) (instBitCodecSessCod ℓ Pt (.sym symOp)) := by
  cases symOp with
  | sessionKeyPairGen => exact lawfulBitCodec_prod lawfulBitCodec_publicKey (lawfulBitCodec_bitVec 256)
  | sessionRootCreateChain => exact lawfulBitCodec_option (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 256))
  | chainStep => exact lawfulBitCodec_option (lawfulBitCodec_prod (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_bitVec 32)) (lawfulBitCodec_bitVec 256))
  | deriveMsgKeys => exact lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) (lawfulBitCodec_prod (lawfulBitCodec_bitVec 128) (lawfulBitCodec_bitVec 32)))
  | aes256CbcEnc | signalMsgEncode => exact lawfulBitCodec_bytes
  | aes256CbcDec => exact lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))
  | signalMsgVerifyMac => exact lawfulBitCodec_bool
  | hmacSha256Op _ => exact lawfulBitCodec_bitVec 256
  | aes256EncBlock | aes256DecBlock => exact lawfulBitCodec_bitVec 128

private theorem fsCovPrimAns_finite {ℓ n : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'}
    (o : { o : (atomicFsOps ℓ Pt C encT).Op // (fsTbl ℓ Pt pe C encT o).isSome = true }) :
    {y | fsCovPrimAns ℓ Pt n o y}.Finite := by
  rcases o with ⟨_ | ptOp | symOp, ho⟩
  · exact nomatch ho
  · cases ptOp
    exact finite_of_inj_encode (BitCodec.encode (α := PublicKey))
      (inj_of_lawfulBitCodec lawfulBitCodec_publicKey) _
  · refine finite_of_inj_encode
      (fun y => (instBitCodecSessCod ℓ Pt (.sym symOp)).encode (sessCodIn ℓ Pt (.sym symOp) y)) ?_ _
    intro y₁ y₂ heq
    have h₁₂ := inj_of_lawfulBitCodec (symCod_lawful ℓ Pt symOp) heq
    have h := congrArg (sessCodOut ℓ Pt (.sym symOp)) h₁₂
    rwa [sessCodOut_in, sessCodOut_in] at h

theorem gsuppFiniteAll_fsSlotPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w) :
    GsuppFiniteAll (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw))
      (fsSlotPadA ℓ Pt C encT w hw n) := by
  refine gsupp_finite_of_ansFinite _ fun g x => ?_
  rcases g with (o | ⟨_, hs⟩ | g₀) | _
  · exact fsCovPrimAns_finite o
  · exact nomatch hs
  · refine finite_of_inj_encode
      (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt ((slotOtccaTargetIface ℓ Pt).cod g₀)
        (adm_noTbl _ (slotOtccaCod_adm (ℓ := ℓ) (Pt := Pt) g₀)))) ?_ _
    intro y₁ y₂ heq
    have hfl : tyFlat ((slotOtccaTargetIface ℓ Pt).cod g₀) = true := by cases g₀ <;> rfl
    rw [sLayPt_layEnc_eq_sLay, sLay_layEnc _ (tyFlat_noTbl _ hfl),
      sLayPt_layEnc_eq_sLay, sLay_layEnc _ (tyFlat_noTbl _ hfl)] at heq
    cases g₀ with
    | enc =>
      exact inj_of_lawfulBitCodec (lawfulBitCodec_option
        (lawfulBitCodec_prod
          (lawfulBitCodec_prod lawfulBitCodec_bytes (lawfulBitCodec_bitVec 64))
          (lawfulBitCodec_bitVec 256))) heq
    | dec =>
      exact inj_of_lawfulBitCodec
        (lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8))) heq
  · exact Set.finite_empty

theorem gsuppFiniteAll_fsCoinPadA {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w) :
    GsuppFiniteAll (fsCoinPadIfaceR ℓ Pt C encT w hw) (fsCoinPadA ℓ Pt C encT w hw n) := by
  refine gsupp_finite_of_ansFinite _ fun g _ => ?_
  rcases g with (o | ⟨_, hs⟩ | g₀) | _
  · exact fsCovPrimAns_finite o
  · exact nomatch hs
  · exact nomatch g₀
  · exact Set.finite_empty

/-! ## 2b. Compiler Holes Infrastructure (`eDepth`/`cDepth`, `fsEMF_eq_fsEMF0`, `inlR`/`reSampC`, Codecs) -/

section HolesInfra

theorem fsOpB_imp_covers {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    (hw : 64 ≤ w) (o : (atomicFsOps ℓ Pt C encT).Op) (ho : fsOpB o) :
    Sum.elim (compMFTbl ℓ Pt w).Covers (fun _ => False) o := by
  rcases o with o₁ | _
  · cases o₁ <;> exact compMFOpB_covers ℓ Pt w hw _ (by first | rfl | exact ho)
  · exact ho

private theorem foldrAll_of_forall {α β : Type} (f : α → β → β) {Q : α → β → Prop}
    (hQ : ∀ x acc, Q x acc) : ∀ (xs : List α) (z : β), foldrAll f Q xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hQ x (xs.foldr f z), foldrAll_of_forall f hQ xs z⟩

private theorem exprOps_imp_calls {S : Sig} {O : Ops S} {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e → ∀ (ρ : Env Γ),
      ExprCalls (fun o _ => P o) e ρ
  | _, _, .var _, _, _ | _, _, .unit, _, _ | _, _, .bool _, _, _ | _, _, .nat _, _, _
  | _, _, .none, _, _ | _, _, .nil, _, _ => trivial
  | _, _, .mulK _ a, h, ρ | _, _, .divK _ a, h, ρ | _, _, .modK _ a, h, ρ | _, _, .not a, h, ρ
  | _, _, .fst a, h, ρ | _, _, .snd a, h, ρ | _, _, .inl a, h, ρ | _, _, .inr a, h, ρ
  | _, _, .some a, h, ρ | _, _, .len a, h, ρ | _, _, .tconst a, h, ρ =>
    exprOps_imp_calls a h ρ
  | _, _, .op _ a, h, ρ => ⟨exprOps_imp_calls a h.2 ρ, h.1⟩
  | _, _, .add a b, h, ρ | _, _, .sub a b, h, ρ | _, _, .lt a b, h, ρ | _, _, .eqN a b, h, ρ
  | _, _, .and a b, h, ρ | _, _, .pair a b, h, ρ | _, _, .cons a b, h, ρ | _, _, .take a b, h, ρ
  | _, _, .appendL _ a b, h, ρ | _, _, .tget a b, h, ρ =>
    ⟨exprOps_imp_calls a h.1 ρ, exprOps_imp_calls b h.2 ρ⟩
  | _, _, .letE a b, h, ρ =>
    ⟨exprOps_imp_calls a h.1 ρ, exprOps_imp_calls b h.2 (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, h, ρ =>
    ⟨exprOps_imp_calls c h.1 ρ, exprOps_imp_calls a h.2.1 ρ, exprOps_imp_calls b h.2.2 ρ⟩
  | _, _, .caseOpt c a b, h, ρ => by
    refine ⟨exprOps_imp_calls c h.1 ρ, ?_⟩
    cases c.eval ρ with
    | none => exact exprOps_imp_calls a h.2.1 ρ
    | some v => exact exprOps_imp_calls b h.2.2 (.cons v ρ)
  | _, _, .caseSum c a b, h, ρ => by
    refine ⟨exprOps_imp_calls c h.1 ρ, ?_⟩
    cases c.eval ρ with
    | inl v => exact exprOps_imp_calls a h.2.1 (.cons v ρ)
    | inr v => exact exprOps_imp_calls b h.2.2 (.cons v ρ)
  | _, _, .findB _ l q, h, ρ | _, _, .anyB _ l q, h, ρ | _, _, .mapB _ l q, h, ρ =>
    ⟨exprOps_imp_calls l h.1 ρ, fun x _ => exprOps_imp_calls q h.2 (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, h, ρ =>
    ⟨exprOps_imp_calls l h.1 ρ, exprOps_imp_calls z h.2.1 ρ,
      foldrAll_of_forall _ (fun x acc => exprOps_imp_calls f h.2.2 (.cons x (.cons acc ρ))) _ _⟩
  | _, _, .tset m k v, h, ρ =>
    ⟨exprOps_imp_calls m h.1 ρ, exprOps_imp_calls k h.2.1 ρ, exprOps_imp_calls v h.2.2 ρ⟩

private theorem compOps_imp_sitesOK {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {P : O.Op → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t), CompOps P cm → ∀ (ρ : Env Γ),
      SitesOK A (fun e _ => ExprOps P e) cm ρ
  | _, _, .ret _, h, _ => h
  | _, _, .bind c k, h, ρ =>
    ⟨compOps_imp_sitesOK A c h.1 ρ, fun x _ => compOps_imp_sitesOK A k h.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, h, ρ =>
    ⟨h.1, fun _ => compOps_imp_sitesOK A c h.2.1 ρ, fun _ => compOps_imp_sitesOK A d h.2.2 ρ⟩
  | _, _, .caseOpt e n s, h, ρ => by
    refine ⟨h.1, ?_⟩
    cases e.eval ρ with
    | none => exact compOps_imp_sitesOK A n h.2.1 ρ
    | some v => exact compOps_imp_sitesOK A s h.2.2 (.cons v ρ)
  | _, _, .caseSum e l r, h, ρ => by
    refine ⟨h.1, ?_⟩
    cases e.eval ρ with
    | inl v => exact compOps_imp_sitesOK A l h.2.1 (.cons v ρ)
    | inr v => exact compOps_imp_sitesOK A r h.2.2 (.cons v ρ)
  | _, _, .sample _ _, h, _ | _, _, .query _ _, h, _ => h
  | _, _, .iter _ _ body, h, ρ =>
    ⟨h.1, fun _ _ a _ => compOps_imp_sitesOK A body h.2 (.cons a ρ)⟩
  | _, _, .findM _ _ p, h, ρ | _, _, .anyM _ _ p, h, ρ | _, _, .mapM _ _ p, h, ρ =>
    ⟨h.1, fun x _ => compOps_imp_sitesOK A p h.2 (.cons x ρ)⟩
  | _, _, .consumeFirstM _ _ p _, h, ρ =>
    ⟨h.1, fun x _ => ⟨compOps_imp_sitesOK A p h.2.1 (.cons x ρ), h.2.2⟩⟩
  | _, _, .foldM _ _ _ body, h, ρ =>
    ⟨h.1, h.2.1, fun _ _ x _ acc _ => compOps_imp_sitesOK A body h.2.2 (.cons x (.cons acc ρ))⟩

/-- Site-weight bundle on any FS target interface `J` using `compSz` (`κc = κw = 1377`). -/
@[expose] def fsSiteD {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J) : SiteD (atomicFsOps ℓ Pt C encT) J :=
  SiteD.ofSize 1377 1377
    (fun o => match o with | .inl o₁ => compSz ℓ Pt w o₁ | .inr _ => fun _ => 0)
    EC.sampX EC.queryX

/-- Unconditional `CompXB` + `X ρ ≤ dynX` for any phase `cm` satisfying `CompOps fsOpB cm`. -/
theorem compXB_le_dynX_of_fsOpB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {C : Crypto}
    {encT : Pt → PublicKey} (hw : 64 ≤ w) {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (A : AnsPred J) (hfin : GsuppFiniteAll J A)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) J Γ t) (hOps : CompOps fsOpB cm) :
    ∃ X, CompXB A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC cm X ∧
      ∀ ρ, X ρ ≤ dynX A (fsSiteD (w := w) EC) cm ρ := by
  rw [fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
  have hCov : CompOps (Sum.elim (compMFTbl ℓ Pt w).Covers (fun _ => False)) cm :=
    CompOps.mono (fsOpB_imp_covers hw) cm hOps
  refine ⟨exactX A (fsEMF0 ℓ Pt C encT w) EC cm,
    compXB_exactX A (fsEMF0 ℓ Pt C encT w) EC hfin cm, fun ρ => ?_⟩
  exact exactX_le_dynX_size A (fsEMF0 ℓ Pt C encT w) EC hfin
    (fsEMF0_opTableOKSize ℓ Pt C encT w hw) EC.sampX EC.queryX
    (fun e _ => ExprOps (Sum.elim (compMFTbl ℓ Pt w).Covers (fun _ => False)) e)
    (fun e ρ he => exprOps_imp_calls e he ρ)
    (by intros; exact le_rfl) (by intros; exact le_rfl)
    cm ρ (compOps_imp_sitesOK A cm hCov ρ)

/-- Tree-depth measure for `exprReq` (`max` on built-ins, `+` only on `findB`/`anyB`/`mapB`/`foldrB`). -/
@[expose] def eDepth {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a =>
      eDepth a + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => max (eDepth a) (eDepth b) + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      max (eDepth c) (max (eDepth a) (eDepth b)) + 1
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => eDepth a + eDepth b + 1
  | _, _, .foldrB _ a b c => eDepth a + eDepth b + eDepth c + 1

/-- Tree-depth measure for `compReq` (`max` over sequential `.bind` and all `asmExtCodeC` holes!). -/
@[expose] def cDepth {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => eDepth e + 1
  | _, _, .bind c k => max (cDepth c) (cDepth k) + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      max (eDepth b) (max (cDepth c) (cDepth d)) + 1
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      max (eDepth e) (cDepth b) + 1
  | _, _, .consumeFirstM _ l p m => max (eDepth l) (max (cDepth p) (eDepth m)) + 1
  | _, _, .foldM _ l z f => max (eDepth l) (max (eDepth z) (cDepth f)) + 1

private theorem eDepth_eq_elim {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      eDepth e = ElimDynTransferBase.eDepth e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a => by
      simp only [eDepth, ElimDynTransferBase.eDepth, eDepth_eq_elim]
  | _, _, .add _ _ | _, _, .sub _ _ | _, _, .lt _ _ | _, _, .eqN _ _ | _, _, .and _ _
  | _, _, .pair _ _ | _, _, .letE _ _ | _, _, .cons _ _ | _, _, .take _ _ | _, _, .appendL _ _ _
  | _, _, .tget _ _ | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _ | _, _, .tset _ _ _
  | _, _, .findB _ _ _ | _, _, .anyB _ _ _ | _, _, .mapB _ _ _ | _, _, .foldrB _ _ _ _ => by
      simp only [eDepth, ElimDynTransferBase.eDepth, eDepth_eq_elim]

private theorem cDepth_eq_elim {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      cDepth c = ElimDynTransferBase.cDepth c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ | _, _, .bind _ _
  | _, _, .ite _ _ _ | _, _, .caseOpt _ _ _ | _, _, .caseSum _ _ _
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _
  | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => by
      simp only [cDepth, ElimDynTransferBase.cDepth, eDepth_eq_elim, cDepth_eq_elim]

theorem exprReq_le_eDepth {S : Sig} {O : Ops S} (E : ExtCode O) (hR : ExtR 7 E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprReq E e ≤ 7 * eDepth e := by
  intro Γ t e; rw [eDepth_eq_elim]; exact ElimDynTransferBase.exprReq_le_eDepth E hR e

theorem compReq_asm_le_cDepth {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (E : ExtCode O) (hR : ExtR 7 E) (sc : SampCode I) (qc : QueryCode I)
    (hsc : ∀ s, sc.rS s ≤ 5) (hqc : ∀ g, qc.rQ g ≤ 5) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      compReq E (asmExtCodeC sc qc concreteCompMapCfmCode) cm ≤ 7 * cDepth cm := by
  intro Γ t cm; rw [cDepth_eq_elim]
  exact ElimDynTransferBase.compReq_asm_le_cDepth E hR sc qc hsc hqc cm

theorem eDepth_renameM {S : Sig} {O : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (f : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      eDepth (e.renameM f) = eDepth e := by
  intro Γ Δ t e f; rw [eDepth_eq_elim, eDepth_eq_elim]; exact ElimDynTransferBase.eDepth_renameM f e

theorem cDepth_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
      (f : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      cDepth (c.renameM f) = cDepth c := by
  intro Γ Δ t c f; rw [cDepth_eq_elim, cDepth_eq_elim]; exact ElimDynTransferBase.cDepth_renameM f c

theorem cDepth_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (r : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), cDepth (Comp.inlR I r c) = cDepth c := by
  intro Γ t c; rw [cDepth_eq_elim, cDepth_eq_elim]; exact ElimDynTransferBase.cDepth_inlR I r c

theorem cDepth_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), cDepth (reSampC f c) = cDepth c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by dsimp only [reSampC, cDepth]; rw [cDepth_reSampC f c, cDepth_reSampC f k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      dsimp only [reSampC, cDepth]; rw [cDepth_reSampC f c, cDepth_reSampC f d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [reSampC, cDepth]; rw [cDepth_reSampC f b]

theorem eDepth_pos {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ eDepth e := by
  intro Γ t e
  cases e <;> simp only [eDepth] <;> omega

theorem cDepth_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (hpost : ∀ o (h : (tbl o).isSome = true) Γ, eDepth (((tbl o).get h).postE Γ) ≤ 2) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      cDepth (liftE I E tbl (noStbl I) e) ≤ 5 * eDepth e := by
  have hguard : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (c : Comp O (withOpQ I E tbl (noStbl I)) Γ t),
      cDepth c ≤ 5 * eDepth e →
      cDepth (Computational.Proofs.ReductionDsl.OpQuery.guardQ tbl e c) ≤ 5 * eDepth e := by
    intro Γ t e c hc
    have he := eDepth_pos e
    unfold Computational.Proofs.ReductionDsl.OpQuery.guardQ
    split_ifs
    · simp only [cDepth]; omega
    · exact hc
  intro Γ₀ t₀ e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [liftE, cDepth, eDepth]; omega
  | @op Γ' o a iha =>
    have ha := eDepth_pos a
    dsimp only [liftE]
    split_ifs with h
    · simp only [cDepth, eDepth, Nat.mul_add, Nat.mul_one]
      have := iha
      have hp : eDepth (Γ := (withOpQ I E tbl (noStbl I)).cod (.inl ⟨o, h⟩) :: O.dom o :: Γ')
          (((tbl o).get h).postE Γ') ≤ 2 := hpost o h Γ'
      omega
    · refine hguard _ _ ?_
      simp only [cDepth, eDepth]; omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha | inl a iha
  | inr a iha | some a iha | len a iha | tconst a iha =>
    refine hguard _ _ ?_
    simp only [cDepth, eDepth]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    refine hguard _ _ ?_
    simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM]; omega
  | letE a b iha ihb =>
    refine hguard _ _ ?_
    simp only [cDepth, eDepth]; omega
  | ite c a b ihc iha ihb =>
    refine hguard _ _ ?_
    simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM]; omega
  | caseOpt c a b ihc iha ihb =>
    refine hguard _ _ ?_
    simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM]; omega
  | caseSum c a b ihc iha ihb =>
    refine hguard _ _ ?_
    simp only [cDepth, eDepth, cDepth_renameM]; omega
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    refine hguard _ _ ?_
    simp only [cDepth, eDepth, cDepth_renameM]; omega
  | foldrB _ a b c iha ihb ihc =>
    have := eDepth_pos a; have := eDepth_pos b; have := eDepth_pos c
    refine hguard _ _ ?_
    simp only [cDepth, eDepth, Comp.wk2, cDepth_renameM]; omega
  | tset a b c iha ihb ihc =>
    have := eDepth_pos a; have := eDepth_pos b; have := eDepth_pos c
    refine hguard _ _ ?_
    simp only [cDepth, eDepth, Comp.wk1, Comp.wk2, cDepth_renameM]; omega

theorem cDepth_liftC_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (hpost : ∀ o (h : (tbl o).isSome = true) Γ, eDepth (((tbl o).get h).postE Γ) ≤ 2) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      cDepth (liftC I E tbl (noStbl I) c) ≤ 5 * cDepth c := by
  intro Γ t c
  induction c with
  | ret e =>
    have := cDepth_liftE_le I E tbl hpost e
    simp only [liftC, cDepth]; omega
  | bind c k ihc ihk =>
    simp only [liftC, cDepth]; omega
  | ite b c d ihc ihd =>
    have := cDepth_liftE_le I E tbl hpost b
    dsimp only [liftC]
    split_ifs <;> simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM] <;> omega
  | caseOpt e n s ihn ihs =>
    have := cDepth_liftE_le I E tbl hpost e
    dsimp only [liftC]
    split_ifs <;> simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM] <;> omega
  | caseSum e l r ihl ihr =>
    have := cDepth_liftE_le I E tbl hpost e
    dsimp only [liftC]
    split_ifs <;> simp only [cDepth, eDepth, cDepth_renameM] <;> omega
  | sample s e =>
    have := cDepth_liftE_le I E tbl hpost e
    have := eDepth_pos e
    simp only [liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte]; change eDepth e + 1 ≤ 5 * (eDepth e + 1); omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | query g e =>
    have := cDepth_liftE_le I E tbl hpost e
    have := eDepth_pos e
    dsimp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte]; change eDepth e + 1 ≤ 5 * (eDepth e + 1); omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
    have := cDepth_liftE_le I E tbl hpost e
    dsimp only [liftC]
    split_ifs <;> simp only [cDepth, eDepth, cDepth_renameM] <;> omega
  | consumeFirstM _ l p m ihp =>
    have := cDepth_liftE_le I E tbl hpost l
    have := cDepth_liftE_le I E tbl hpost m
    have := eDepth_pos l; have := eDepth_pos m
    dsimp only [liftC]
    split_ifs <;> simp only [cDepth, eDepth, cDepth_renameM] <;> omega
  | foldM _ l z f ihf =>
    have := cDepth_liftE_le I E tbl hpost l
    have := cDepth_liftE_le I E tbl hpost z
    dsimp only [liftC]
    split_ifs <;> simp only [cDepth, eDepth, Comp.wk1, cDepth_renameM] <;> omega

/-- Per-phase heap step `Δ` for all 4 two-stage ratchet reductions. -/
@[expose] def fsRatchetDelta (ℓ n q : ℕ) : ℕ :=
  fsOtherTD ℓ n + 35 * (2 ^ 29 * (fsQ q + 1)) + fsOtherXMax ℓ n q + 16

theorem fits_hmax_fsRatchetDelta {ℓ w n qep q tS : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (htS : tS ≤ fsOtherTS ℓ q) :
    Fits w (Hmax (fsHB ℓ n) (fsRatchetDelta ℓ n q) (fsQ q + fsQ q + 2) + tS) := by
  have hhead : Fits w (2 ^ 43 * (q + 3) ^ 2 + 2048 * (w + 1) * (q + 3) * (n + 1)) :=
    sessionRAMTimeMax_fits_headroom hW
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hw64 : 64 ≤ w := hWin.1
  have hwn : 65 * ((q + 3) * (n + 1)) ≤ (w + 1) * ((q + 3) * (n + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  refine fits_mono hhead ?_
  dsimp only [Hmax, fsFB, fsHB,
    Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot,
    fsRatchetDelta, fsOtherTD, fsOtherXMax, fsOtherTS] at htS ⊢
  nlinarith

theorem mem_gsupp_bind_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {α β : Type} {m : OracleComp (unifSpec + wireSpec I) α}
    {k : α → OracleComp (unifSpec + wireSpec I) β} {v : β} :
    v ∈ gsupp I A (m >>= k) ↔ ∃ x ∈ gsupp I A m, v ∈ gsupp I A (k x) := by
  refine ⟨mem_gsupp_bind, fun ⟨x, hx, hv⟩ => ?_⟩
  change some v ∈ support (simulateQ (ansGuard I A) (m >>= k)).run
  simp only [simulateQ_bind, OptionT.run_bind, Option.elimM, mem_support_bind_iff]
  exact ⟨some x, hx, hv⟩

/-- Exact `gsupp` of coin-only `simulateQ (wireCoins I) p`. -/
theorem gsupp_wireCoins_eq {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (A : AnsPred I) {α : Type} (p : ProbComp α) :
    gsupp I A (simulateQ (wireCoins I) p) = support p := by
  apply Set.Subset.antisymm (gsupp_coins_subset A p)
  induction p using OracleComp.inductionOn with
  | pure a =>
    intro y hy
    cases Set.mem_singleton_iff.mp (by simpa [support_pure] using hy)
    simp [gsupp]
  | query_bind u mx ih =>
    intro y hy
    rw [mem_support_bind_iff] at hy
    obtain ⟨v, _, hy'⟩ := hy
    change some y ∈ support (simulateQ (ansGuard I A)
      (liftM ((unifSpec + wireSpec I).query (.inl u)) >>=
        fun z => simulateQ (wireCoins I) (mx z))).run
    rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff]
    exact ⟨v, by simp [support_liftM], ih v hy'⟩

/-- Semireducible answer-predicate pullback across `Iface.addRest` (keeps `implicit`-transparency
tactics well-typed without exposing `Iface.addRest.Tag`). -/
@[expose] def AnsPred.inl {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {r : RestQ S T} (A : AnsPred (Iface.addRest I r)) : AnsPred I :=
  fun g x y => A (.inl g) x y

/-- Semireducible answer-predicate pullback across `reSampI`. -/
@[expose] def AnsPred.reSamp {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (A : AnsPred I) : AnsPred (reSampI I f) :=
  fun g x y => A g x y

theorem mem_gsupp_query_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (A : AnsPred I) {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (ρ : Env Γ)
    (y : (I.cod g).denote) :
    y ∈ gsupp I A (wireEval (.query g e : Comp O I Γ _) ρ) ↔ A g (e.eval ρ) y :=
  ⟨fun h => gsupp_query_inr_subset A g (e.eval ρ) h, mem_gsupp_query A g (e.eval ρ) y⟩

/-- Exact `gsupp` transfer across `Comp.inlR`. -/
theorem gsupp_inlR_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (r : RestQ S T) (A : AnsPred (Iface.addRest I r)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      gsupp (Iface.addRest I r) A (wireEval (Comp.inlR I r c) ρ) =
        gsupp I (AnsPred.inl A) (wireEval c ρ) :=
  ElimDynTransferBase.gsupp_inlR_eq I r A

/-- Exact `compFitsW` transfer across `Comp.inlR`. -/
theorem compFitsW_inlR_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (I : Iface S T) (r : RestQ S T) (A : AnsPred (Iface.addRest I r)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compFitsW w enc A (Comp.inlR I r c) ρ ↔
        compFitsW w enc (AnsPred.inl A) c ρ :=
  ElimDynTransferBase.compFitsW_inlR_iff I r w enc A


theorem reSampC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
      (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ :=
  fun c ξ => ElimDynTransferBase.reSampC_renameM f ξ c

/-- Exact `gsupp` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem gsupp_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      gsupp (reSampI I f) (AnsPred.reSamp f A) (wireEval (reSampC f c) ρ) =
        gsupp I A (wireEval c ρ) := by
  intro Γ t c
  induction c with
  | ret e => intro ρ; ext v; simp [reSampC, wireEval, gsupp]
  | bind c k ihc ihk =>
    intro ρ; ext v; dsimp only [reSampC, wireEval]
    simp only [mem_gsupp_bind_iff, ihc ρ, ihk]
  | ite b _ _ ihc ihd =>
    intro ρ; dsimp only [reSampC, wireEval]; cases b.eval ρ <;> [exact ihd ρ; exact ihc ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr =>
    intro ρ; dsimp only [reSampC, wireEval]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | sample s e =>
    intro ρ
    exact (gsupp_wireCoins_eq (reSampI I f) (AnsPred.reSamp f A) (f s (e.eval ρ))).trans
      ((hsupp s (e.eval ρ)).trans (gsupp_wireCoins_eq I A (I.smp.samp s (e.eval ρ))).symm)
  | query g e => intro _; rfl
  | iter n e body ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    have hloop : ∀ k,
        gsupp (reSampI I f) (AnsPred.reSamp f A) (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)) =
        gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) := by
      intro k
      induction k with
      | zero => ext v; simp [iterM, gsupp]
      | succ k' ihk =>
        ext v
        rw [Computational.Proofs.WordRAM.Compile.CompIter.iterM_succ',
          Computational.Proofs.WordRAM.Compile.CompIter.iterM_succ']
        simp only [mem_gsupp_bind_iff, ihk, ih]
    exact hloop n
  | findM K l _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => ext v; simp [findML, gsupp]
    | cons x xs ihxs =>
      ext v; dsimp only [findML]
      simp only [mem_gsupp_bind_iff, ih (.cons x ρ)]
      refine exists_congr fun b => and_congr_right fun _ => ?_
      cases b <;> [simp only [Bool.false_eq_true, ↓reduceIte, ihxs];
        simp only [↓reduceIte, gsupp, simulateQ_pure, OptionT.run_pure, support_pure]]
  | anyM K l _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => ext v; simp [anyML, gsupp]
    | cons x xs ihxs =>
      ext v; dsimp only [anyML]
      simp only [mem_gsupp_bind_iff, ih (.cons x ρ)]
      refine exists_congr fun b => and_congr_right fun _ => ?_
      cases b <;> [simp only [Bool.false_eq_true, ↓reduceIte, ihxs];
        simp only [↓reduceIte, gsupp, simulateQ_pure, OptionT.run_pure, support_pure]]
  | mapM K l _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => ext v; simp [mapML, gsupp]
    | cons x xs ihxs =>
      ext v; dsimp only [mapML]
      simp only [mem_gsupp_bind_iff, ih (.cons x ρ), ihxs]
      exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
        and_congr_right fun _ => by simp [gsupp]
  | consumeFirstM K l _ _ ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    induction (l.eval ρ).take K with
    | nil => ext v; simp [consumeFirstML, gsupp]
    | cons x xs ihxs =>
      ext v; dsimp only [consumeFirstML]
      simp only [mem_gsupp_bind_iff, ih (.cons x ρ)]
      refine exists_congr fun b => and_congr_right fun _ => ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_gsupp_bind_iff, ihxs]
        exact exists_congr fun _ => and_congr_right fun _ => by simp [gsupp]
      · simp [gsupp]
  | foldM K l z body ih =>
    intro ρ; dsimp only [reSampC, wireEval]
    have hloop : ∀ xs acc,
        gsupp (reSampI I f) (AnsPred.reSamp f A)
          (foldML (fun x acc => wireEval (reSampC f body) (.cons x (.cons acc ρ))) acc xs) =
        gsupp I A
          (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ))) acc xs) := by
      intro xs
      induction xs with
      | nil => intro acc; ext v; simp [foldML, gsupp]
      | cons x xs' ihxs =>
        intro acc; ext v; dsimp only [foldML]
        simp only [mem_gsupp_bind_iff, ih (.cons x (.cons acc ρ)), ihxs]
    exact hloop ((l.eval ρ).take K) (z.eval ρ)

/-- Exact `compFitsW` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem compFitsW_reSampC_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      compFitsW (I := reSampI I f) w enc (AnsPred.reSamp f A) (reSampC f c) ρ ↔
        compFitsW w enc A c ρ := by
  intro Γ t c
  induction c with
  | ret _ | query _ _ => intro _; exact Iff.rfl
  | sample s e =>
    intro ρ
    dsimp only [reSampC, compFitsW, reSampI]
    rw [hsupp s (e.eval ρ)]
  | bind c k ihc ihk =>
    intro ρ
    dsimp only [reSampC, compFitsW]
    rw [ihc ρ, gsupp_reSampC_eq f hsupp A c ρ]
    exact and_congr_right fun _ => forall₂_congr fun x _ => and_congr_right fun _ => ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    intro ρ; dsimp only [reSampC, compFitsW]; cases b.eval ρ <;> simp [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; dsimp only [reSampC, compFitsW]
    cases e.eval ρ <;> [exact and_congr_right fun _ => ihn ρ; exact and_congr_right fun _ => ihs _]
  | caseSum e _ _ ihl ihr =>
    intro ρ; dsimp only [reSampC, compFitsW]
    cases e.eval ρ <;> [exact and_congr_right fun _ => ihl _; exact and_congr_right fun _ => ihr _]
  | iter n e body ih =>
    intro ρ; dsimp only [reSampC, compFitsW]
    have hloop : ∀ j,
        gsupp (reSampI I f) (AnsPred.reSamp f A) (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) j (e.eval ρ)) =
        gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)) := by
      intro j
      simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.iter j e body) ρ
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun j _ => ?_
    rw [hloop j]
    exact forall₂_congr fun a _ => and_congr_right fun _ => ih (.cons a ρ)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    intro ρ; dsimp only [reSampC, compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x _ => ih (.cons x ρ)
  | consumeFirstM _ _ _ _ ih =>
    intro ρ; dsimp only [reSampC, compFitsW]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun x _ => and_congr_left fun _ => ih (.cons x ρ)
  | foldM K l z body ih =>
    intro ρ; dsimp only [reSampC, compFitsW]
    have hloop : ∀ j,
        gsupp (reSampI I f) (AnsPred.reSamp f A)
          (foldML (fun x acc => wireEval (reSampC f body) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) =
        gsupp I A
          (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take j)) := by
      intro j
      simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.foldM j l z body) ρ
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun j _ => forall₂_congr fun x _ => ?_
    rw [hloop j]
    exact forall₂_congr fun acc _ => and_congr_right fun _ => ih (.cons x (.cons acc ρ))

/-- Exact `dynX` transfer across `reSampC` whenever `f` preserves sampler `support`. -/
theorem dynX_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (f : SampFn I) (hsupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    (A : AnsPred I) (W : SiteD O (reSampI I f)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ρ : Env Γ),
      dynX (I := reSampI I f) (AnsPred.reSamp f A) W (reSampC f c) ρ =
        dynX A ⟨W.f, W.s, W.q⟩ c ρ := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ | query _ _ => intro _; rfl
  | bind c k ihc ihk =>
    intro ρ; dsimp only [reSampC, dynX]
    rw [ihc ρ, gsupp_reSampC_eq f hsupp A c ρ]
    congr 1; congr 1; ext v; simp only [Set.mem_image]
    exact exists_congr fun x => and_congr_right fun _ => by rw [ihk (.cons x ρ)]
  | ite b _ _ ihc ihd =>
    intro ρ; dsimp only [reSampC, dynX]; cases b.eval ρ <;> simp [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; dsimp only [reSampC, dynX]; cases e.eval ρ <;> simp [ihn ρ, ihs]
  | caseSum e _ _ ihl ihr =>
    intro ρ; dsimp only [reSampC, dynX]; cases e.eval ρ <;> simp [ihl, ihr]
  | iter n e body ih =>
    intro ρ; dsimp only [reSampC, dynX]
    have hloop : ∀ k,
        gsupp (reSampI I f) (AnsPred.reSamp f A) (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)) =
        gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) := by
      intro k
      simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.iter k e body) ρ
    congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred]
    refine exists_congr fun k => and_congr_right fun _ => ?_
    rw [hloop k]
    exact exists_congr fun a => and_congr_right fun _ => by rw [ih (.cons a ρ)]
  | findM K l _ ih | anyM K l _ ih | mapM K l _ ih =>
    intro ρ; dsimp only [reSampC, dynX]; congr 1; congr 1; funext x; exact ih (.cons x ρ)
  | consumeFirstM K l _ _ ih =>
    intro ρ; dsimp only [reSampC, dynX]; congr 1; congr 1; funext x; rw [ih (.cons x ρ)]
  | foldM K l z body ih =>
    intro ρ; dsimp only [reSampC, dynX]
    have hloop : ∀ k,
        gsupp (reSampI I f) (AnsPred.reSamp f A)
          (foldML (fun x acc => wireEval (reSampC f body) (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) =
        gsupp I A
          (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ)))
            (z.eval ρ) ((l.eval ρ).take k)) := by
      intro k
      simpa [reSampC, wireEval] using gsupp_reSampC_eq f hsupp A (.foldM k l z body) ρ
    congr 1; congr 1; congr 1; ext v; simp only [Set.mem_ofPred]
    refine exists_congr fun k => and_congr_right fun _ => exists_congr fun x => and_congr_right fun _ => ?_
    rw [hloop k]
    exact exists_congr fun acc => and_congr_right fun _ => by rw [ih (.cons x (.cons acc ρ))]


/-- Every `qFree` expression lifts syntactically to `.ret e`. -/
theorem liftE_of_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} (hq : qFree tbl e = true) :
    liftE I E tbl (noStbl I) e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
    have hnone : (tbl o).isSome = false := by
      simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq; exact hq.1
    simp only [liftE, hnone, Bool.false_eq_true, ↓reduceDIte, guardQ, hq, ↓reduceIte]
  | _ => simp only [liftE, guardQ, hq, ↓reduceIte]

theorem qFree_of_noOpE {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}, noOpE e = true → qFree tbl e = true := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op _ _ _ => intro h; exact Bool.noConfusion h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb
  | mapB _ _ _ iha ihb | letE _ _ iha ihb | tget _ _ iha ihb =>
    intro h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [qFree, iha h.1, ihb h.2, Bool.and_self]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    intro h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [qFree, ihc h.1.1, iha h.1.2, ihb h.2, Bool.and_self]

theorem exprWork_of_noOpE {S : Sig} {O : Ops S} (opX : (o : O.Op) → (O.dom o).denote → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} (ρ : Env Γ),
      noOpE e = true → exprWork opX e ρ = 0 := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op _ _ _ => intro _ h; exact Bool.noConfusion h
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => intro ρ h; exact ih ρ h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | tget _ _ iha ihb =>
    intro ρ h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, iha ρ h.1, ihb ρ h.2]
  | letE _ _ iha ihb =>
    intro ρ h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, iha ρ h.1, ihb _ h.2]
  | ite c _ _ ihc iha ihb =>
    intro ρ h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihc ρ h.1.1, iha ρ h.1.2, ihb ρ h.2, max_self]
  | caseOpt c _ _ ihc iha ihb =>
    intro ρ h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihc ρ h.1.1]
    cases c.eval ρ <;> simp [iha ρ h.1.2, ihb _ h.2]
  | caseSum c _ _ ihc iha ihb =>
    intro ρ h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihc ρ h.1.1]
    cases c.eval ρ <;> simp [iha _ h.1.2, ihb _ h.2]
  | findB K l _ ihl ihp | anyB K l _ ihl ihp | mapB K l _ ihl ihp =>
    intro ρ h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihl ρ h.1, Nat.zero_add,
      Computational.Proofs.ReductionDsl.CostAlg.Work.loopX]
    induction (l.eval ρ).take K with
    | nil => rfl
    | cons x xs ihxs =>
      rw [List.map_cons, List.sum_cons, ihp _ h.2, Nat.zero_add]
      exact ihxs
  | foldrB K l _ _ ihl ihz ihf =>
    intro ρ h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihl ρ h.1.1, ihz ρ h.1.2, Nat.zero_add]
    induction (l.eval ρ).take K with
    | nil => rfl
    | cons x xs ihxs =>
      dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX]
      rw [ihf _ h.2, Nat.zero_add]
      exact ihxs
  | tset _ _ _ ihm ihi iha =>
    intro ρ h
    simp only [noOpE, Bool.and_eq_true] at h
    simp only [exprWork, ihm ρ h.1.1, ihi ρ h.1.2, iha ρ h.2]

theorem eDepth_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {D : ℕ} (hD : 1 ≤ D)
    (hOp : ∀ o, eDepth (M.opMacro o) ≤ D) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      eDepth (compilePureExpr M e) ≤ (D + 1) * eDepth e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [compilePureExpr, eDepth, Nat.mul_one]; omega
  | op o a iha =>
    have ho := hOp o
    have ha := Nat.mul_le_mul_left (D + 1) (eDepth_pos a)
    simp only [compilePureExpr, eDepth, Expr.wkTop1, eDepth_renameM, Nat.mul_add, Nat.mul_one] at ha ⊢
    omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    simp only [compilePureExpr, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    simp only [compilePureExpr, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | foldrB _ a b c iha ihb ihc =>
    simp only [compilePureExpr, eDepth, Nat.mul_add, Nat.mul_one]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
    simp only [compilePureExpr, eDepth, Nat.mul_add, Nat.mul_one]
    have h1 := iha.trans (Nat.mul_le_mul_left _ (Nat.le_max_left (eDepth a) (eDepth b)))
    have h2 := ihb.trans (Nat.mul_le_mul_left _ (Nat.le_max_right (eDepth a) (eDepth b)))
    omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    simp only [compilePureExpr, eDepth, Nat.mul_add, Nat.mul_one]
    have h1 := iha.trans (Nat.mul_le_mul_left _
      ((Nat.le_max_left (eDepth a) (eDepth b)).trans (Nat.le_max_right (eDepth c) _)))
    have h2 := ihb.trans (Nat.mul_le_mul_left _
      ((Nat.le_max_right (eDepth a) (eDepth b)).trans (Nat.le_max_right (eDepth c) _)))
    have h3 := ihc.trans (Nat.mul_le_mul_left _
      (Nat.le_max_left (eDepth c) (max (eDepth a) (eDepth b))))
    omega

theorem cDepth_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {D : ℕ} (hD : 1 ≤ D)
    (hOp : ∀ o, eDepth (M.opMacro o) ≤ D)
    (hSamp : ∀ s, cDepth (M.sampMacro s) ≤ D)
    (hQuery : ∀ g, cDepth (M.queryMacro g) ≤ D) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      cDepth (compilePureComp M c) ≤ (D + 2) * cDepth c := by
  have he_le : ∀ {Γ₀ : List (Ty S₁)} {t₀ : Ty S₁} (e : Expr O₁ Γ₀ t₀),
      eDepth (compilePureExpr M e) ≤ (D + 2) * eDepth e :=
    fun e => (eDepth_compilePureExpr_le M hD hOp e).trans (Nat.mul_le_mul_right _ (by omega))
  intro Γ t c
  induction c with
  | ret e =>
    have he := he_le e
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]; omega
  | bind c k ihc ihk =>
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]
    have h1 := ihc.trans (Nat.mul_le_mul_left _ (Nat.le_max_left (cDepth c) (cDepth k)))
    have h2 := ihk.trans (Nat.mul_le_mul_left _ (Nat.le_max_right (cDepth c) (cDepth k)))
    omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]
    have h1 := (he_le b).trans (Nat.mul_le_mul_left _
      (Nat.le_max_left (eDepth b) (max (cDepth c) (cDepth d))))
    have h2 := ihc.trans (Nat.mul_le_mul_left _
      ((Nat.le_max_left (cDepth c) (cDepth d)).trans (Nat.le_max_right (eDepth b) _)))
    have h3 := ihd.trans (Nat.mul_le_mul_left _
      ((Nat.le_max_right (cDepth c) (cDepth d)).trans (Nat.le_max_right (eDepth b) _)))
    omega
  | sample s e =>
    have he := eDepth_compilePureExpr_le M hD hOp e
    have hs := hSamp s
    have hp := eDepth_pos e
    have hle : (D + 1) * eDepth e + eDepth e = (D + 2) * eDepth e := by ring
    simp only [compilePureComp, cDepth, compWkTop1, cDepth_renameM, Nat.mul_add, Nat.mul_one]
    omega
  | query g e =>
    have he := eDepth_compilePureExpr_le M hD hOp e
    have hq := hQuery g
    have hp := eDepth_pos e
    have hle : (D + 1) * eDepth e + eDepth e = (D + 2) * eDepth e := by ring
    simp only [compilePureComp, cDepth, compWkTop1, cDepth_renameM, Nat.mul_add, Nat.mul_one]
    omega
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]
    have h1 := (he_le e).trans (Nat.mul_le_mul_left _ (Nat.le_max_left (eDepth e) (cDepth b)))
    have h2 := ihb.trans (Nat.mul_le_mul_left _ (Nat.le_max_right (eDepth e) (cDepth b)))
    omega
  | consumeFirstM _ l p m ihp =>
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]
    have h1 := (he_le l).trans (Nat.mul_le_mul_left _
      (Nat.le_max_left (eDepth l) (max (cDepth p) (eDepth m))))
    have h2 := ihp.trans (Nat.mul_le_mul_left _
      ((Nat.le_max_left (cDepth p) (eDepth m)).trans (Nat.le_max_right (eDepth l) _)))
    have h3 := (he_le m).trans (Nat.mul_le_mul_left _
      ((Nat.le_max_right (cDepth p) (eDepth m)).trans (Nat.le_max_right (eDepth l) _)))
    omega
  | foldM _ l z f ihf =>
    simp only [compilePureComp, cDepth, Nat.mul_add, Nat.mul_one]
    have h1 := (he_le l).trans (Nat.mul_le_mul_left _
      (Nat.le_max_left (eDepth l) (max (eDepth z) (cDepth f))))
    have h2 := (he_le z).trans (Nat.mul_le_mul_left _
      ((Nat.le_max_left (eDepth z) (cDepth f)).trans (Nat.le_max_right (eDepth l) _)))
    have h3 := ihf.trans (Nat.mul_le_mul_left _
      ((Nat.le_max_right (eDepth z) (cDepth f)).trans (Nat.le_max_right (eDepth l) _)))
    omega

/-! ### `dynX` upper-bound combinators -/

theorem dynX_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t u : Ty S}
    {c : Comp O I Γ t} {k : Comp O I (t :: Γ) u} {ρ : Env Γ} {B₁ B₂ : ℕ}
    (hc : dynX A W c ρ ≤ B₁)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), dynX A W k (.cons x ρ) ≤ B₂) :
    dynX A W (.bind c k) ρ ≤ B₁ + B₂ := by
  dsimp only [dynX]
  refine Nat.add_le_add hc (csSup_le' ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact hk x hx


theorem dynX_ite_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {B₀ B₁ : ℕ}
    (hb : exprWork W.f b ρ ≤ B₀)
    (hc : b.eval ρ = true → dynX A W c ρ ≤ B₁)
    (hd : b.eval ρ = false → dynX A W d ρ ≤ B₁) :
    dynX A W (.ite b c d) ρ ≤ B₀ + B₁ := by
  dsimp only [dynX]
  cases h : b.eval ρ <;> [have := hd h; have := hc h] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem dynX_caseOpt_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t u : Ty S}
    {e : Expr O Γ (.opt t)} {n : Comp O I Γ u} {s : Comp O I (t :: Γ) u} {ρ : Env Γ} {B₀ B₁ : ℕ}
    (he : exprWork W.f e ρ ≤ B₀)
    (hn : e.eval ρ = none → dynX A W n ρ ≤ B₁)
    (hs : ∀ x, e.eval ρ = some x → dynX A W s (.cons x ρ) ≤ B₁) :
    dynX A W (.caseOpt e n s) ρ ≤ B₀ + B₁ := by
  dsimp only [dynX]
  rcases h : e.eval ρ with _ | x <;> [have := hn h; have := hs x h] <;> dsimp only [Option.elim] <;> omega

theorem dynX_caseSum_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t₁ t₂ u : Ty S}
    {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) u} {r : Comp O I (t₂ :: Γ) u}
    {ρ : Env Γ} {B₀ B₁ : ℕ}
    (he : exprWork W.f e ρ ≤ B₀)
    (hl : ∀ x, e.eval ρ = .inl x → dynX A W l (.cons x ρ) ≤ B₁)
    (hr : ∀ y, e.eval ρ = .inr y → dynX A W r (.cons y ρ) ≤ B₁) :
    dynX A W (.caseSum e l r) ρ ≤ B₀ + B₁ := by
  dsimp only [dynX]
  rcases h : e.eval ρ with x | y <;> [have := hl x h; have := hr y h] <;> dsimp only [Sum.elim] <;> omega

theorem dynX_iter_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {n : ℕ} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t} {ρ : Env Γ} {B₀ B₁ : ℕ}
    (he : exprWork W.f e ρ ≤ B₀)
    (hb : ∀ k < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)),
      dynX A W body (.cons a ρ) ≤ B₁) :
    dynX A W (.iter n e body) ρ ≤ B₀ + n * B₁ := by
  dsimp only [dynX]
  refine Nat.add_le_add he (Nat.mul_le_mul_left n (csSup_le' ?_))
  rintro _ ⟨k, hk, a, ha, rfl⟩
  exact hb k hk a ha

private theorem sum_map_le_const {α : Type} (g : α → ℕ) (B : ℕ) :
    ∀ (xs : List α), (∀ x ∈ xs, g x ≤ B) → (xs.map g).sum ≤ xs.length * B
  | [], _ => by simp
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := sum_map_le_const g B xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

theorem dynX_findM_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {K : ℕ} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} {ρ : Env Γ} {B₀ B₁ : ℕ}
    (hl : exprWork W.f l ρ ≤ B₀)
    (hp : ∀ x ∈ (l.eval ρ).take K, dynX A W p (.cons x ρ) ≤ B₁) :
    dynX A W (.findM K l p) ρ ≤ B₀ + ((l.eval ρ).take K).length * B₁ :=
  Nat.add_le_add hl (sum_map_le_const _ B₁ _ hp)

theorem dynX_anyM_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t : Ty S}
    {K : ℕ} {l : Expr O Γ (.list t)} {p : Comp O I (t :: Γ) .bool} {ρ : Env Γ} {B₀ B₁ : ℕ}
    (hl : exprWork W.f l ρ ≤ B₀)
    (hp : ∀ x ∈ (l.eval ρ).take K, dynX A W p (.cons x ρ) ≤ B₁) :
    dynX A W (.anyM K l p) ρ ≤ B₀ + ((l.eval ρ).take K).length * B₁ :=
  Nat.add_le_add hl (sum_map_le_const _ B₁ _ hp)

theorem dynX_foldM_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {A : AnsPred I} {W : SiteD O I} {Γ : List (Ty S)} {t u : Ty S}
    {K : ℕ} {l : Expr O Γ (.list t)} {z : Expr O Γ u} {f : Comp O I (t :: u :: Γ) u}
    {ρ : Env Γ} {Bl Bz Bf : ℕ}
    (hl : exprWork W.f l ρ ≤ Bl) (hz : exprWork W.f z ρ ≤ Bz)
    (hf : ∀ k < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)),
      dynX A W f (.cons x (.cons acc ρ)) ≤ Bf) :
    dynX A W (.foldM K l z f) ρ ≤ Bl + Bz + K * Bf := by
  dsimp only [dynX]
  refine Nat.add_le_add (Nat.add_le_add hl hz) (Nat.mul_le_mul_left K (csSup_le' ?_))
  rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
  exact hf k hk x hx acc hacc

end HolesInfra

/-! ## 2c. 6-phase `fsRatchet2StageRC` deserializers and serializers -/

section Ratchet2StageCodecs

/-- Combined per-query predicate on `FsPubG Pt ℓ` provided by `(sessionClassesAbs Pt ℓ w n q).pub`. -/
@[expose] def PubQIn (Pt : Type) [BitCodec Pt] (ℓ w n : ℕ) (t : (FsPubG Pt ℓ).Domain) : Prop :=
  pubQueryFit ℓ n t ∧
    natFieldsFit 60 (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc t ∧
    natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc t

private theorem allGameQueries_and_iff {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α} :
    AllGameQueries (fun t => P t ∧ Q t) oa ↔ AllGameQueries P oa ∧ AllGameQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind qy mx ih =>
    rcases qy with u | t
    · exact ⟨fun h => ⟨fun v => ((ih v).mp (h v)).1, fun v => ((ih v).mp (h v)).2⟩,
        fun ⟨h1, h2⟩ v => (ih v).mpr ⟨h1 v, h2 v⟩⟩
    · exact ⟨fun ⟨⟨hp, hq⟩, hm⟩ => ⟨⟨hp, fun y => ((ih y).mp (hm y)).1⟩,
        ⟨hq, fun y => ((ih y).mp (hm y)).2⟩⟩,
        fun ⟨⟨hp, hm1⟩, ⟨hq, hm2⟩⟩ => ⟨⟨hp, hq⟩, fun y => (ih y).mpr ⟨hm1 y, hm2 y⟩⟩⟩

theorem allGameQueries_pubQIn {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n q : ℕ}
    {X : OracleComp (unifSpec + FsPubG Pt ℓ) Bool}
    (hX : (sessionClassesAbs Pt ℓ w n q).pub X) :
    AllGameQueries (PubQIn Pt ℓ w n) X := by
  rcases hX with ⟨⟨_, hNatW⟩, ⟨hFit, hNat60⟩⟩
  exact allGameQueries_and_iff.mpr ⟨hFit, allGameQueries_and_iff.mpr ⟨hNat60, hNatW⟩⟩

theorem pubQueryFit_encode_le {Pt : Type} [BitCodec Pt] {ℓ n : ℕ} {t : (FsPubG Pt ℓ).Domain}
    (h : pubQueryFit ℓ n t) :
    (BitCodec.encode t).length ≤ sessQueryMaxPub ℓ n := by
  rcases t with (((((_ | _) | _) | _) | _) | _) <;>
    { simp only [pubQueryFit, sessSendMaxPub, sessQueryMaxPub] at h ⊢; omega }

private theorem valFitsW_of_layEnc_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), tyFlat t = true →
      ∀ v : t.denote,
        Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length →
        Ty.NatLeavesFit w t v →
        ValFitsW w (aEnc ℓ Pt) t v
  | .base b, _, _, v, hfit, _ => by simpa [sLayPt, layEnc, ValFitsW] using hfit
  | .unit, _, _, _, _, _ => trivial
  | .bool, _, _, _, _, _ => trivial
  | .nat, _, _, _, _, hnat => hnat
  | .opt _, _, _, none, _, _ => trivial
  | .opt t, h, hf, some a, hfit, hnat =>
    valFitsW_of_layEnc_flat t h hf a
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .prod t u, h, hf, (a, b), hfit, hnat => by
    obtain ⟨hft, hfu⟩ := Bool.and_eq_true_iff.mp hf
    exact ⟨valFitsW_of_layEnc_flat t h.1 hft a
        (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.1,
      valFitsW_of_layEnc_flat u h.2 hfu b
        (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.2⟩
  | .sum t _, h, hf, .inl a, hfit, hnat =>
    valFitsW_of_layEnc_flat t h.1 (Bool.and_eq_true_iff.mp hf).1 a
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .sum _ u, h, hf, .inr b, hfit, hnat =>
    valFitsW_of_layEnc_flat u h.2 (Bool.and_eq_true_iff.mp hf).2 b
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .list _, _, hf, _, _, _ | .tbl _, _, hf, _, _, _ => Bool.noConfusion hf

private theorem natLeavesFit_fsRatchetQLOfQ {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : (FsPubG Pt ℓ).Domain)
    (h : natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc t) :
    Ty.NatLeavesFit w (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) := by
  rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact h

private theorem fsRatchetQL_flat {ℓ : ℕ} {Pt : Type} :
    tyFlat (fsRatchetQL ℓ Pt) = true := by
  dsimp only [fsRatchetQL, Computational.Proofs.WordRAM.Session.FsPhaseCodec.sumL6,
    ReductionDsl.fig8PubAdT, ReductionDsl.fig8HdrT, ReductionDsl.lpubT, ReductionDsl.lctT,
    ReductionDsl.wireSaltCtT, PlainT, B, BV256, U32, U64, PtT, tyFlat]
  rfl

private theorem flatDesConst_fsRatchetQL_le {ℓ : ℕ} {Pt : Type} :
    flatDesConst (fsRatchetQL ℓ Pt) ≤ 4096 := by
  dsimp only [fsRatchetQL, Computational.Proofs.WordRAM.Session.FsPhaseCodec.sumL6,
    ReductionDsl.fig8PubAdT, ReductionDsl.fig8HdrT, ReductionDsl.lpubT, ReductionDsl.lctT,
    ReductionDsl.wireSaltCtT, PlainT, B, BV256, U32, U64, PtT, flatDesConst]
  omega

/-- Tag-arm alignment between `t : (FsPubG Pt ℓ).Domain` and `r : (fsaeadRatchetCodec ℓ Pt).R.denote`
(including `.inl none`, which encodes to `[false]` and decodes to `none` on every arm). -/
@[expose] def RatchetTagMatch {ℓ : ℕ} {Pt : Type}
    (t : (FsPubG Pt ℓ).Domain) (r : (fsaeadRatchetCodec ℓ Pt).R.denote) : Prop :=
  r = .inl none ∨
  match t with
  | .inl (.inl (.inl (.inl (.inl _)))) => ∃ o, r = .inl o
  | .inl (.inl (.inl (.inl (.inr _)))) => ∃ o, r = .inl o
  | .inl (.inl (.inl (.inr _))) => ∃ o, r = .inr (.inl o)
  | .inl (.inl (.inr _)) => ∃ o, r = .inr (.inr (.inl o))
  | .inl (.inr _) => ∃ o, r = .inr (.inr (.inr o))
  | .inr _ => ∃ o, r = .inr (.inr (.inr o))

/-- Serializer time-budget guard on `r : (fsaeadRatchetCodec ℓ Pt).R.denote`:
Arm 0 (`lctT`) ciphertext `ser` has `≤ 6 * ℓ + 2 ^ 20` bytes (`n`-independent!);
Arm 2 (`fsRecvStT`) `skippedKeys` list has `≤ 25001 * qR` entries; and all `.nat` indices are
`< 2 ^ 64` (`≤ 130` unary-binary bits). -/
@[expose] def RatchetSizeOK (ℓ qR : ℕ) {Pt : Type}
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote) : Prop :=
  match r with
  | .inl (some (idx, ((ser, _), _))) => idx < 2 ^ 64 ∧ ser.length ≤ 6 * ℓ + 2 ^ 20
  | .inr (.inl (some (_, sIdx))) => sIdx < 2 ^ 64
  | .inr (.inr (.inl (some ((_, sIdx), (_, (rIdx, sk)))))) =>
      sIdx < 2 ^ 64 ∧ rIdx < 2 ^ 64 ∧ sk.length ≤ 25001 * qR ∧ ∀ p ∈ sk, p.1 < 2 ^ 64
  | .inr (.inr (.inr (some (.inr (idx, _))))) => idx < 2 ^ 64
  | _ => True

private theorem nativeWire_decodeOut_encode {α : Type} [BitCodec α] (hα : LawfulBitCodec α)
    (d : α) (x : α) :
    (MainSecurity.nativeWire d).decodeOut (BitCodec.encode x) = x := by
  have h := hα x []
  rw [List.append_nil] at h
  simp [MainSecurity.WireCodec.decodeOut, MainSecurity.nativeWire, h]

private theorem lawfulBitCodec_lct :
    LawfulBitCodec (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) :=
  lawfulBitCodec_prod lawfulBitCodec_nat
    (lawfulBitCodec_prod (lawfulBitCodec_prod lawfulBitCodec_bytes (lawfulBitCodec_bitVec 64))
      (lawfulBitCodec_vector 32 (lawfulBitCodec_bitVec 8)))

private theorem lawfulBitCodec_ratchetSenderState :
    LawfulBitCodec (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256)) := by
  unfold MainSecurity.instBitCodecRatchetSenderState
  exact lawfulBitCodec_via _ _ (fun ⟨_, _⟩ => rfl)
    (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256) lawfulBitCodec_nat)

private theorem lawfulBitCodec_ratchetReceiverState :
    LawfulBitCodec (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) := by
  unfold MainSecurity.instBitCodecRatchetReceiverState
  exact lawfulBitCodec_via _ _ (fun ⟨_, _, _⟩ => rfl)
    (lawfulBitCodec_prod (lawfulBitCodec_bitVec 256)
      (lawfulBitCodec_prod lawfulBitCodec_nat
        (lawfulBitCodec_list (lawfulBitCodec_prod lawfulBitCodec_nat (lawfulBitCodec_bitVec 256)))))

private theorem lawfulBitCodec_receiveResult_plain {ℓ : ℕ} :
    LawfulBitCodec (CryptoGames.FSAEAD.ReceiveResult (CryptoGames.CBC.Plain ℓ)) := by
  unfold MainSecurity.instBitCodecFSAEADReceiveResult
  exact lawfulBitCodec_via _ _ (fun r => by cases r <;> rfl)
    (lawfulBitCodec_option
      (lawfulBitCodec_prod lawfulBitCodec_nat
        (lawfulBitCodec_option (lawfulBitCodec_vector ℓ (lawfulBitCodec_bitVec 8)))))

theorem fsRatchetRTSer_decR_inl_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (w : ℕ) (π : List Bool) (t : (FsPubG Pt ℓ).Domain) :
    (gameOf (FsPubG Pt ℓ)).decR t ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits (.inl none)) =
      (fsaeadRatchetCodec ℓ Pt).rdec t (.inl none) := by
  rw [fsRatchetRTSer_bits_inl_none]
  have hnone : ∀ {α : Type} [BitCodec α] (hα : LawfulBitCodec α) (d : Option α),
      (MainSecurity.nativeWire d).decodeOut [false] = none :=
    fun hα d => nativeWire_decodeOut_encode (lawfulBitCodec_option hα) d none
  rcases t with (((((_ | _) | q2) | q3) | _) | _)
  · exact hnone lawfulBitCodec_lct none
  · exact hnone lawfulBitCodec_lct none
  · cases q2; exact hnone lawfulBitCodec_ratchetSenderState none
  · cases q3
    exact hnone (lawfulBitCodec_prod lawfulBitCodec_ratchetSenderState lawfulBitCodec_ratchetReceiverState) none
  · exact hnone lawfulBitCodec_receiveResult_plain none
  · exact hnone lawfulBitCodec_receiveResult_plain none

theorem fsRatchetRTSer_decR_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (w : ℕ) (π : List Bool) (t : (FsPubG Pt ℓ).Domain)
    (r : (fsaeadRatchetCodec ℓ Pt).R.denote) (hm : RatchetTagMatch t r) :
    (gameOf (FsPubG Pt ℓ)).decR t ((fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).bits r) =
      (fsaeadRatchetCodec ℓ Pt).rdec t r := by
  rcases hm with rfl | hm
  · exact fsRatchetRTSer_decR_inl_none w π t
  rcases t with (((((q0 | q1) | q2) | q3) | q4) | q5)
  · obtain ⟨o, rfl⟩ := hm
    rw [fsRatchetRTSer_bits_arm0]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_lct) _ _
  · obtain ⟨o, rfl⟩ := hm
    rw [fsRatchetRTSer_bits_arm0]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_lct) _ _
  · cases q2
    obtain ⟨o, rfl⟩ := hm
    rw [fsRatchetRTSer_bits_arm1]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_ratchetSenderState) _ _
  · cases q3
    obtain ⟨o, rfl⟩ := hm
    rw [fsRatchetRTSer_bits_arm2]
    exact nativeWire_decodeOut_encode
      (lawfulBitCodec_option
        (lawfulBitCodec_prod lawfulBitCodec_ratchetSenderState lawfulBitCodec_ratchetReceiverState)) _ _
  · obtain ⟨o, rfl⟩ := hm
    rw [fsRatchetRTSer_bits_arm3]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_receiveResult_plain) _ _
  · obtain ⟨o, rfl⟩ := hm
    rw [fsRatchetRTSer_bits_arm3]
    exact nativeWire_decodeOut_encode (lawfulBitCodec_option lawfulBitCodec_receiveResult_plain) _ _

private theorem bitvec_encode_length {k : ℕ} (v : BitVec k) :
    (BitCodec.encode v).length = k :=
  List.length_ofFn

private theorem bytes_bv8_encode_length : ∀ x : List (BitVec 8),
    (BitCodec.encode x).length = 9 * x.length + 1
  | [] => rfl
  | a :: l => by
    have ih := bytes_bv8_encode_length l
    have ha : (BitCodec.encode a).length = 8 := bitvec_encode_length a
    change (true :: (BitCodec.encode a ++ BitCodec.encode l)).length = _
    rw [List.length_cons, List.length_append, ha, ih, List.length_cons]; omega

private theorem plain_encode_length (ℓ : ℕ) (m : CryptoGames.CBC.Plain ℓ) :
    (BitCodec.encode m).length = 8 * ℓ :=
  (encode_vector_const_length 8 bitvec_encode_length ℓ m).trans (Nat.mul_comm ℓ 8)

private theorem nat_encode_length_le_130 {k : ℕ} (hk : k < 2 ^ 64) :
    (BitCodec.encode k).length ≤ 130 := by
  have h1 := encode_nat_length_le k
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · have : ReductionDsl.bits 0 = 1 := rfl; omega
  · have hlog : Nat.log 2 k < 64 := Nat.log_lt_of_lt_pow (by omega) hk
    have hb : ReductionDsl.bits k = Nat.log 2 k + 1 := rfl
    omega

private def tyFlatConstBound {S : Sig} : Ty S → ℕ → ℕ
  | .unit, _ => 0
  | .bool, k | .nat, k | .base _, k => 2 * k + 45
  | .opt t, k => 2 * k + 20 + tyFlatConstBound t (k + 1)
  | .prod t u, k => tyFlatConstBound t (k + 1) + tyFlatConstBound u (k + 1)
  | .sum t u, k => 2 * k + 20 + max (tyFlatConstBound t (k + 1)) (tyFlatConstBound u (k + 1))
  | .list _, _ | .tbl _, _ => 0

private theorem navCode_length_le (p : List Bool) : (navCode p).length ≤ 2 * p.length + 1 := by
  have := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps_length_le p
  simp only [navCode, List.length_cons]; omega

private theorem flatTimeConst_le_bound {S : Sig} :
    ∀ (t : Ty S) (π : List Bool), flatTimeConst t π ≤ tyFlatConstBound t π.length
  | .unit, _ | .list _, _ | .tbl _, _ => le_rfl
  | .bool, π | .nat, π | .base _, π => by
    have := navCode_length_le π
    simp only [flatTimeConst, tyFlatConstBound]; omega
  | .opt t, π => by
    have ih := flatTimeConst_le_bound t (π ++ [false])
    have := navCode_length_le π
    simp only [flatTimeConst, tyFlatConstBound, List.length_append,
      List.length_singleton] at ih ⊢
    omega
  | .prod t u, π => by
    have ih1 := flatTimeConst_le_bound t (π ++ [false])
    have ih2 := flatTimeConst_le_bound u (π ++ [true])
    simp only [flatTimeConst, tyFlatConstBound, List.length_append, List.length_singleton] at ih1 ih2 ⊢
    omega
  | .sum t u, π => by
    have ih1 := flatTimeConst_le_bound t (π ++ [true])
    have ih2 := flatTimeConst_le_bound u (π ++ [true])
    have := navCode_length_le π
    simp only [flatTimeConst, tyFlatConstBound, List.length_append,
      List.length_singleton] at ih1 ih2 ⊢
    have hm := max_le_max ih1 ih2
    omega

private theorem listTimeSum_pair_nat_bv256_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    ∀ sk : List (ℕ × BitVec 256), (∀ p ∈ sk, p.1 < 2 ^ 64) →
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.listTimeSum
        (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) (rfl : tyFlat _ = true) [false]).time sk ≤
        16 + 20000 * sk.length
  | [], _ => by simp [Computational.Proofs.WordRAM.Session.FsPhaseCodec.listTimeSum]
  | (idx, kv) :: sk, hsk => by
    have ih := listTimeSum_pair_nat_bv256_le ℓ Pt w sk (fun p hp => hsk p (List.mem_cons_of_mem _ hp))
    have hidx : idx < 2 ^ 64 := hsk (idx, kv) List.mem_cons_self
    have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.prod .nat BV256) (rfl : tyFlat _ = true) [false] (idx, kv)
    have hbits : ((flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) (rfl : tyFlat _ = true) [false]).bits
        (idx, kv)).length ≤ 386 := by
      have hb : (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) (rfl : tyFlat _ = true) [false]).bits
          (idx, kv) = BitCodec.encode idx ++ BitCodec.encode kv :=
        Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer_bits regQ_ge13
          (.prod .nat BV256) (rfl : tyFlat _ = true) [false] (idx, kv)
      rw [hb, List.length_append, bitvec_encode_length kv]
      have := nat_encode_length_le_130 hidx
      omega
    have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.prod .nat BV256) [false] ≤ 500 := by
      refine (flatTimeConst_le_bound _ [false]).trans ?_
      dsimp only [tyFlatConstBound, BV256, List.length_singleton]; omega
    change 16 + (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
        (w := w) regQ_ge13 (.prod .nat BV256) (rfl : tyFlat _ = true) [false]).time (idx, kv) + 3 + 2 +
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.listTimeSum
        (flatNSer (ℓ := ℓ) (Pt := Pt) w (.prod .nat BV256) (rfl : tyFlat _ = true) [false]).time sk ≤
      16 + 20000 * (sk.length + 1)
    dsimp only [flatNSer] at hbits
    omega

theorem fsRatchetRTSer_time_le {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    {π : List Bool} (hπ : π.length ≤ 1)
    {r : (fsaeadRatchetCodec ℓ Pt).R.denote} (hr : RatchetSizeOK ℓ (fsQ q) r) :
    (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w π).time r ≤ 4096 * ℓ + 2 ^ 30 * (fsQ q + 1) := by
  rcases r with o0 | o1 | o2 | o3
  · dsimp only [fsRatchetRTSer,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserUntaggedSum, ofNSerI, flatNSer]
    have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.opt ReductionDsl.lctT) (rfl : tyFlat _ = true) (π ++ [true]) o0
    have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.opt ReductionDsl.lctT) (π ++ [true]) ≤ 2000 := by
      refine (flatTimeConst_le_bound _ _).trans ?_
      simp only [List.length_append, List.length_singleton]
      dsimp only [tyFlatConstBound, ReductionDsl.lctT, ReductionDsl.wireSaltCtT, B, BV256, U64]
      omega
    have hbl : ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
        (w := w) regQ_ge13 (.opt ReductionDsl.lctT) (rfl : tyFlat _ = true) (π ++ [true])).bits o0).length ≤
        54 * ℓ + 9 * 2 ^ 20 + 500 := by
      erw [Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer_bits]
      rcases o0 with _ | ⟨idx, ⟨⟨ser, tag⟩, salt⟩⟩
      · change ([false] : List Bool).length ≤ _; simp
      · dsimp only [RatchetSizeOK] at hr
        change (true :: (BitCodec.encode idx ++
          ((BitCodec.encode ser ++ BitCodec.encode tag) ++ BitCodec.encode salt))).length ≤ _
        rw [List.length_cons, List.length_append, List.length_append, List.length_append,
          bytes_bv8_encode_length ser, bitvec_encode_length tag, bitvec_encode_length salt]
        have := nat_encode_length_le_130 hr.1
        have := hr.2
        omega
    have := navCode_length_le π; omega
  · dsimp only [fsRatchetRTSer,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserUntaggedSum, ofNSerI, flatNSer]
    have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.opt ReductionDsl.fsSendStT) (rfl : tyFlat _ = true) ((π ++ [true]) ++ [true]) o1
    have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.opt ReductionDsl.fsSendStT)
        ((π ++ [true]) ++ [true]) ≤ 2000 := by
      refine (flatTimeConst_le_bound _ _).trans ?_
      simp only [List.length_append, List.length_singleton]
      dsimp only [tyFlatConstBound, ReductionDsl.fsSendStT, BV256]
      omega
    have hbl : ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
        (w := w) regQ_ge13 (.opt ReductionDsl.fsSendStT) (rfl : tyFlat _ = true)
        ((π ++ [true]) ++ [true])).bits o1).length ≤ 400 := by
      erw [Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer_bits]
      rcases o1 with _ | ⟨ck, idx⟩
      · change ([false] : List Bool).length ≤ _; simp
      · dsimp only [RatchetSizeOK] at hr
        change (true :: (BitCodec.encode ck ++ BitCodec.encode idx)).length ≤ 400
        rw [List.length_cons, List.length_append, bitvec_encode_length ck]
        have := nat_encode_length_le_130 hr
        omega
    have := navCode_length_le π
    have := navCode_length_le (π ++ [true])
    simp only [List.length_append, List.length_singleton] at *; omega
  · dsimp only [fsRatchetRTSer,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserUntaggedSum,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.fsCrOptTSer,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserOpt,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserProd,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.fsRecvStTSer,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserList]
    rcases o2 with _ | ⟨⟨sCk, sIdx⟩, ⟨rCk, ⟨rIdx, sk⟩⟩⟩
    · have := navCode_length_le π
      have := navCode_length_le (π ++ [true])
      have := navCode_length_le ((π ++ [true]) ++ [true])
      have := navCode_length_le (((π ++ [true]) ++ [true]) ++ [true])
      simp only [List.length_append, List.length_singleton] at *; omega
    · dsimp only [RatchetSizeOK] at hr
      obtain ⟨hsIdx, hrIdx, hskL, hskP⟩ := hr
      have h1 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        ReductionDsl.fsSendStT (rfl : tyFlat _ = true)
        ((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [false]) (sCk, sIdx)
      have h2 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        BV256 (rfl : tyFlat _ = true)
        (((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [false]) rCk
      have h3 := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
        .nat (rfl : tyFlat _ = true)
        ((((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [true]) ++ [false]) rIdx
      have hsk := listTimeSum_pair_nat_bv256_le ℓ Pt w sk hskP
      have hb1 : ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
          (w := w) regQ_ge13 ReductionDsl.fsSendStT (rfl : tyFlat _ = true)
          ((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [false])).bits (sCk, sIdx)).length ≤ 386 := by
        erw [Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer_bits]
        change (BitCodec.encode sCk ++ BitCodec.encode sIdx).length ≤ 386
        rw [List.length_append, bitvec_encode_length sCk]
        have := nat_encode_length_le_130 hsIdx; omega
      have hb2 : ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
          (w := w) regQ_ge13 BV256 (rfl : tyFlat _ = true)
          (((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [false])).bits rCk).length = 256 := by
        erw [Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer_bits]
        exact bitvec_encode_length rCk
      have hb3 : ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
          (w := w) regQ_ge13 .nat (rfl : tyFlat _ = true)
          ((((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [true]) ++ [false])).bits rIdx).length ≤ 130 := by
        erw [Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer_bits]
        exact nat_encode_length_le_130 hrIdx
      have hfc1 := flatTimeConst_le_bound (S := atomicSig ℓ Pt) ReductionDsl.fsSendStT
        ((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [false])
      have hfc2 := flatTimeConst_le_bound (S := atomicSig ℓ Pt) BV256
        (((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [false])
      have hfc3 := flatTimeConst_le_bound (S := atomicSig ℓ Pt) .nat
        ((((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [true]) ++ [false])
      have hfc : flatTimeConst (S := atomicSig ℓ Pt) ReductionDsl.fsSendStT
            ((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [false]) +
          flatTimeConst (S := atomicSig ℓ Pt) BV256
            (((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [false]) +
          flatTimeConst (S := atomicSig ℓ Pt) .nat
            ((((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [true]) ++ [false]) ≤ 2000 := by
        have h1' := (hfc1.trans (by
          simp only [List.length_append, List.length_singleton]
          dsimp only [tyFlatConstBound, ReductionDsl.fsSendStT, BV256]
          omega : _ ≤ 200))
        have h2' := (hfc2.trans (by
          simp only [List.length_append, List.length_singleton]
          dsimp only [tyFlatConstBound, BV256]
          omega : _ ≤ 100))
        have h3' := (hfc3.trans (by
          simp only [List.length_append, List.length_singleton]
          dsimp only [tyFlatConstBound]
          omega : _ ≤ 100))
        omega
      dsimp only [flatNSer] at h1 h2 h3 hsk ⊢
      have := navCode_length_le π
      have := navCode_length_le (π ++ [true])
      have := navCode_length_le ((π ++ [true]) ++ [true])
      have := navCode_length_le (((π ++ [true]) ++ [true]) ++ [true])
      have := navCode_length_le (((((π ++ [true]) ++ [true]) ++ [true] ++ [false]) ++ [true]) ++ [true] ++ [true])
      simp only [List.length_append, List.length_singleton] at *
      have hmul := Nat.mul_le_mul_left 20000 hskL
      omega
  · dsimp only [fsRatchetRTSer,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserUntaggedSum, ofNSerI, flatNSer]
    have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13
      (.opt (ReductionDsl.fsRrT PlainT)) (rfl : tyFlat _ = true)
      (((π ++ [true]) ++ [true]) ++ [true]) o3
    have hfc : flatTimeConst (S := atomicSig ℓ Pt) (.opt (ReductionDsl.fsRrT PlainT))
        (((π ++ [true]) ++ [true]) ++ [true]) ≤ 2000 := by
      refine (flatTimeConst_le_bound _ _).trans ?_
      simp only [List.length_append, List.length_singleton]
      dsimp only [tyFlatConstBound, ReductionDsl.fsRrT, PlainT]
      omega
    have hbl : ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
        (w := w) regQ_ge13 (.opt (ReductionDsl.fsRrT PlainT)) (rfl : tyFlat _ = true)
        (((π ++ [true]) ++ [true]) ++ [true])).bits o3).length ≤ 8 * ℓ + 300 := by
      erw [Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer_bits]
      rcases o3 with _ | (_ | ⟨idx, om⟩)
      · change ([false] : List Bool).length ≤ _; simp
      · change ([true, false] : List Bool).length ≤ _; simp
      · dsimp only [RatchetSizeOK] at hr
        rcases om with _ | m
        · change (true :: (true :: (BitCodec.encode idx ++ [false]))).length ≤ _
          rw [List.length_cons, List.length_cons, List.length_append]
          have := nat_encode_length_le_130 hr; simp only [List.length_singleton]; omega
        · change (true :: (true :: (BitCodec.encode idx ++ (true :: BitCodec.encode m)))).length ≤ _
          rw [List.length_cons, List.length_cons, List.length_append, List.length_cons,
            plain_encode_length ℓ m]
          have := nat_encode_length_le_130 hr; omega
    have := navCode_length_le π
    have := navCode_length_le (π ++ [true])
    have := navCode_length_le ((π ++ [true]) ++ [true])
    simp only [List.length_append, List.length_singleton] at *; omega

theorem fsRatchetRTSer_tS_ok {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    {r : (fsaeadRatchetCodec ℓ Pt).R.denote} (hr : RatchetSizeOK ℓ (fsQ q) r) :
    2 * (5 + (fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []).time r + 5) ≤ fsOtherTS ℓ q := by
  have ht := fsRatchetRTSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) (q := q) (π := []) (by simp) hr
  dsimp only [fsOtherTS]; omega

theorem fsRatchetPreBitTSer_tS_ok {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    {v : (Ty.sum (fsaeadRatchetCodec ℓ Pt).R .unit).denote}
    (hv : match v with | .inl r => RatchetSizeOK ℓ (fsQ q) r | .inr () => True) :
    2 * (5 + (fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w).time v + 5) ≤ fsOtherTS ℓ q := by
  have hn0 := navCode_length_le []
  rcases v with r | u
  · have ht := fsRatchetRTSer_time_le (ℓ := ℓ) (Pt := Pt) (w := w) (q := q)
      (π := [true]) (by simp) hv
    dsimp only [fsRatchetPreBitTSer,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserUntaggedSum,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserPrefixed, fsOtherTS]
    simp only [List.length_cons, List.length_nil] at hn0 ⊢; omega
  · cases u
    have ht : (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
        (w := w) regQ_ge13 .unit (rfl : tyFlat _ = true) [true]).time () = 0 := rfl
    dsimp only [fsRatchetPreBitTSer,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserUntaggedSum,
      Computational.Proofs.WordRAM.Session.FsPhaseCodec.tserPrefixed, ofNSerI, flatNSer, fsOtherTS]
    rw [ht]; simp only [List.length_cons, List.length_nil] at hn0 ⊢; omega

/-- Helper for `InOK w (fsHB ℓ n) bs` whenever `bs.length ≤ sessQueryMaxPub ℓ n`. -/
theorem inOK_fsHB_of_le {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    {qep q : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {bs : List Bool} (hbs : bs.length ≤ sessQueryMaxPub ℓ n) :
    InOK w (fsHB ℓ n) bs := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hfit := sessQueryMaxSlot_fits_headroom hWin hℓ hW
  have hmax : sessQueryMaxPub ℓ n ≤ sessQueryMaxSlot ℓ n := by
    dsimp only [sessQueryMaxPub, sessQueryMaxSlot]; omega
  have hpk := Computational.Proofs.WordRAM.Native.Bits.packBits_length_le' hw0 bs
  refine ⟨fits_mono hfit (by have := hWin.1; nlinarith), ?_⟩
  dsimp only [fsHB, fsFB]; omega

/-- General `RedHoles2NYBT` constructor for all two-stage `fsRatchet2StageRC` reductions
(static and dynamic: `flatDesConst ≤ 2048`, `hx_len ≤ 1024`, `+64` req slack, `+100` cost slack,
and direct `CompXBSum` bounds on all 6 phases). -/
theorem redHoles2NYBT_fsRatchet_dyn {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ qy : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range qy)]
    {A : AnsPred J}
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (haIn : adm ℓ Pt rIn = true) (hfIn : tyFlat rIn = true) (hDesIn : flatDesConst rIn ≤ 2048)
    (w : ℕ) (hWin : RAMWordWindow w) (n qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) J (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ws : MainSecurity.TwoStageWireSpec (FsPubG Pt ℓ) (wireSpec J) (wireSpec J) T
      rIn.denote Unit Unit Unit Bool Bool)
    (x : rIn.denote) [BitCodec rIn.denote]
    (hws_cIn1 : ws.cIn₁.encode x = BitCodec.encode x)
    (hws_cAIn : ∀ bs, bs = [] → ws.cAIn.decodeOut bs = ())
    (hws_cAOut : ∀ b, ws.cAOut.encode b = [b])
    (hws_cCh : ∀ bs, bs = [] → ws.cCh.decodeOut bs = ())
    (hws_cIn2 : ∀ y : Unit, ws.cIn₂.encode y = [])
    (hws_cOut : ∀ b, ws.cOut.decodeOut [b] = b)
    (hws_encQ : ∀ t, ws.game.encQ t = BitCodec.encode t)
    (hws_decR : ∀ t bs, ws.game.decR t bs = (gameOf (FsPubG Pt ℓ)).decR t bs)
    (hx_fit : ValFitsW w (aEnc ℓ Pt) rIn x)
    (hx_len : (BitCodec.encode x).length ≤ 1024)
    (hx_enc : BitCodec.encode x = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn haIn)) x)
    (Reach1 Reach2 : ℕ → R.σ.denote → Prop)
    (ReachP : (FsPubG Pt ℓ).Domain → R.π.denote → R.σ.denote → Prop)
    (hgen : RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) A
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R)
    (hReq :
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.init ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePre ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.chDone ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.resume ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePost ≤ 2 ^ 14 + 64 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.finish ≤ 2 ^ 14 + 64)
    (hCost :
      R.init.cost ≤ 5 * (500 + fsQ q) + 100 ∧
      R.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) + 100 ∧
      R.chDone.cost ≤ 150 ∧
      R.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) + 100 ∧
      R.handlePost.cost ≤ 200 ∧
      R.finish.cost ≤ 600)
    (hxInit : ∃ XI, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.init XI ∧
      XI (.cons x .nil) ≤ fsOtherXMax ℓ n q)
    (hxPre : ∃ XP, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePre XP ∧
      ∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach1 (m + 1) s →
        XP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q)
    (hxCD : ∃ XC, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.chDone XC ∧
      ∀ m s b, m ≤ fsQ q → Reach1 m s → XC (.cons s (.cons b .nil)) ≤ fsOtherXMax ℓ n q)
    (hxRes : ∃ XR, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.resume XR ∧
      ∀ t pv s y, PubQIn Pt ℓ w n t → ReachP t pv s →
        XR (.cons s (.cons pv (.cons y .nil))) ≤ fsOtherXMax ℓ n q)
    (hxPost : ∃ XO, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePost XO ∧
      ∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach2 (m + 1) s →
        XO (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q)
    (hxFin : ∃ XF, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.finish XF ∧
      ∀ m s b y, m ≤ fsQ q → Reach2 m s →
        XF (.cons s (.cons b (.cons y .nil))) ≤ fsOtherXMax ℓ n q)
    (hFits :
      compFitsW w (aEnc ℓ Pt) A R.init (.cons x .nil) ∧
      (∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach1 (m + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handlePre
          (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ m s b, m ≤ fsQ q → Reach1 m s →
        compFitsW w (aEnc ℓ Pt) A R.chDone (.cons s (.cons b .nil))) ∧
      (∀ t pv s y, PubQIn Pt ℓ w n t → ReachP t pv s →
        compFitsW w (aEnc ℓ Pt) A R.resume (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach2 (m + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handlePost
          (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ m s b y, m ≤ fsQ q → Reach2 m s →
        compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b (.cons y .nil)))))
    (hPreOut : ∀ m t s r s', PubQIn Pt ℓ w n t → m < fsQ q → Reach1 (m + 1) s →
      .inl (r, s') ∈ gsupp J A
        (wireEval R.handlePre (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) →
      RatchetTagMatch t r ∧ RatchetSizeOK ℓ (fsQ q) r)
    (hResOut : ∀ t pv s y v, PubQIn Pt ℓ w n t → ReachP t pv s →
      v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))) →
      RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1)
    (hPostOut : ∀ m t s v, PubQIn Pt ℓ w n t → m < fsQ q → Reach2 (m + 1) s →
      v ∈ gsupp J A
        (wireEval R.handlePost (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) →
      v.1 = .inl none)
    (hReach : ReachOK2QYT R A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
      Reach1 Reach2 ReachP (fsQ q) (fsQ q) x) :
    ∃ Inv1 Inv2 InvP,
      RedHoles2NYBT 35 w RAMMacros.none (aEnc ℓ Pt) A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
        (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R
        (fsRatchet2StageRC rIn hrIn w (pos_of_ramWordWindow hWin) n q
          (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R)
        ws Inv1 Inv2 InvP Reach1 Reach2 ReachP (fsQ q) (fsQ q) x := by
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw192 : w ≤ 192 := hWin.2
  have hPt := (ptBitsOf_spec hPtF).2
  have hhrIn : hrIn = adm_noTbl rIn haIn := Subsingleton.elim _ _
  subst hhrIn
  set E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
  obtain ⟨XI, hXI, hXI_le⟩ := hxInit; obtain ⟨XP, hXP, hXP_le⟩ := hxPre
  obtain ⟨XC, hXC, hXC_le⟩ := hxCD; obtain ⟨XR, hXR, hXR_le⟩ := hxRes
  obtain ⟨XO, hXO, hXO_le⟩ := hxPost; obtain ⟨XF, hXF, hXF_le⟩ := hxFin
  have hlI := (hgen.init hXI).1; have hlP := (hgen.handlePre hXP).1
  have hlC := (hgen.chDone hXC).1; have hlR := (hgen.resume hXR).1
  have hlO := (hgen.handlePost hXO).1; have hlF := (hgen.finish hXF).1
  have hlay : ∀ {rm : ℕ}, rm ≤ 2 ^ 14 + 64 → LayoutOK (fsFB ℓ n) (fsHB ℓ n) fsDst rm :=
    fun hrm => by dsimp only [LayoutOK, fsHB, fsFB, fsDst]; omega
  have hts0 : 2 ^ 16 ≤ fsOtherTS ℓ q := by dsimp only [fsOtherTS]; omega
  have hUnitTime : ∀ v : Unit, 2 * (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])).time v + 5) ≤ 2 ^ 16 := by
    intro ⟨⟩
    have ht : (Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
        (w := w) regQ_ge13 .unit (rfl : tyFlat _ = true) []).time () = 0 := rfl
    dsimp only [ofNSerI, flatNSer]; rw [ht]; omega
  have hBoolTime : ∀ b : Bool, 2 * (5 + (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])).time b + 5) ≤ 2 ^ 16 := by
    intro b
    have ht := flatSer_time_le (S := atomicSig ℓ Pt) (w := w) regQ_ge13 .bool (rfl : tyFlat _ = true) [] b
    have hfc : flatTimeConst (S := atomicSig ℓ Pt) .bool [] ≤ 30 := by
      have := Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navSteps_length_le ([] : List Bool)
      simp only [flatTimeConst, Computational.Proofs.WordRAM.Compile.MacroWord.Nav.navCode,
        List.length_cons, List.length_nil] at this ⊢; omega
    have hbl : ((Computational.Proofs.WordRAM.Native.SessQuerySer.flatSer (S := atomicSig ℓ Pt)
        (w := w) regQ_ge13 .bool (rfl : tyFlat _ = true) []).bits b).length = 1 := by cases b <;> rfl
    dsimp only [ofNSerI, flatNSer]; omega
  let hntQ := adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt))
  let sUnit := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .unit (rfl : tyFlat _ = true) [])
  let sBool := ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])
  let sPre := fsRatchetPreBitTSer (ℓ := ℓ) (Pt := Pt) w
  let sR := fsRatchetRTSer (ℓ := ℓ) (Pt := Pt) w []
  let ccI := singlePhaseCodecCode (S := atomicSig ℓ Pt)
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 rIn (adm_noTbl rIn haIn))
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 rIn (adm_noTbl rIn haIn))
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 rIn (adm_noTbl rIn haIn))
    (nwTSerCode sUnit regX) (5 + sUnit.len + 5) (nwTSerCode_length sUnit regX) (2 ^ 20) (2 ^ 16)
  let ccP := singlePhaseCodecCode (S := atomicSig ℓ Pt)
    (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ)
    (nwTSerCode sPre regX) (5 + sPre.len + 5) (nwTSerCode_length sPre regX)
    (fsOtherTD ℓ n) (fsOtherTS ℓ q)
  let ccC := singlePhaseCodecCode (S := atomicSig ℓ Pt)
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 .bool trivial)
    (nwTSerCode sUnit regX) (5 + sUnit.len + 5) (nwTSerCode_length sUnit regX) (2 ^ 20) (2 ^ 16)
  let ccR := singlePhaseCodecCode (S := atomicSig ℓ Pt)
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 .unit trivial)
    (nwTSerCode sR regX) (5 + sR.len + 5) (nwTSerCode_length sR regX) (2 ^ 20) (fsOtherTS ℓ q)
  let ccO := singlePhaseCodecCode (S := atomicSig ℓ Pt)
    (phaseDesAssoc6Code (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Len (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ)
    (phaseDesAssoc6Code_length (ℓ := ℓ) (Pt := Pt) w hw0 _ _ _ _ _ _ hntQ)
    (nwTSerCode sR regX) (5 + sR.len + 5) (nwTSerCode_length sR regX)
    (fsOtherTD ℓ n) (fsOtherTS ℓ q)
  let ccF := singlePhaseCodecCode (S := atomicSig ℓ Pt)
    (phaseDesCode (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩)
    (phaseDesLen (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩)
    (phaseDesCode_length (ℓ := ℓ) (Pt := Pt) w hw0 (.prod .bool .unit) ⟨trivial, trivial⟩)
    (nwTSerCode sBool regX) (5 + sBool.len + 5) (nwTSerCode_length sBool regX) (2 ^ 20) (2 ^ 16)
  have hDesQIn : ∀ (bs : List Bool) (qv : (fsaeadRatchetCodec ℓ Pt).Q.denote),
      (∃ t, PubQIn Pt ℓ w n t ∧ bs = BitCodec.encode t ∧ qv = (fsaeadRatchetCodec ℓ Pt).qenc t) →
      ∃ vL : (fsRatchetQL ℓ Pt).denote, assoc6Val vL = qv ∧
        bs = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt (fsRatchetQL ℓ Pt) (adm_noTbl _ fsRatchetQL_adm)) vL ∧
        ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) vL ∧
        1 + (66 * bs.length + flatDesConst (fsRatchetQL ℓ Pt) + w + 16) + 104 ≤ fsOtherTD ℓ n - 3 := by
    rintro bs qv ⟨t, ht, rfl, rfl⟩
    have hbs := pubQueryFit_encode_le ht.1
    have hin := inOK_fsHB_of_le hWin hℓ hW hbs
    have hlay_eq := fsRatchetQL_layEnc t
    have hvf := valFitsW_of_layEnc_flat (fsRatchetQL ℓ Pt) _ (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt))
      (fsRatchetQLOfQ t) (by rw [hlay_eq]; exact hin.1) (natLeavesFit_fsRatchetQLOfQ t ht.2.2)
    have hdc := flatDesConst_fsRatchetQL_le (ℓ := ℓ) (Pt := Pt)
    refine ⟨fsRatchetQLOfQ t, assoc6Val_fsRatchetQLOfQ t, hlay_eq.symm, hvf, ?_⟩
    dsimp only [sessQueryMaxPub, fsOtherTD] at hbs ⊢; omega
  have hT20 : 3 + (2 ^ 20 - 3) = 2 ^ 20 := by omega
  have hTtd : 3 + (fsOtherTD ℓ n - 3) = fsOtherTD ℓ n := by unfold fsOtherTD; omega
  let xm := fsOtherXMax ℓ n q
  have hH : NatCodecHoles2RBTSum 35 w RAMMacros.none (aEnc ℓ Pt) A (PubQIn Pt ℓ w n)
      (fun _ : Unit => True) E EC R ccI ccP ccC ccR ccO ccF
      (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
      (fsRatchetDelta ℓ n q) ws Reach1 Reach2 ReachP (fsQ q) (fsQ q) x :=
    { hw0 := hw0
      hdst2 := by decide
      extOK := fsEMF_extOKOn_false ℓ Pt C encT (atomicSignalMsgParseTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hgen
      xInit := ⟨XI, hXI, hXI_le⟩
      xPre := ⟨XP, hXP, fun m t _ s ht hm _ hr => hXP_le m t s ht hm hr⟩
      xCD := ⟨XC, hXC, fun m _ s b hm _ hr => hXC_le m s b hm hr⟩
      xRes := ⟨XR, hXR, fun t _ pv s y ht _ _ hr => hXR_le t pv s y ht hr⟩
      xPost := ⟨XO, hXO, fun m t _ s ht hm _ hr => hXO_le m t s ht hm hr⟩
      xFin := ⟨XF, hXF, fun m _ s b y _ hm _ hr => hXF_le m s b y hm hr⟩
      layInit := hlay hReq.1, layPre := hlay hReq.2.1, layCD := hlay hReq.2.2.1
      layRes := hlay hReq.2.2.2.1, layPost := hlay hReq.2.2.2.2.1, layFin := hlay hReq.2.2.2.2.2
      widthI := fits_hmax_fsRatchetDelta hWin hℓ hW hts0
      widthP := fits_hmax_fsRatchetDelta hWin hℓ hW le_rfl
      widthC := fits_hmax_fsRatchetDelta hWin hℓ hW hts0
      widthR := fits_hmax_fsRatchetDelta hWin hℓ hW le_rfl
      widthO := fits_hmax_fsRatchetDelta hWin hℓ hW le_rfl
      widthF := fits_hmax_fsRatchetDelta hWin hℓ hW hts0
      ΔInit := by have := hCost.1; change 2 ^ 20 + (35 * R.init.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔPre := by have := hCost.2.1; change fsOtherTD ℓ n + (35 * R.handlePre.cost + xm) + 2 ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔCD := by have := hCost.2.2.1; change 2 ^ 20 + (35 * R.chDone.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔRes := by have := hCost.2.2.2.1; change 2 ^ 20 + (35 * R.resume.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔPost := by have := hCost.2.2.2.2.1; change fsOtherTD ℓ n + (35 * R.handlePost.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      ΔFin := by have := hCost.2.2.2.2.2; change 2 ^ 20 + (35 * R.finish.cost + xm) ≤ _; dsimp only [xm, fsRatchetDelta, fsOtherTD]; omega
      desInit := by
        refine ⟨fun bs v => bs = BitCodec.encode x ∧ v = x, ?_, ⟨hws_cIn1, rfl⟩, ?_⟩
        · have hb := blockAt_rc2_init_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccI, singlePhaseCodecCode] at hb ⊢; rw [← hT20]
          exact phaseDesCode_desOK_flat hw0 hPt rIn haIn hfIn RAMMacros.none _ 1 (fsHB ℓ n) (2 ^ 20 - 3) _
            (fun bs v ⟨hbs, hv⟩ => by subst hbs; subst hv; exact ⟨hx_enc, hx_fit, by omega⟩) hb
        · rw [hws_cIn1]; exact inOK_fsHB_of_le hWin hℓ hW (hx_len.trans (by dsimp [sessQueryMaxPub]; omega))
      desPre := by
        refine ⟨fun bs qv => ∃ t, PubQIn Pt ℓ w n t ∧ bs = BitCodec.encode t ∧ qv = (fsaeadRatchetCodec ℓ Pt).qenc t, ?_, fun t ht => ?_⟩
        · have hb := blockAt_rc2_pre_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccP, singlePhaseCodecCode] at hb ⊢
          have key := phaseDesAssoc6Code_desOK_flat (spec := wireSpec J) hw0 hPt _ _ _ _ _ _ fsRatchetQL_adm
            (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt)) RAMMacros.none _ 0 (fsHB ℓ n) (fsOtherTD ℓ n - 3) _ hDesQIn hb
          rwa [hTtd] at key
        · rw [hws_encQ t]; exact ⟨⟨t, ht, rfl, rfl⟩, inOK_fsHB_of_le hWin hℓ hW (pubQueryFit_encode_le ht.1)⟩
      desCD := by
        refine ⟨fun bs b => bs = [b], ?_, fun b => ?_⟩
        · have hb := blockAt_rc2_cd_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccC, singlePhaseCodecCode] at hb ⊢; rw [← hT20]
          exact phaseDesCode_desOK_flat hw0 hPt .bool rfl rfl RAMMacros.none _ 0 (fsHB ℓ n) (2 ^ 20 - 3) _
            (fun bs b hbs => by subst hbs; exact ⟨by simp [sLayPt, layEnc], trivial, by dsimp [flatDesConst]; omega⟩) hb
        · rw [hws_cAOut b]; exact ⟨rfl, inOK_fsHB_of_le hWin hℓ hW (by dsimp [sessQueryMaxPub]; simp)⟩
      desRes := by
        refine ⟨fun bs _ => bs = [], ?_, fun y _ => ?_⟩
        · have hb := blockAt_rc2_res_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccR, singlePhaseCodecCode] at hb ⊢; rw [← hT20]
          exact phaseDesCode_desOK_flat hw0 hPt .unit rfl rfl RAMMacros.none _ 0 (fsHB ℓ n) (2 ^ 20 - 3) _
            (fun bs ⟨⟩ hbs => by subst hbs; exact ⟨by simp [sLayPt, layEnc], trivial, by dsimp [flatDesConst]; omega⟩) hb
        · rw [hws_cIn2 y]; exact ⟨rfl, inOK_fsHB_of_le hWin hℓ hW (by simp)⟩
      desPost := by
        refine ⟨fun bs qv => ∃ t, PubQIn Pt ℓ w n t ∧ bs = BitCodec.encode t ∧ qv = (fsaeadRatchetCodec ℓ Pt).qenc t, ?_, fun t ht => ?_⟩
        · have hb := blockAt_rc2_post_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccO, singlePhaseCodecCode] at hb ⊢
          have key := phaseDesAssoc6Code_desOK_flat (spec := wireSpec J) hw0 hPt _ _ _ _ _ _ fsRatchetQL_adm
            (fsRatchetQL_flat (ℓ := ℓ) (Pt := Pt)) RAMMacros.none _ 0 (fsHB ℓ n) (fsOtherTD ℓ n - 3) _ hDesQIn hb
          rwa [hTtd] at key
        · rw [hws_encQ t]; exact ⟨⟨t, ht, rfl, rfl⟩, inOK_fsHB_of_le hWin hℓ hW (pubQueryFit_encode_le ht.1)⟩
      desFin := by
        refine ⟨fun bs byv => bs = [byv.1], ?_, fun b y _ => ?_⟩
        · have hb := blockAt_rc2_fin_des w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm
          dsimp only [ccF, singlePhaseCodecCode] at hb ⊢; rw [← hT20]
          exact phaseDesCode_desOK_flat hw0 hPt (.prod .bool .unit) rfl rfl RAMMacros.none _ 0 (fsHB ℓ n) (2 ^ 20 - 3) _
            (fun bs ⟨b, ⟨⟩⟩ hbs => by subst hbs; exact ⟨by simp [sLayPt, layEnc], ⟨trivial, trivial⟩, by dsimp [flatDesConst]; omega⟩) hb
        · rw [hws_cAOut b, hws_cIn2 y, List.append_nil]
          exact ⟨rfl, inOK_fsHB_of_le hWin hℓ hW (by dsimp [sessQueryMaxPub]; simp)⟩
      serInit := by
        have hb := blockAt_rc2_init_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlI [1] fsDst _)
        dsimp only [ccI, singlePhaseCodecCode] at hb ⊢
        exact ⟨_, serNatOKP_of_nwTSerCode hw0 sUnit (fun v _ => hUnitTime v) hb, fun bs ⟨⟩ hbs => hws_cAIn bs hbs⟩
      serPre := fun m t s ht hm hr => by
        have hb := blockAt_rc2_pre_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlP [0, 1] fsDst _)
        dsimp only [ccP, singlePhaseCodecCode] at hb ⊢
        refine ⟨fun v => match v with | .inl r => RatchetSizeOK ℓ (fsQ q) r | .inr () => True,
          _, fun r s' hg => (hPreOut m t s r s' ht hm hr hg).2, fun _ _ _ _ => trivial,
          serNatOKP_of_nwTSerCode hw0 sPre (fun _ hv => fsRatchetPreBitTSer_tS_ok hv) hb,
          fun bs r s' hg hbs => by
            rw [hbs, fsRatchetPreBitTSer_bits_inl]
            exact ⟨_, rfl, (hws_decR t _).trans (fsRatchetRTSer_decR_eq w [true] t r (hPreOut m t s r s' ht hm hr hg).1)⟩,
          fun bs ⟨⟩ _ _ _ hbs => by rw [hbs, fsRatchetPreBitTSer_bits_inr]; exact ⟨[], rfl, hws_cCh [] rfl⟩⟩
      serCD := fun _ _ _ _ _ => by
        have hb := blockAt_rc2_cd_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlC [0, 1] fsDst _)
        dsimp only [ccC, singlePhaseCodecCode] at hb ⊢
        exact ⟨fun _ => True, _, fun _ _ => trivial, serNatOKP_of_nwTSerCode hw0 sUnit (fun v _ => hUnitTime v) hb,
          fun bs ⟨⟩ _ hbs => hws_cCh bs hbs⟩
      serRes := fun t pv s y ht _ hr => by
        have hb := blockAt_rc2_res_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlR [0, 1, 2] fsDst _)
        dsimp only [ccR, singlePhaseCodecCode] at hb ⊢
        exact ⟨RatchetSizeOK ℓ (fsQ q), _, fun v hv => (hResOut t pv s y v ht hr hv).2,
          serNatOKP_of_nwTSerCode hw0 sR (fun _ hv => fsRatchetRTSer_tS_ok hv) hb,
          fun bs v hv hbs => by rw [hbs, hws_decR t]; exact fsRatchetRTSer_decR_eq w [] t v.1 (hResOut t pv s y v ht hr hv).1⟩
      serPost := fun m t s ht hm hr => by
        have hb := blockAt_rc2_post_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlO [0, 1] fsDst _)
        dsimp only [ccO, singlePhaseCodecCode] at hb ⊢
        exact ⟨fun r => r = .inl none, _, fun v hv => hPostOut m t s v ht hm hr hv,
          serNatOKP_of_nwTSerCode hw0 sR (fun r hv => by subst hv; exact fsRatchetRTSer_tS_ok trivial) hb,
          fun bs v hv hbs => by rw [hbs, hPostOut m t s v ht hm hr hv, hws_decR t]; exact fsRatchetRTSer_decR_inl_none w [] t⟩
      serFin := fun _ _ _ _ _ _ _ => by
        have hb := blockAt_rc2_fin_ser w E EC R ccI ccP ccC ccR ccO ccF (fsFB ℓ n) (fsHB ℓ n) fsDst xm xm xm xm xm xm (hlF [0, 1, 2] fsDst _)
        dsimp only [ccF, singlePhaseCodecCode] at hb ⊢
        exact ⟨fun _ => True, _, fun _ _ => trivial, serNatOKP_of_nwTSerCode hw0 sBool (fun v _ => hBoolTime v) hb,
          fun bs v _ hbs => by
            have hbits : (ofNSerI (flatNSer (ℓ := ℓ) (Pt := Pt) w .bool (rfl : tyFlat _ = true) [])).bits v = [v] := by cases v <;> rfl
            rw [hbs, hbits]; exact hws_cOut v⟩
      fitsInit := hFits.1
      fitsPre := fun m t _ s ht hm _ hr => hFits.2.1 m t s ht hm hr
      fitsCD := fun m _ s b hm _ hr => hFits.2.2.1 m s b hm hr
      fitsRes := fun t _ pv s y ht _ _ hr => hFits.2.2.2.1 t pv s y ht hr
      fitsPost := fun m t _ s ht hm _ hr => hFits.2.2.2.2.1 m t s ht hm hr
      fitsFin := fun m _ s b y _ hm _ hr => hFits.2.2.2.2.2 m s b y hm hr
      reach := hReach }
  dsimp only [fsRatchet2StageRC]
  exact ⟨_, _, _, hH.toRYBT (by decide) (by omega)⟩

/-- Unified `RedHoles2NYBT` constructor for all 4 two-stage `fsRatchet2StageRC` reductions
(`prgRedZero`, `prgRedAuth`, `multiRed`, `multiRedAuth`). -/
theorem redHoles2NYBT_fsRatchet {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
    [BitCodec (Σ qy : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range qy)]
    {A : AnsPred J} (hfin : GsuppFiniteAll J A)
    (rIn : Ty (atomicSig ℓ Pt)) (hrIn : rIn.NoTbl)
    (haIn : adm ℓ Pt rIn = true) (hfIn : tyFlat rIn = true) (hDesIn : flatDesConst rIn ≤ 1024)
    (w : ℕ) (hWin : RAMWordWindow w) (n qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) J (FsPubG Pt ℓ)
      (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
    (ws : MainSecurity.TwoStageWireSpec (FsPubG Pt ℓ) (wireSpec J) (wireSpec J) T
      rIn.denote Unit Unit Unit Bool Bool)
    (x : rIn.denote) [BitCodec rIn.denote]
    (hws_cIn1 : ws.cIn₁.encode x = BitCodec.encode x)
    (hws_cAIn : ∀ bs, bs = [] → ws.cAIn.decodeOut bs = ())
    (hws_cAOut : ∀ b, ws.cAOut.encode b = [b])
    (hws_cCh : ∀ bs, bs = [] → ws.cCh.decodeOut bs = ())
    (hws_cIn2 : ∀ y : Unit, ws.cIn₂.encode y = [])
    (hws_cOut : ∀ b, ws.cOut.decodeOut [b] = b)
    (hws_encQ : ∀ t, ws.game.encQ t = BitCodec.encode t)
    (hws_decR : ∀ t bs, ws.game.decR t bs = (gameOf (FsPubG Pt ℓ)).decR t bs)
    (hx_fit : ValFitsW w (aEnc ℓ Pt) rIn x)
    (hx_len : (BitCodec.encode x).length ≤ 512)
    (hx_enc : BitCodec.encode x = layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt rIn (adm_noTbl rIn haIn)) x)
    (Reach1 Reach2 : ℕ → R.σ.denote → Prop)
    (ReachP : (FsPubG Pt ℓ).Domain → R.π.denote → R.σ.denote → Prop)
    (hgen : RedGenOKSum 35 w RAMMacros.none (aEnc ℓ Pt) A
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R)
    (hOps : Red2Ops (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) R)
    (hReq :
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.init ≤ 2 ^ 14 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePre ≤ 2 ^ 14 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.chDone ≤ 2 ^ 14 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.resume ≤ 2 ^ 14 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePost ≤ 2 ^ 14 ∧
      compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.finish ≤ 2 ^ 14)
    (hCost :
      R.init.cost ≤ 5 * (500 + fsQ q) ∧
      R.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
      R.chDone.cost ≤ 50 ∧
      R.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
      R.handlePost.cost ≤ 100 ∧
      R.finish.cost ≤ 500)
    (hX :
      dynX A (fsSiteD (w := w) EC) R.init (.cons x .nil) ≤ fsOtherXMax ℓ n q ∧
      (∀ m s b, m ≤ fsQ q → Reach1 m s →
        dynX A (fsSiteD (w := w) EC) R.chDone (.cons s (.cons b .nil)) ≤ fsOtherXMax ℓ n q) ∧
      (∀ t pv s y, PubQIn Pt ℓ w n t → ReachP t pv s →
        dynX A (fsSiteD (w := w) EC) R.resume (.cons s (.cons pv (.cons y .nil))) ≤
          fsOtherXMax ℓ n q) ∧
      (∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach2 (m + 1) s →
        dynX A (fsSiteD (w := w) EC) R.handlePost
          (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
      (∀ m s b y, m ≤ fsQ q → Reach2 m s →
        dynX A (fsSiteD (w := w) EC) R.finish (.cons s (.cons b (.cons y .nil))) ≤
          fsOtherXMax ℓ n q))
    (hxPre :
      ∃ XP, CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R.handlePre XP ∧
        ∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach1 (m + 1) s →
          XP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q)
    (hFits :
      compFitsW w (aEnc ℓ Pt) A R.init (.cons x .nil) ∧
      (∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach1 (m + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handlePre
          (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ m s b, m ≤ fsQ q → Reach1 m s →
        compFitsW w (aEnc ℓ Pt) A R.chDone (.cons s (.cons b .nil))) ∧
      (∀ t pv s y, PubQIn Pt ℓ w n t → ReachP t pv s →
        compFitsW w (aEnc ℓ Pt) A R.resume (.cons s (.cons pv (.cons y .nil)))) ∧
      (∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → Reach2 (m + 1) s →
        compFitsW w (aEnc ℓ Pt) A R.handlePost
          (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ m s b y, m ≤ fsQ q → Reach2 m s →
        compFitsW w (aEnc ℓ Pt) A R.finish (.cons s (.cons b (.cons y .nil)))))
    (hPreOut : ∀ m t s r s', PubQIn Pt ℓ w n t → m < fsQ q → Reach1 (m + 1) s →
      .inl (r, s') ∈ gsupp J A
        (wireEval R.handlePre (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) →
      RatchetTagMatch t r ∧ RatchetSizeOK ℓ (fsQ q) r)
    (hResOut : ∀ t pv s y v, PubQIn Pt ℓ w n t → ReachP t pv s →
      v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))) →
      RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1)
    (hPostOut : ∀ m t s v, PubQIn Pt ℓ w n t → m < fsQ q → Reach2 (m + 1) s →
      v ∈ gsupp J A
        (wireEval R.handlePost (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) →
      v.1 = .inl none)
    (hReach : ReachOK2QYT R A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
      Reach1 Reach2 ReachP (fsQ q) (fsQ q) x) :
    ∃ Inv1 Inv2 InvP,
      RedHoles2NYBT 35 w RAMMacros.none (aEnc ℓ Pt) A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
        (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R
        (fsRatchet2StageRC rIn hrIn w (pos_of_ramWordWindow hWin) n q
          (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC R)
        ws Inv1 Inv2 InvP Reach1 Reach2 ReachP (fsQ q) (fsQ q) x := by
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨XI, hXI, hXI_le⟩ := compXB_le_dynX_of_fsOpB hw64 A hfin EC R.init hOps.1
  obtain ⟨XC, hXC, hXC_le⟩ := compXB_le_dynX_of_fsOpB hw64 A hfin EC R.chDone hOps.2.2.1
  obtain ⟨XR, hXR, hXR_le⟩ := compXB_le_dynX_of_fsOpB hw64 A hfin EC R.resume hOps.2.2.2.1
  obtain ⟨XO, hXO, hXO_le⟩ := compXB_le_dynX_of_fsOpB hw64 A hfin EC R.handlePost hOps.2.2.2.2.1
  obtain ⟨XF, hXF, hXF_le⟩ := compXB_le_dynX_of_fsOpB hw64 A hfin EC R.finish hOps.2.2.2.2.2
  exact redHoles2NYBT_fsRatchet_dyn hPtF rIn hrIn haIn hfIn (by omega) w hWin n qep q hℓ hW EC R ws x
    hws_cIn1 hws_cAIn hws_cAOut hws_cCh hws_cIn2 hws_cOut hws_encQ hws_decR hx_fit (by omega) hx_enc
    Reach1 Reach2 ReachP hgen
    ⟨by have := hReq.1; omega, by have := hReq.2.1; omega, by have := hReq.2.2.1; omega,
     by have := hReq.2.2.2.1; omega, by have := hReq.2.2.2.2.1; omega, by have := hReq.2.2.2.2.2; omega⟩
    ⟨by have := hCost.1; omega, by have := hCost.2.1; omega, by have := hCost.2.2.1; omega,
     by have := hCost.2.2.2.1; omega, by have := hCost.2.2.2.2.1; omega, by have := hCost.2.2.2.2.2; omega⟩
    ⟨XI, .of_compXB hXI, (hXI_le _).trans hX.1⟩
    hxPre
    ⟨XC, .of_compXB hXC, fun m s b hm hr => (hXC_le _).trans (hX.2.1 m s b hm hr)⟩
    ⟨XR, .of_compXB hXR, fun t pv s y ht hr => (hXR_le _).trans (hX.2.2.1 t pv s y ht hr)⟩
    ⟨XO, .of_compXB hXO, fun m t s ht hm hr => (hXO_le _).trans (hX.2.2.2.1 m t s ht hm hr)⟩
    ⟨XF, .of_compXB hXF, fun m s b y hm hr => (hXF_le _).trans (hX.2.2.2.2 m s b y hm hr)⟩
    hFits hPreOut hResOut hPostOut hReach

end Ratchet2StageCodecs

/-! ## 3. Shared parametric `HybridCosted` verification (`hReq`, `hCost`, `hX`, `hFits`, `hReach`) -/

section HybridCostedShared

/-! ### 3.1 `reSampC` / `liftC` commutation, `renameM` transfers, `cMaxE` (`hReq`), and `hCost` -/


theorem cDepth_liftE_reSampI {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      cDepth (liftE (reSampI I f) E tbl (noStbl (reSampI I f)) e) =
        cDepth (liftE I E tbl (noStbl I) e) := by
  intro Γ t e
  induction e with
  | op o a iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · simp only [h, ↓reduceDIte, cDepth, iha]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceDIte, guardQ]
      split_ifs <;> simp only [cDepth, iha]
  | _ =>
    simp only [liftE, guardQ]
    try split_ifs
    all_goals
      simp only [cDepth, Comp.wk1, Comp.wk2, cDepth_renameM, *]

private theorem cDepth_liftC_noStbl_sample {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I' : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} (s : I'.smp.Samp) (e : Expr O Γ (I'.smp.sDom s)) :
    cDepth (liftC I' E tbl (noStbl I') (.sample s e)) =
      if qFree tbl e = true then eDepth e + 1 else
        max (cDepth (liftE I' E tbl (noStbl I') e)) 2 + 1 := by
  dsimp only [liftC, noStbl]
  cases hq : qFree tbl e <;> rfl

private theorem cDepth_liftC_noStbl_query {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I' : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} (g : I'.Tag) (e : Expr O Γ (I'.dom g)) :
    cDepth (liftC I' E tbl (noStbl I') (.query g e)) =
      if qFree tbl e = true then eDepth e + 1 else
        max (cDepth (liftE I' E tbl (noStbl I') e)) 2 + 1 := by
  dsimp only [liftC]
  cases hq : qFree tbl e <;> rfl

theorem cDepth_liftC_reSampC {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      cDepth (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f c)) =
        cDepth (liftC I E tbl (noStbl I) c) := by
  intro Γ t c
  induction c with
  | ret e => exact cDepth_liftE_reSampI I f E tbl e
  | sample s e =>
    exact (cDepth_liftC_noStbl_sample (reSampI I f) E tbl s e).trans
      ((congrArg (fun x => if qFree tbl e = true then eDepth e + 1 else max x 2 + 1)
        (cDepth_liftE_reSampI I f E tbl e)).trans
        (cDepth_liftC_noStbl_sample I E tbl s e).symm)
  | query g e =>
    exact (cDepth_liftC_noStbl_query (reSampI I f) E tbl g e).trans
      ((congrArg (fun x => if qFree tbl e = true then eDepth e + 1 else max x 2 + 1)
        (cDepth_liftE_reSampI I f E tbl e)).trans
        (cDepth_liftC_noStbl_query I E tbl g e).symm)
  | _ =>
    simp only [reSampC, liftC]
    try split_ifs
    all_goals
      simp only [cDepth, Comp.wk1, cDepth_renameM, cDepth_liftE_reSampI, *]

private theorem liftRen_comp {S : Sig} {Γ₁ Γ₂ Γ₃ : List (Ty S)} {a : Ty S}
    (ξ₁ : ∀ ⦃u⦄, ReductionDsl.Var Γ₁ u → ReductionDsl.Var Γ₂ u)
    (ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ₂ u → ReductionDsl.Var Γ₃ u) :
    (fun ⦃_u⦄ (v : ReductionDsl.Var (a :: Γ₁) _u) =>
      ReductionDsl.liftRen ξ₂ (ReductionDsl.liftRen ξ₁ v)) =
      ReductionDsl.liftRen (fun ⦃_u⦄ v => ξ₂ (ξ₁ v)) := by
  funext u v; cases v <;> rfl

private theorem liftRen2_comp {S : Sig} {Γ₁ Γ₂ Γ₃ : List (Ty S)} {a b : Ty S}
    (ξ₁ : ∀ ⦃u⦄, ReductionDsl.Var Γ₁ u → ReductionDsl.Var Γ₂ u)
    (ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ₂ u → ReductionDsl.Var Γ₃ u) :
    (fun ⦃_u⦄ (v : ReductionDsl.Var (a :: b :: Γ₁) _u) =>
      ReductionDsl.liftRen (ReductionDsl.liftRen ξ₂)
        (ReductionDsl.liftRen (ReductionDsl.liftRen ξ₁) v)) =
      ReductionDsl.liftRen (ReductionDsl.liftRen (fun ⦃_u⦄ v => ξ₂ (ξ₁ v))) := by
  funext u v; cases v with | zero => rfl | succ v' => cases v' <;> rfl

private theorem expr_renameM_comp {S : Sig} {O' : Ops S} :
    ∀ {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S} (e : Expr O' Γ₁ t)
      (ξ₁ : ∀ ⦃u⦄, ReductionDsl.Var Γ₁ u → ReductionDsl.Var Γ₂ u)
      (ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ₂ u → ReductionDsl.Var Γ₃ u),
      (e.renameM ξ₁).renameM ξ₂ = e.renameM (fun ⦃_u⦄ v => ξ₂ (ξ₁ v)) := by
  intro Γ₁ Γ₂ Γ₃ t e
  induction e generalizing Γ₂ Γ₃ with
  | caseOpt _ _ _ ih1 ih2 ih3 =>
    intro ξ₁ ξ₂; dsimp only [Expr.renameM]; rw [ih1, ih2, ih3, liftRen_comp]
  | caseSum _ _ _ ih1 ih2 ih3 =>
    intro ξ₁ ξ₂; dsimp only [Expr.renameM]; rw [ih1, ih2, ih3, liftRen_comp, liftRen_comp]
  | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
    intro ξ₁ ξ₂; dsimp only [Expr.renameM]; rw [ih1, ih2, liftRen_comp]
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
    intro ξ₁ ξ₂; dsimp only [Expr.renameM]; rw [ih1, ih2, ih3, liftRen2_comp]
  | _ => intros; simp only [Expr.renameM, *]

private theorem comp_renameM_congr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t}
    {ξ₁ ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
    (h : ∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ξ₁ v = ξ₂ v) :
    c.renameM ξ₁ = c.renameM ξ₂ := by
  have heq : ξ₁ = ξ₂ := funext fun _ => funext fun v => h v
  subst heq; rfl

private theorem postE_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (q : OpQ O T' o) {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u) :
    q.postE Δ = (q.postE Γ).renameM (ReductionDsl.liftRen (ReductionDsl.liftRen ξ)) := by
  unfold OpQ.postE
  rw [expr_renameM_comp]
  refine congrArg (Expr.renameM · q.post) (funext fun _ => funext fun v => ?_)
  rcases v with _ | v
  · rfl
  · rcases v with _ | v
    · rfl
    · exact nomatch v

theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ₁ Γ₂ Γ₃ : List (Ty S)} {t : Ty S} (c : Comp O I Γ₁ t)
    (ξ₁ : ∀ ⦃u⦄, ReductionDsl.Var Γ₁ u → ReductionDsl.Var Γ₂ u)
    (ξ₂ : ∀ ⦃u⦄, ReductionDsl.Var Γ₂ u → ReductionDsl.Var Γ₃ u) :
    (c.renameM ξ₁).renameM ξ₂ = c.renameM (fun ⦃_u⦄ v => ξ₂ (ξ₁ v)) := by
  induction c generalizing Γ₂ Γ₃ with
  | ret _ | sample _ _ | query _ _ => simp only [Comp.renameM, expr_renameM_comp]
  | bind _ _ ih1 ih2 => dsimp only [Comp.renameM]; rw [ih1, ih2, liftRen_comp]
  | ite _ _ _ ih1 ih2 => dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih1, ih2]
  | caseOpt _ _ _ ih1 ih2 => dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih1, ih2, liftRen_comp]
  | caseSum _ _ _ ih1 ih2 => dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih1, ih2, liftRen_comp, liftRen_comp]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih, liftRen_comp]
  | consumeFirstM _ _ _ _ ih =>
    dsimp only [Comp.renameM]; rw [expr_renameM_comp, ih, expr_renameM_comp, liftRen_comp]
  | foldM _ _ _ _ ih => dsimp only [Comp.renameM]; rw [expr_renameM_comp, expr_renameM_comp, ih, liftRen2_comp]

theorem liftE_renameM_gen {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      liftE I E tbl stbl (e.renameM ξ) = (liftE I E tbl stbl e).renameM ξ := by
  have hguard : ∀ {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
      (c : Comp O (withOpQ I E tbl stbl) Γ t)
      (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u),
      guardQ tbl (e.renameM ξ) (c.renameM ξ) = (guardQ tbl e c).renameM ξ := fun e c ξ => by
    unfold guardQ; rw [qFree_renameM]; split_ifs <;> rfl
  have hL1 : ∀ {Γ Δ : List (Ty S)} {a b t : Ty S} (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u)
      (c : Comp O (withOpQ I E tbl stbl) (a :: Γ) t),
      (c.renameM (ReductionDsl.liftRen ξ)).renameM (ReductionDsl.liftRen (fun ⦃_⦄ (v : ReductionDsl.Var Δ _) => (ReductionDsl.Var.succ v : ReductionDsl.Var (b :: Δ) _))) =
        (c.renameM (ReductionDsl.liftRen (fun ⦃_⦄ (v : ReductionDsl.Var Γ _) => (ReductionDsl.Var.succ v : ReductionDsl.Var (b :: Γ) _)))).renameM (ReductionDsl.liftRen (ReductionDsl.liftRen ξ)) :=
    fun ξ c => by rw [comp_renameM_comp, comp_renameM_comp]; exact comp_renameM_congr fun _ v => by cases v <;> rfl
  intro Γ Δ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
    intro ξ; dsimp only [Expr.renameM, liftE]
    by_cases h : (tbl o).isSome = true
    · simp only [h, ↓reduceDIte, Comp.renameM, iha, postE_renameM ((tbl o).get h) ξ]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceDIte]; rw [iha, ← hguard]; rfl
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [iha, ← hguard]; rfl
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [iha, ← hguard]
    congr 1; dsimp only [Comp.renameM, Comp.wk1]; rw [ihb, comp_renameM_comp, comp_renameM_comp]; rfl
  | letE a b iha ihb => intro ξ; dsimp only [Expr.renameM, liftE]; rw [iha, ihb, ← hguard]; rfl
  | ite c a b ihc iha ihb =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihc, ← hguard]
    congr 1; dsimp only [Comp.renameM, Comp.wk1]
    rw [iha, ihb, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]; rfl
  | caseOpt e n s ihe ihn ihs =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihe, ← hguard]
    congr 1; dsimp only [Comp.renameM, Expr.renameM, Comp.wk1]
    rw [ihn, ihs, hL1, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]; rfl
  | caseSum e l r ihe ihl ihr =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihe, ← hguard]
    congr 1; dsimp only [Comp.renameM, Expr.renameM]; rw [ihl, ihr, hL1, hL1]; rfl
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihl, ← hguard]
    congr 1; dsimp only [Comp.renameM, Expr.renameM]; rw [ihp, hL1]; rfl
  | foldrB K l z f ihl ihz ihf =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihl, ← hguard]
    congr 1; dsimp only [Comp.renameM, Expr.renameM, Comp.wk2]
    rw [ihz, ihf, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]
    congr 1; congr 1; congr 1
    exact congrArg (Comp.foldM K _ _) (comp_renameM_congr fun _ v => by cases v with | zero => rfl | succ v' => cases v' <;> rfl)
  | tset m i a ihm ihi iha =>
    intro ξ; dsimp only [Expr.renameM, liftE]; rw [ihm, ← hguard]
    congr 1; dsimp only [Comp.renameM, Comp.wk1, Comp.wk2]
    rw [ihi, iha, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]; rfl

theorem liftE_renameM_eq {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {Γ Δ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u) :
    liftE I E tbl (noStbl I) (e.renameM ξ) = (liftE I E tbl (noStbl I) e).renameM ξ :=
  liftE_renameM_gen I E tbl (noStbl I) e ξ

theorem wireEval_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
    {t : Ty S} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    wireEval (c.renameM ξ) ρ₂ = wireEval c ρ₁ := by
  induction c generalizing Δ with
  | ret e => simp [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
  | bind c k ihc ihk =>
    simp only [Comp.renameM, wireEval, ihc hξ]
    exact bind_congr fun x => ihk (ReductionDsl.get_liftRen hξ x)
  | ite b c d ihc ihd =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval b hξ]
    split_ifs <;> [exact ihc hξ; exact ihd hξ]
  | caseOpt e n s ihn ihs =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | none => exact ihn hξ
    | some x => exact ihs (ReductionDsl.get_liftRen hξ x)
  | caseSum e l r ihl ihr =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with
    | inl x => exact ihl (ReductionDsl.get_liftRen hξ x)
    | inr y => exact ihr (ReductionDsl.get_liftRen hξ y)
  | sample s e =>
    dsimp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hξ]
  | query g e =>
    dsimp only [Comp.renameM, wireEval]; rw [Expr.renameM_eval e hξ]
  | iter n e body ihb =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval e hξ]
    have hcongr : ∀ m a,
        iterM (fun a' => wireEval (body.renameM (ReductionDsl.liftRen ξ)) (.cons a' ρ₂)) m a =
          iterM (fun a' => wireEval body (.cons a' ρ₁)) m a := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro a; simp only [iterM, ihb (ReductionDsl.get_liftRen hξ a)]
        exact bind_congr fun b => ihm b
    exact hcongr n (e.eval ρ₁)
  | findM K l p ihp =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
    have hcongr : ∀ xs,
        findML (fun x => wireEval (p.renameM (ReductionDsl.liftRen ξ)) (.cons x ρ₂)) xs =
          findML (fun x => wireEval p (.cons x ρ₁)) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [findML, ihp (ReductionDsl.get_liftRen hξ x), ih]
    exact hcongr _
  | anyM K l p ihp =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
    have hcongr : ∀ xs,
        anyML (fun x => wireEval (p.renameM (ReductionDsl.liftRen ξ)) (.cons x ρ₂)) xs =
          anyML (fun x => wireEval p (.cons x ρ₁)) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [anyML, ihp (ReductionDsl.get_liftRen hξ x), ih]
    exact hcongr _
  | mapM K l f ihf =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
    have hcongr : ∀ xs,
        mapML (fun x => wireEval (f.renameM (ReductionDsl.liftRen ξ)) (.cons x ρ₂)) xs =
          mapML (fun x => wireEval f (.cons x ρ₁)) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih => simp only [mapML, ihf (ReductionDsl.get_liftRen hξ x), ih]
    exact hcongr _
  | consumeFirstM K l p mk ihp =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ]
    have hcongr : ∀ xs,
        consumeFirstML
            (fun x => wireEval (p.renameM (ReductionDsl.liftRen ξ)) (.cons x ρ₂))
            (fun x => (mk.renameM (ReductionDsl.liftRen ξ)).eval (.cons x ρ₂)) xs =
          consumeFirstML (fun x => wireEval p (.cons x ρ₁))
            (fun x => mk.eval (.cons x ρ₁)) xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [consumeFirstML, ihp (ReductionDsl.get_liftRen hξ x),
          Expr.renameM_eval mk (ReductionDsl.get_liftRen hξ x), ih]
    exact hcongr _
  | foldM K l z f ihf =>
    simp only [Comp.renameM, wireEval, Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
    have hcongr : ∀ b xs,
        foldML (fun x acc =>
            wireEval (f.renameM (ReductionDsl.liftRen (ReductionDsl.liftRen ξ)))
              (.cons x (.cons acc ρ₂))) b xs =
          foldML (fun x acc => wireEval f (.cons x (.cons acc ρ₁))) b xs := by
      intro b xs; induction xs generalizing b with
      | nil => rfl
      | cons x xs ih =>
        simp only [foldML,
          ihf (ReductionDsl.get_liftRen (ReductionDsl.get_liftRen hξ b) x)]
        exact bind_congr fun b' => ih b'
    exact hcongr _ _

theorem exprFitsW_renameM_iff {S : Sig} {O : Ops S} (w : ℕ)
    (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
      {t : Ty S} (e : Expr O Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      (exprFitsW w enc (e.renameM ξ) ρ₂ ↔ exprFitsW w enc e ρ₁) :=
  fun {_ _ ξ _} e {_ _} hξ => ElimDynTransferBase.exprFitsW_renameM_iff w enc ξ e hξ

theorem compFitsW_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) :
    ∀ {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, ReductionDsl.Var Γ u → ReductionDsl.Var Δ u}
      {t : Ty S} (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ},
      (∀ ⦃u⦄ (v : ReductionDsl.Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) →
      (compFitsW w enc A (c.renameM ξ) ρ₂ ↔ compFitsW w enc A c ρ₁) :=
  fun {_ _ ξ _} c {_ _} hξ => ElimDynTransferBase.compFitsW_renameM_iff w enc A ξ c hξ


/-- Count of additive list-combinator branches (`findB`/`anyB`/`mapB`/`foldrB`) in `e`. -/
@[expose] def eBranches {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a | _, _, .op _ a =>
      eBranches a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => max (eBranches a) (eBranches b)
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      max (eBranches c) (max (eBranches a) (eBranches b))
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => eBranches a + eBranches b
  | _, _, .foldrB _ a b c => eBranches a + eBranches b + eBranches c

theorem eBranches_pos {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ eBranches e := by
  intro Γ t e
  induction e <;> simp only [eBranches] <;> omega

/-- Max of `eBranches` across all embedded expressions in `c`. -/
@[expose] def cBranches {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => eBranches e
  | _, _, .bind c k => max (cBranches c) (cBranches k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      max (eBranches b) (max (cBranches c) (cBranches d))
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      max (eBranches e) (cBranches b)
  | _, _, .consumeFirstM _ l p m => max (eBranches l) (max (cBranches p) (eBranches m))
  | _, _, .foldM _ l z f => max (eBranches l) (max (eBranches z) (cBranches f))

theorem eDepth_compilePureExpr_le_branches {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {D : ℕ}
    (hOp : ∀ o, eDepth (M.opMacro o) ≤ D) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      eDepth (compilePureExpr M e) ≤ eDepth e + D * eBranches e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    simp only [compilePureExpr, eDepth, eBranches, Nat.mul_one]; omega
  | op o a iha =>
    have ho := hOp o
    have hb := Nat.mul_le_mul_left D (eBranches_pos a)
    simp only [compilePureExpr, eDepth, eBranches, Expr.wkTop1, eDepth_renameM, Nat.mul_one] at hb ⊢
    omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    simp only [compilePureExpr, eDepth, eBranches]; omega
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    simp only [compilePureExpr, eDepth, eBranches, Nat.mul_add]; omega
  | foldrB _ a b c iha ihb ihc =>
    simp only [compilePureExpr, eDepth, eBranches, Nat.mul_add]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
    simp only [compilePureExpr, eDepth, eBranches]
    have h1 := Nat.mul_le_mul_left D (Nat.le_max_left (eBranches a) (eBranches b))
    have h2 := Nat.mul_le_mul_left D (Nat.le_max_right (eBranches a) (eBranches b))
    omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
    simp only [compilePureExpr, eDepth, eBranches]
    have h1 := Nat.mul_le_mul_left D
      ((Nat.le_max_left (eBranches a) (eBranches b)).trans (Nat.le_max_right (eBranches c) _))
    have h2 := Nat.mul_le_mul_left D
      ((Nat.le_max_right (eBranches a) (eBranches b)).trans (Nat.le_max_right (eBranches c) _))
    have h3 := Nat.mul_le_mul_left D
      (Nat.le_max_left (eBranches c) (max (eBranches a) (eBranches b)))
    omega

theorem cDepth_compilePureComp_le_branches {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {D : ℕ}
    (hOp : ∀ o, eDepth (M.opMacro o) ≤ D)
    (hSamp : ∀ s, cDepth (M.sampMacro s) ≤ D)
    (hQuery : ∀ g, cDepth (M.queryMacro g) ≤ D) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      cDepth (compilePureComp M c) ≤ 2 * cDepth c + D * cBranches c := by
  intro Γ t c
  induction c with
  | ret e =>
    have he := eDepth_compilePureExpr_le_branches M hOp e
    simp only [compilePureComp, cDepth, cBranches]; omega
  | bind c k ihc ihk =>
    simp only [compilePureComp, cDepth, cBranches]
    have h1 := Nat.mul_le_mul_left D (Nat.le_max_left (cBranches c) (cBranches k))
    have h2 := Nat.mul_le_mul_left D (Nat.le_max_right (cBranches c) (cBranches k))
    omega
  | sample s e =>
    have he := eDepth_compilePureExpr_le_branches M hOp e
    have hs := hSamp s
    have hb := Nat.mul_le_mul_left D (eBranches_pos e)
    simp only [compilePureComp, cDepth, cBranches, compWkTop1, cDepth_renameM, Nat.mul_one] at hb ⊢
    omega
  | query g e =>
    have he := eDepth_compilePureExpr_le_branches M hOp e
    have hq := hQuery g
    have hb := Nat.mul_le_mul_left D (eBranches_pos e)
    simp only [compilePureComp, cDepth, cBranches, compWkTop1, cDepth_renameM, Nat.mul_one] at hb ⊢
    omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := eDepth_compilePureExpr_le_branches M hOp b
    simp only [compilePureComp, cDepth, cBranches]
    have h1 := Nat.mul_le_mul_left D
      ((Nat.le_max_left (cBranches c) (cBranches d)).trans (Nat.le_max_right (eBranches b) _))
    have h2 := Nat.mul_le_mul_left D
      ((Nat.le_max_right (cBranches c) (cBranches d)).trans (Nat.le_max_right (eBranches b) _))
    have h3 := Nat.mul_le_mul_left D
      (Nat.le_max_left (eBranches b) (max (cBranches c) (cBranches d)))
    omega
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
    have he := eDepth_compilePureExpr_le_branches M hOp e
    simp only [compilePureComp, cDepth, cBranches]
    have h1 := Nat.mul_le_mul_left D (Nat.le_max_left (eBranches e) (cBranches b))
    have h2 := Nat.mul_le_mul_left D (Nat.le_max_right (eBranches e) (cBranches b))
    omega
  | consumeFirstM _ l p m ihp =>
    have hl := eDepth_compilePureExpr_le_branches M hOp l
    have hm := eDepth_compilePureExpr_le_branches M hOp m
    simp only [compilePureComp, cDepth, cBranches]
    have h1 := Nat.mul_le_mul_left D
      ((Nat.le_max_left (cBranches p) (eBranches m)).trans (Nat.le_max_right (eBranches l) _))
    have h2 := Nat.mul_le_mul_left D
      ((Nat.le_max_right (cBranches p) (eBranches m)).trans (Nat.le_max_right (eBranches l) _))
    have h3 := Nat.mul_le_mul_left D
      (Nat.le_max_left (eBranches l) (max (cBranches p) (eBranches m)))
    omega
  | foldM _ l z f ihf =>
    have hl := eDepth_compilePureExpr_le_branches M hOp l
    have hz := eDepth_compilePureExpr_le_branches M hOp z
    simp only [compilePureComp, cDepth, cBranches]
    have h1 := Nat.mul_le_mul_left D
      ((Nat.le_max_left (eBranches z) (cBranches f)).trans (Nat.le_max_right (eBranches l) _))
    have h2 := Nat.mul_le_mul_left D
      ((Nat.le_max_right (eBranches z) (cBranches f)).trans (Nat.le_max_right (eBranches l) _))
    have h3 := Nat.mul_le_mul_left D
      (Nat.le_max_left (eBranches l) (max (eBranches z) (cBranches f)))
    omega

/-! ### 3.2 `hCost`, `hReq ≤ 2 ^ 14`, width headroom, and `XQ` / `compSz` site bounds -/

theorem cost_inlR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (r : RestQ S T) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), (Comp.inlR I r c).cost = c.cost :=
  ElimDynTransferBase.cost_inlR I r

theorem cost_inlR_liftC_reSampC {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T')
    (r : RestQ S T') {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (Comp.inlR (withOpQ (reSampI I f) E tbl (noStbl (reSampI I f))) r
      (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f c))).cost =
      (liftC I E tbl (noStbl I) c).cost := by
  rw [cost_inlR, liftC_reSampC_cost]

private theorem fsTbl_inl_isSome_false {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o) :
    (fsTbl ℓ Pt pe C encT (.inl o)).isSome = false := rfl

private theorem fsTbl_ptEnc_isSome {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    (fsTbl ℓ Pt pe C encT (.inr (.inl .ptEncPk))).isSome = true := rfl

private theorem postC_fsTbl_ptEnc {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    postC (fsTbl ℓ Pt pe C encT) (.inr (.inl .ptEncPk)) = 1 := rfl

private theorem ovE_eqFig8PubAd_le {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ovE (fsTbl ℓ Pt pe C encT)
      (eqFig8PubAdExpr ℓ Pt C encT (Γ := [.prod fig8PubAdT fig8PubAdT])
        (.fst (.var .zero)) (.snd (.var .zero))) ≤ 60 := by
  simp [eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, opPure, opPtEncPk, ovE, qFree,
    fsTbl_inl_isSome_false C encT pe, fsTbl_ptEnc_isSome C encT pe, postC_fsTbl_ptEnc C encT pe]

private theorem ovC_sampleIdealComp_le {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'} {I : Iface (atomicSig ℓ Pt) T}
    (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      ovC (fsTbl ℓ Pt pe C encT) (sampU (Γ := Γ) b) = 0) :
    ovC (fsTbl ℓ Pt pe C encT) (sampleIdealComp ℓ Pt C encT sampU) ≤ 2500 := by
  have hret :
      ovE (fsTbl ℓ Pt pe C encT)
        (let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT :=
          .var (.succ (.succ .zero))
         let hdr := lHeaderExpr ℓ Pt C encT a
         let ser := .letE (.pair hdr (.var (.succ .zero)))
           (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
         .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)) ≤ 2500 := by
    refine (ovE_le_nine_mul_size (postC_fsTbl C encT pe) rfl).trans ?_
    have hhdr := lHeaderExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT])
      (.var (.succ (.succ .zero)))
    have hser := signalEncodeSerOnlyExpr_size C ℓ encT
    have hsalt := saltOfSlotAdExpr_size C ℓ encT (Γ := [U64, B 32, slotAdT])
      (.var (.succ (.succ .zero)))
    simp only [Expr.size] at hhdr hsalt
    simp only [Expr.size, exprWkTop1_size]
    omega
  dsimp only [sampleIdealComp, sampleU64Comp]
  simp only [ovC, ovG, qFree, opPure, fsTbl_inl_isSome_false C encT pe, hU, Bool.not_false,
    Bool.and_self, ↓reduceIte, Nat.zero_add]
  exact hret

private theorem hybOpMacro_ovE_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') (o) :
    ovE (fsTbl ℓ Pt pe C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) + 3 ≤ 4 * hybOpCU o := by
  have hsz := hybOpMacro_size_le (Pt := Pt) C ℓ encT idOf o
  have hlf : loopFreeE (hybOpMacro (Pt := Pt) C ℓ encT idOf o) = true := by
    rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _) <;> rfl
  have h9 := ovE_le_nine_mul_size (postC_fsTbl C encT pe) hlf
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · have hcg := chainGenExpr_size C ℓ encT (Γ := [.prod .nat BV256]) (.snd (.var .zero))
    dsimp only [hybOpMacro, Ops.sum, Sum.elim, CryptoGames.PRG.Costed.prgOps, mapTy,
      hybBaseTy] at h9 ⊢
    simp only [Expr.size] at hcg h9
    dsimp only [hybOpCU]; omega
  · dsimp only [hybOpCU]; omega
  · dsimp only [hybOpCU]; omega
  · simp [hybOpMacro, hybOpCU, ovE]
  · exact (Nat.add_le_add_right (ovE_eqFig8PubAd_le C encT pe) 3).trans (by dsimp [hybOpCU]; omega)
  · simp [hybOpMacro, eqPlainExpr, opPure, hybOpCU, ovE, qFree, fsTbl_inl_isSome_false C encT pe]
  · simp [hybOpMacro, eqWireSaltCtExpr, opPure, hybOpCU, ovE, qFree,
      fsTbl_inl_isSome_false C encT pe]
  · simp [hybOpMacro, hybOpCU, ovE]

private theorem hybOpMacro_lift_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι ι' : Type} {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    {I : Iface (atomicSig ℓ Pt) T} (E : TEmbed T T') (pe : TEmbed (sessPrimSpec ℓ Pt) T')
    (hℓ : ℓ < 10 ^ 6) (o) :
    (liftE I E (fsTbl ℓ Pt pe C encT) (noStbl I) (hybOpMacro (Pt := Pt) C ℓ encT idOf o)).cost +
      3 ≤ 5 * hybOpCU o := by
  have hc := hybOpMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ o
  have hl := liftE_cost_le_add (I := I) (E := E) (tbl := fsTbl ℓ Pt pe C encT) (stbl := noStbl I)
    (hybOpMacro (Pt := Pt) C ℓ encT idOf o)
  have hov := hybOpMacro_ovE_le C encT idOf pe o
  omega

private theorem prgSampMacro_lift_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
      (noStbl (coinOnlyBaseIface ℓ Pt))
      ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * prgSC s := by
  have hc := prgSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := coinOnlyBaseIface ℓ Pt) (E := coinEmb (sessPrimSpec ℓ Pt))
    (tbl := fsTblCoin ℓ Pt C encT) (stbl := noStbl (coinOnlyBaseIface ℓ Pt))
    ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with (e | u) | (_ | N | (_ | _))
  · exact nomatch e
  · cases u
    have hov := ovC_sampleIdealComp_le (I := coinOnlyBaseIface ℓ Pt) C encT
      (primEmbR (sessPrimSpec ℓ Pt))
      (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
    have hl' := hl.trans (Nat.add_le_add_left hov _)
    dsimp only [prgSC] at hc ⊢; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega

private theorem multiSampMacro_lift_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (s) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)).cost + 2 ≤ 5 * multiSC s := by
  have hc := multiSampMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ s
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  rcases s with u | (_ | N | (_ | _))
  · cases u
    have hov := ovC_sampleIdealComp_le (I := slotOtccaTargetIface ℓ Pt) C encT
      (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
    have hl' := hl.trans (Nat.add_le_add_left hov _)
    dsimp only [multiSC] at hc ⊢; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega
  · change _ ≤ _ + 0 at hl; omega

private theorem multiQueryMacro_lift_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hℓ : ℓ < 10 ^ 6) (g) :
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)).cost + 2 ≤ 5 * multiQC g := by
  have hc := multiQueryMacro_cost_le (Pt := Pt) C ℓ encT idOf hℓ g
  have hl := liftC_cost_le_add (I := slotOtccaTargetIface ℓ Pt)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (stbl := noStbl (slotOtccaTargetIface ℓ Pt))
    ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g)
  have hov : ovC (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) = 0 := by cases g <;> rfl
  omega

theorem slotToHybridHopIndex_le_bound {qR j : ℕ} (hj : j < fsSlotCount qR) :
    slotToHybridHopIndex qR j ≤ 2 * (qR + maxForwardJumps + 1) := by
  have hmfj : maxForwardJumps = 25000 := rfl
  unfold fsSlotCount slotToHybridHopIndex at *
  split_ifs at * <;> omega

private theorem cost_liftC_castHandlePre {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {σ π ch Q₁ R₁ Q₂ R₂ : Ty S} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    (c : Comp O I [σ, Q₁] (.sum (.prod R₁ σ) (.prod ch (.prod π σ)))) :
    (liftC I E tbl (noStbl I)
      (Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre hQ hR c)).cost =
      (liftC I E tbl (noStbl I) c).cost := by
  cases hQ; cases hR; rfl

private theorem cost_liftC_castResume {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {σ π rIn2 R₁ R₂ : Ty S} (hR : R₁ = R₂)
    (c : Comp O I [σ, π, rIn2] (.prod R₁ σ)) :
    (liftC I E tbl (noStbl I)
      (Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume hR c)).cost =
      (liftC I E tbl (noStbl I) c).cost := by
  cases hR; rfl

private theorem cost_liftC_castHandle {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec.{0, 0} ι} {T' : OracleSpec ι'}
    (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    {σ Q₁ R₁ Q₂ R₂ : Ty S} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    (c : Comp O I [σ, Q₁] (.prod R₁ σ)) :
    (liftC I E tbl (noStbl I)
      (Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle hQ hR c)).cost =
      (liftC I E tbl (noStbl I) c).cost := by
  cases hQ; cases hR; rfl

private theorem cDepth_castHandlePre {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {I : Iface S T}
    {σ π ch Q₁ R₁ Q₂ R₂ : Ty S} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    (c : Comp O I [σ, Q₁] (.sum (.prod R₁ σ) (.prod ch (.prod π σ)))) :
    cDepth (Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandlePre hQ hR c) = cDepth c := by
  cases hQ; cases hR; rfl

private theorem cDepth_castResume {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {I : Iface S T}
    {σ π rIn2 R₁ R₂ : Ty S} (hR : R₁ = R₂)
    (c : Comp O I [σ, π, rIn2] (.prod R₁ σ)) :
    cDepth (Computational.Proofs.ReductionDsl.FsAtomicMacros.castResume hR c) = cDepth c := by
  cases hR; rfl

private theorem cDepth_castHandle {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {I : Iface S T}
    {σ Q₁ R₁ Q₂ R₂ : Ty S} (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
    (c : Comp O I [σ, Q₁] (.prod R₁ σ)) :
    cDepth (Computational.Proofs.ReductionDsl.FsAtomicMacros.castHandle hQ hR c) = cDepth c := by
  cases hQ; cases hR; rfl

private theorem prgRed_phase_costs_of_fin {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) {m : ℕ} (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (fin : Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hQ : mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.Q = (fsaeadRatchetCodec ℓ Pt).Q)
    (hR : mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.R = (fsaeadRatchetCodec ℓ Pt).R)
    (hfClean : cleanC fin = true)
    (hfCost : compCostBound hybOpCU prgSC Empty.elim fin ≤ 100) :
    let P₀ := CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    let R₀ : TwoStageCostedReduction _ _ _ CryptoGames.FSAEAD.Costed.ratchetCodec
      (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs))
      .unit .bool .unit .unit .bool :=
      { σ := CryptoGames.FSAEAD.Thm5.Costed.stTy
        π := .unit
        init := P₀.init
        handlePre := P₀.handlePre
        chDone := P₀.chDone
        resume := P₀.resume
        handlePost := P₀.handlePost
        finish := fin }
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧
    RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧
    RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧
    RL.finish.cost ≤ 500 := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hm2 : m / 2 ≤ fsQ q + 25002 := by omega
  have hbJ := Computational.Proofs.ReductionDsl.FsAtomicBounds.bits_le_qR_add_15 hm2
  have hb0 : ReductionDsl.bits 0 = 1 := rfl
  let I₀' := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀') (sC := prgSC) (qC := Empty.elim)
    (by dsimp [prgSC]; omega) (by dsimp [prgSC]; omega) (mSlot := 0) hm2 (Nat.zero_le _)
    (isLookaheadHop m)
    (fun {Δ} ia =>
      Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none none
    (fun {Δ} ia => by
      change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    trivial trivial
  have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀') (sC := prgSC) (qC := Empty.elim)
    (by dsimp [prgSC]; omega) (fsQ q) (isLookaheadHop m)
  have h5 : ∀ {Γ t} (c : Comp _ _ Γ t) (hc : cleanC c = true),
      (liftC (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
        (noStbl (coinOnlyBaseIface ℓ Pt))
        (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤
      5 * compCostBound hybOpCU prgSC Empty.elim c := fun c hc =>
    liftC_compilePureComp_cost_le5 _ _ _ _ _ _
      (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le C encT idOf _ (primEmbR (sessPrimSpec ℓ Pt)) hℓ)
      (prgSampMacro_lift_le C encT idOf hℓ) (fun e => nomatch e) hc
  intro P₀ R₀ RL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le ((h5 _ rfl).trans ?_)
    refine Nat.mul_le_mul_left 5 ?_
    dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
      CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
      Expr.v0, Expr.v1, compCostBound, exprCostBound, prgSC]
    simp only [hb0]; omega
  · exact (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le
      ((cost_liftC_castHandlePre _ _ _ hQ hR _).trans_le
        ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 hh)))
  · refine (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le ((h5 _ rfl).trans ?_)
    have hcd : compCostBound hybOpCU prgSC Empty.elim R₀.chDone ≤ 10 := by
      dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, compCostBound, exprCostBound]; omega
    omega
  · exact (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le
      ((cost_liftC_castResume _ _ _ hR _).trans_le
        ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 hr)))
  · refine (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le
      ((cost_liftC_castHandle _ _ _ hQ hR _).trans_le ((h5 _ rfl).trans ?_))
    have hhp : compCostBound hybOpCU prgSC Empty.elim R₀.handlePost ≤ 20 := by
      dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC, Expr.v0, compCostBound, exprCostBound]; omega
    omega
  · exact (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le
      ((h5 _ hfClean).trans (Nat.mul_le_mul_left 5 hfCost))

private theorem multiRed_phase_costs_of_fin {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool)
    (fin : Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hQ : mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.Q = (fsaeadRatchetCodec ℓ Pt).Q)
    (hR : mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.R = (fsaeadRatchetCodec ℓ Pt).R)
    (hfClean : cleanC fin = true)
    (hfCost : compCostBound hybOpCU multiSC multiQC fin ≤ 100) :
    let P₀ := CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps
      (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
    let R₀ : TwoStageCostedReduction _ _ _ CryptoGames.FSAEAD.Costed.ratchetCodec
      .unit .unit .bool .unit .unit .bool :=
      { σ := CryptoGames.FSAEAD.Thm5.Costed.stTy
        π := .unit
        init := P₀.init
        handlePre := P₀.handlePre
        chDone := P₀.chDone
        resume := P₀.resume
        handlePost := P₀.handlePost
        finish := fin }
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (multiMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧
    RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧
    RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧
    RL.finish.cost ≤ 500 := by
  have hmfj : maxForwardJumps = 25000 := rfl
  have hN : (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) ≤ fsQ q + 25002 := by
    split_ifs <;> omega
  have hb0 : ReductionDsl.bits 0 = 1 := rfl
  let I₀' := CryptoGames.OTCCA.Costed.otccaIface
    (S := Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  have hh := hybHandlePreC_cost_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀') (sC := multiSC) (qC := multiQC)
    (by dsimp [multiSC]; omega) (by dsimp [multiSC]; omega) hN hN la
    (fun {Δ} ia =>
      Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun {Δ} ia => by
      change exprCostBoundUB hybOpCU ia + 2190000 ≤ exprCostBoundUB hybOpCU ia + 2500000; omega)
    (fun {Δ} x => by
      dsimp only [I₀', CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC,
        CryptoGames.FSAEAD.Thm5.Costed.callC,
        Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps',
        Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface',
        Ops.sum, CryptoGames.PRG.Costed.prgOps, CryptoGames.OTCCA.Costed.otccaOps,
        CryptoGames.OTCCA.Costed.otccaIface, Iface.withSamp, Expr.v0, Expr.v1,
        compCostBoundUB, exprCostBoundUB, multiSC, multiQC]; omega)
    (fun {Δ} x => by
      change exprCostBoundUB hybOpCU x + 63000 ≤ exprCostBoundUB hybOpCU x + 70000; omega)
  have hr := hybResumeC_cost_le (Pt := Pt) C ℓ encT idOf
    (I₀ := I₀') (sC := multiSC) (qC := multiQC)
    (by dsimp [multiSC]; omega) (fsQ q) la
  have h5 : ∀ {Γ t} (c : Comp _ _ Γ t) (hc : cleanC c = true),
      (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIface ℓ Pt))
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c)).cost ≤
      5 * compCostBound hybOpCU multiSC multiQC c := fun c hc =>
    liftC_compilePureComp_cost_le5 _ _ _ _ _ _
      (hybOpMacro_cost_le C ℓ encT idOf hℓ)
      (hybOpMacro_lift_le C encT idOf _ (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) hℓ)
      (multiSampMacro_lift_le C encT idOf hℓ) (multiQueryMacro_lift_le C encT idOf hℓ) hc
  intro P₀ R₀ RL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le ((h5 _ rfl).trans ?_)
    refine Nat.mul_le_mul_left 5 ?_
    dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
      CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
      Expr.v0, compCostBound, exprCostBound, multiSC]
    simp only [hb0]; omega
  · exact (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le
      ((cost_liftC_castHandlePre _ _ _ hQ hR _).trans_le
        ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 hh)))
  · refine (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le ((h5 _ rfl).trans ?_)
    have hcd : compCostBound hybOpCU multiSC multiQC R₀.chDone ≤ 10 := by
      dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, compCostBound, exprCostBound]; omega
    omega
  · exact (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le
      ((cost_liftC_castResume _ _ _ hR _).trans_le
        ((h5 _ rfl).trans (Nat.mul_le_mul_left 5 hr)))
  · refine (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le
      ((cost_liftC_castHandle _ _ _ hQ hR _).trans_le ((h5 _ rfl).trans ?_))
    have hhp : compCostBound hybOpCU multiSC multiQC R₀.handlePost ≤ 20 := by
      dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
        CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC, Expr.v0, compCostBound, exprCostBound]; omega
    omega
  · exact (cost_inlR_liftC_reSampC _ _ _ _ _ _).trans_le
      ((h5 _ hfClean).trans (Nat.mul_le_mul_left 5 hfCost))

theorem fsTbl_postE_eDepth_le {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {ι' : Type} {T' : OracleSpec ι'} (pe : TEmbed (sessPrimSpec ℓ Pt) T') :
    ∀ o (h : (fsTbl ℓ Pt pe C encT o).isSome = true) Γ,
      eDepth (((fsTbl ℓ Pt pe C encT o).get h).postE Γ) ≤ 2 := by
  rintro (o₁ | (⟨⟩ | o₃)) h Γ
  · exact nomatch h
  · unfold OpQ.postE; rw [eDepth_renameM]
    dsimp only [fsTbl, ReductionDsl.OpQuerySess.OpQTbl.sum, ReductionDsl.OpQuerySess.ptEncTbl,
      Option.map, Option.get, Expr.inlOps, Expr.inrOps, eDepth]
    omega
  · cases o₃ <;>
      (unfold OpQ.postE; rw [eDepth_renameM]
       dsimp only [fsTbl, ReductionDsl.OpQuerySess.OpQTbl.sum, ReductionDsl.OpQuerySess.symTbl,
         Option.map, Option.get, Expr.inlOps, Expr.inrOps, eDepth]
       omega)

private theorem aeadKEncExpr_eDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    eDepth (aeadKEncExpr ℓ Pt C encT idOf) ≤ 25 := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr, opPure, opPtEncPk, opSym,
    eDepth]
  omega

private theorem aeadKDecExpr_eDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    eDepth (aeadKDecExpr ℓ Pt C encT idOf) ≤ 25 := by
  have hr : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (y : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt (B 32))),
      eDepth (Expr.renameM (Δ := B 32 :: Γ) (fun ⦃_⦄ v => ReductionDsl.Var.succ v) y) = eDepth y :=
    fun y => eDepth_renameM y _
  dsimp only [aeadKDecExpr, eqWireSignalHdrExpr, lHeaderExpr, optBytesEqExpr, pkLitExpr,
    idKeyLitExpr, opPure, opPtEncPk, opSym, eDepth]
  simp only [hr, eDepth]
  omega

private theorem signalEncodeSerOnlyExpr_eDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) :
    eDepth (signalEncodeSerOnlyExpr ℓ Pt C encT) ≤ 20 := by
  dsimp only [signalEncodeSerOnlyExpr, idKeyLitExpr, opPure, opSym, eDepth]
  omega

private theorem aeadREncExpr_eDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    eDepth (aeadREncExpr ℓ Pt C encT idOf) ≤ 35 := by
  have hkE := aeadKEncExpr_eDepth_le (ℓ := ℓ) (Pt := Pt) C encT idOf
  unfold aeadREncExpr
  dsimp only [saltOfSlotAdExpr, opPure, opSym, eDepth]
  rw [show ∀ {Γ}, eDepth (exprWkTop1 ℓ Pt C encT (Γ := Γ) (aeadKEncExpr ℓ Pt C encT idOf)) =
      eDepth (aeadKEncExpr ℓ Pt C encT idOf) from fun {_} => eDepth_renameM _ _]
  omega

private theorem aeadRDecExpr_eDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    eDepth (aeadRDecExpr ℓ Pt C encT idOf) ≤ 35 := by
  have hkD := aeadKDecExpr_eDepth_le (ℓ := ℓ) (Pt := Pt) C encT idOf
  unfold aeadRDecExpr
  dsimp only [saltOfSlotAdExpr, opPure, opSym, eDepth]
  rw [show ∀ {Γ}, eDepth (exprWkTop1 ℓ Pt C encT (Γ := Γ) (aeadKDecExpr ℓ Pt C encT idOf)) =
      eDepth (aeadKDecExpr ℓ Pt C encT idOf) from fun {_} => eDepth_renameM _ _]
  omega

private theorem eqFig8PubAdExpr_eDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) {Γ}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ (fig8PubAdT (Pt := Pt)))
    (hx : eDepth x ≤ 3) (hy : eDepth y ≤ 3) :
    eDepth (eqFig8PubAdExpr ℓ Pt C encT x y) ≤ 35 := by
  have hrB : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (z : Expr (atomicFsOps ℓ Pt C encT) Δ (.opt (B 32))),
      eDepth (Expr.renameM (Δ := B 32 :: Δ) (fun ⦃_⦄ v => ReductionDsl.Var.succ v) z) = eDepth z :=
    fun z => eDepth_renameM z _
  have hrP : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} (z : Expr (atomicFsOps ℓ Pt C encT) Δ (.opt PtT)),
      eDepth (Expr.renameM (Δ := PtT :: Δ) (fun ⦃_⦄ v => ReductionDsl.Var.succ v) z) = eDepth z :=
    fun z => eDepth_renameM z _
  dsimp only [eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, opPure, opPtEncPk, eDepth]
  simp only [hrB, hrP, eDepth]
  omega

private theorem sampleIdealComp_cDepth_le {ℓ : ℕ} {Pt : Type}
    (C : Crypto) (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec.{0, 0} ι}
    {J : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : ReductionDsl.AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) J Γ (.base b.sort))
    (hsamp : ∀ {Γ} b, cDepth (sampU (Γ := Γ) b) ≤ 3) :
    cDepth (sampleIdealComp ℓ Pt C encT (I := J) sampU) ≤ 35 := by
  have hsE := signalEncodeSerOnlyExpr_eDepth_le (ℓ := ℓ) (Pt := Pt) C encT
  have h128a := hsamp (Γ := [B 32, slotAdT (ℓ := ℓ) (Pt := Pt)]) .bv128
  have h128b := hsamp (Γ := [B 32, slotAdT (ℓ := ℓ) (Pt := Pt)]) .bv128
  unfold sampleIdealComp
  dsimp only [sampleU64Comp, lHeaderExpr, saltOfSlotAdExpr, pkLitExpr, opPure, opPtEncPk,
    cDepth, eDepth]
  rw [show ∀ {Δ}, eDepth (exprWkTop1 ℓ Pt C encT (Γ := Δ) (signalEncodeSerOnlyExpr ℓ Pt C encT)) =
      eDepth (signalEncodeSerOnlyExpr ℓ Pt C encT) from fun {_} => eDepth_renameM _ _]
  omega

private theorem hybOpMacro_eDepth_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (o) :
    eDepth (hybOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ 35 := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · dsimp only [hybOpMacro, chainGenExpr, opPure, opSym, eDepth]; omega
  · exact aeadREncExpr_eDepth_le C encT idOf
  · exact aeadRDecExpr_eDepth_le C encT idOf
  · dsimp only [hybOpMacro, eDepth]; omega
  · exact eqFig8PubAdExpr_eDepth_le C encT _ _ (by dsimp [eDepth]; omega) (by dsimp [eDepth]; omega)
  · dsimp only [hybOpMacro, eqPlainExpr, opPure, eDepth]; omega
  · dsimp only [hybOpMacro, eqWireSaltCtExpr, opPure, eDepth]; omega
  · dsimp only [hybOpMacro, eDepth]; omega

private theorem prgSampMacro_cDepth_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (s) :
    cDepth ((prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ 35 := by
  rcases s with (e | ⟨⟨⟩⟩) | (_ | _ | b)
  · exact nomatch e
  · dsimp only [prgZeroMacroBundle]
    exact sampleIdealComp_cDepth_le C encT _ (fun _ => by dsimp only [cDepth, eDepth]; omega)
  · dsimp only [prgZeroMacroBundle, cDepth, eDepth]; omega
  · dsimp only [prgZeroMacroBundle, cDepth, eDepth]; omega
  · cases b <;> (dsimp only [prgZeroMacroBundle, cDepth, eDepth]; omega)

private theorem multiSampMacro_cDepth_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (s) :
    cDepth ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ 35 := by
  rcases s with ⟨⟨⟩⟩ | (_ | _ | b)
  · dsimp only [multiMacroBundle]
    exact sampleIdealComp_cDepth_le C encT _ (fun _ => by dsimp only [cDepth, eDepth]; omega)
  · dsimp only [multiMacroBundle, cDepth, eDepth]; omega
  · dsimp only [multiMacroBundle, cDepth, eDepth]; omega
  · cases b <;> (dsimp only [multiMacroBundle, cDepth, eDepth]; omega)

private theorem multiQueryMacro_cDepth_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (g) :
    cDepth ((multiMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) ≤ 35 := by
  cases g <;> dsimp only [multiMacroBundle, cDepth, eDepth] <;> omega

section HybDepthBounds

open CryptoGames.FSAEAD.Thm5.Costed (aeadDecE aeadEncE anyInTransitBody anyInTransitE
  anyUncompInTransitBody anyUncompInTransitE appendKcE beqBoolE callC callE challengeBody
  chainFromBody chainFromC challsContainsBody corruptReceiverDBody corruptReceiverResumeBody
  corruptSenderBody decIdxBody deliverBody encIdxBody eqAdE eqCE eqME findInTransitBody
  findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls hsCorrAt hsCorrKey hsEnded
  hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin hybHandlePreC
  hybResumeC injectBody isCompromisedBody isCompromisedE isSomeE maxNatE mkHS orE
  prependNewSkippedBody prgGenE recAd recCt recIdx recMatchesE recMsg recTy receiveBody
  removeFromTransitBody removeFromTransitE revealBody senderKeyBody skippedContainsE
  skippedRemoveBody skippedRemoveE stTy transmitBody withKcE withSkippedE)

private theorem max_add_right_nat (a b k : ℕ) : max a b + k = max (a + k) (b + k) := by omega
private theorem add_max_right_nat (k a b : ℕ) : k + max a b = max (k + a) (k + b) := by omega

private theorem hybGenStepKc_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T} {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (genStepKcBody (I₀ := I₀) ae G 1 1 (Γ := Δ)) ≤ 20 ∧
    cBranches (genStepKcBody (I₀ := I₀) ae G 1 1 (Γ := Δ)) ≤ 1 := by
  intro ae G
  dsimp only [genStepKcBody, appendKcE, prgGenE]
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
  dsimp only [cDepth, eDepth, cBranches, eBranches]
  exact ⟨by omega, by omega⟩

private theorem hybGenUpTo_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (maxSkip jPos : ℕ) {Δ}
    (i : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ .nat)
    (s : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ stTy) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos i s) ≤ max (eDepth i) (eDepth s) + 25 ∧
    cBranches (genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos i s) ≤ max (eBranches i) (eBranches s) := by
  intro ae G
  have := eDepth_pos s
  have := eBranches_pos s
  dsimp only [genUpToC, genUpToBody, withKcE, hsNKeys, hsKeysT, callC]
  generalize hbs : genStepKcBody (I₀ := I₀) ae G 1 1 (Γ := _) = bs
  have hbs_b : cDepth bs ≤ 20 ∧ cBranches bs ≤ 1 := by
    rw [← hbs]; exact hybGenStepKc_db C ℓ encT idOf
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  dsimp only [cDepth, eDepth, cBranches, eBranches]
  exact ⟨by omega, by omega⟩

private theorem hybDecIdx_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (mSlot : ℕ)
    (specialDec : Option (∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .ct)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Δ (.opt (CryptoGames.FSAEAD.Costed.bt .msg))))
    (hSD : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
          cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (decIdxBody
      (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      ae G 1 1 mSlot specialDec (Γ := Δ)) ≤ 25 ∧
    cBranches (decIdxBody
      (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      ae G 1 1 mSlot specialDec (Γ := Δ)) ≤ 1 := by
  intro ae G
  cases specialDec with
  | none =>
    dsimp only [decIdxBody, hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadDecE, callE]
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    dsimp only [cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  | some sD =>
    have hs := hSD (Δ := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (CryptoGames.FSAEAD.Costed.bt .ct)))) hsTy :: Δ)
      (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
        (.snd (.snd (.snd (.fst .v0)))))
    dsimp only [Expr.v0] at hs
    dsimp only [eDepth, eBranches] at hs
    unfold decIdxBody
    set sub := sD (Δ := .prod (.prod (.opt (CryptoGames.FSAEAD.Costed.bt .msg))
        (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
          (CryptoGames.FSAEAD.Costed.bt .ct)))) hsTy :: Δ)
      (.pair (.pair (.fst (.snd (.fst .v0))) (.fst (.snd (.snd (.fst .v0)))))
        (.snd (.snd (.snd (.fst .v0)))))
    dsimp only [hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadDecE, callE]
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    dsimp only [cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩

private theorem hybEncIdx_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Δ (CryptoGames.FSAEAD.Costed.bt .ct))
    (specialEnc : Option (∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .msg)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Δ (CryptoGames.FSAEAD.Costed.bt .ct)))
    (hSI : ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
      cDepth (sampleIdeal x) ≤ eDepth x + 5 ∧ cBranches (sampleIdeal x) ≤ eBranches x)
    (hSE : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
          cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (encIdxBody
      (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      ae G 1 1 mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 25 ∧
    cBranches (encIdxBody
      (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      ae G 1 1 mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 1 := by
  intro ae G
  have hsi1 := hSI (Δ := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
    (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
    (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
  have hsi2 := hSI (Δ := CryptoGames.FSAEAD.Costed.bt .rs ::
    .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
    (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1))))
  dsimp only [Expr.v0, Expr.v1] at hsi1 hsi2
  dsimp only [eDepth, eBranches] at hsi1 hsi2
  cases specialEnc with
  | none =>
    unfold encIdxBody
    set si1 := sampleIdeal (Δ := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
      (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
    set si2 := sampleIdeal (Δ := CryptoGames.FSAEAD.Costed.bt .rs ::
      .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
      (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1))))
    dsimp only [hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadEncE, callE]
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    dsimp only [cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩
  | some sE =>
    have hs := hSE (Δ := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
      (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
        (.snd (.snd (.fst .v0))))
    dsimp only [Expr.v0] at hs
    dsimp only [eDepth, eBranches] at hs
    unfold encIdxBody
    set si1 := sampleIdeal (Δ := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
      (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
      (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
    set si2 := sampleIdeal (Δ := CryptoGames.FSAEAD.Costed.bt .rs ::
      .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
      (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1))))
    set sub := sE (Δ := .prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
        (CryptoGames.FSAEAD.Costed.bt .msg))) hsTy :: Δ)
      (.pair (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0))))
        (.snd (.snd (.fst .v0))))
    dsimp only [hsKeysT, isCompromisedE, isCompromisedBody, hsCorrAt, aeadEncE, callE]
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
    dsimp only [cDepth, eDepth, cBranches, eBranches]
    exact ⟨by omega, by omega⟩

private theorem hybPrependSkipped_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (maxSkip : ℕ) {Δ'} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (prependNewSkippedBody
      (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      ae G 1 1 maxSkip (Γ := Δ')) ≤ 15 ∧
    cBranches (prependNewSkippedBody
      (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
      ae G 1 1 maxSkip (Γ := Δ')) ≤ 1 := by
  intro ae G
  dsimp only [prependNewSkippedBody]
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  dsimp only [cDepth, eDepth, cBranches, eBranches]
  exact ⟨by omega, by omega⟩

private theorem hybReceive_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (maxSkip jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .ct)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Δ (.opt (CryptoGames.FSAEAD.Costed.bt .msg))))
    (hSD : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
          cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (receiveBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot la specialDec (Γ := Δ)) ≤ 45 ∧
    cBranches (receiveBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot la specialDec (Γ := Δ)) ≤ 2 := by
  intro ae G
  unfold receiveBody
  dsimp only [skippedContainsE, skippedRemoveE, skippedRemoveBody, withSkippedE,
    hsSkipped, hsRecvIdx, hsLastSent, isCompromisedE, isCompromisedBody, hsCorrAt, orE, callE, callC]
  generalize hg0 : genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos
    (.fst (.snd (.snd (.fst .v0)))) (.snd .v0) = g0
  generalize hd0 : decIdxBody
    (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
    ae G 1 1 mSlot specialDec (Γ := _) = d0
  generalize hd0' : decIdxBody
    (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
    ae G 1 1 mSlot specialDec (Γ := _) = d0'
  generalize hp0 : prependNewSkippedBody
    (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
    ae G 1 1 maxSkip (Γ := _) = p0
  have hg0_b : cDepth g0 ≤ 31 ∧ cBranches g0 ≤ 1 := by
    rw [← hg0]
    exact ⟨(hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).1.trans
        (by simp only [Expr.v0, eDepth, max_add_right_nat, Nat.reduceAdd, Nat.max_le]; omega),
      (hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).2.trans
        (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
  have hd0_b : cDepth d0 ≤ 25 ∧ cBranches d0 ≤ 1 := by
    rw [← hd0]; exact hybDecIdx_db C ℓ encT idOf mSlot specialDec hSD
  have hd0'_b : cDepth d0' ≤ 25 ∧ cBranches d0' ≤ 1 := by
    rw [← hd0']; exact hybDecIdx_db C ℓ encT idOf mSlot specialDec hSD
  have hp0_b : cDepth p0 ≤ 15 ∧ cBranches p0 ≤ 1 := by
    rw [← hp0]; exact hybPrependSkipped_db C ℓ encT idOf maxSkip
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  refine ⟨?_, ?_⟩
  · simp only [cDepth, eDepth, max_add_right_nat, Nat.add_assoc,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega
  · simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega

private theorem hybSenderKey_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (q : ℕ) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (senderKeyBody (I₀ := I₀) ae G 1 1 q (Γ := Δ)) ≤ 25 ∧
    cBranches (senderKeyBody (I₀ := I₀) ae G 1 1 q (Γ := Δ)) ≤ 1 := by
  intro ae G
  dsimp only [senderKeyBody, revealBody, chainFromC, chainFromBody, hsCorrAt, hsCorrKey,
    hsLastSent, prgGenE, callC]
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  dsimp only [cDepth, eDepth, cBranches, eBranches]
  exact ⟨by omega, by omega⟩

private theorem hybCorruptSender_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (q : ℕ) (la : Bool) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (corruptSenderBody (I₀ := I₀) ae G 1 1 q la (Γ := Δ)) ≤ 35 ∧
    cBranches (corruptSenderBody (I₀ := I₀) ae G 1 1 q la (Γ := Δ)) ≤ 2 := by
  intro ae G
  unfold corruptSenderBody
  generalize hsk0 : senderKeyBody (I₀ := I₀) ae G 1 1 q (Γ := _) = sk0
  have hsk0_b : cDepth sk0 ≤ 25 ∧ cBranches sk0 ≤ 1 := by
    rw [← hsk0]; exact hybSenderKey_db C ℓ encT idOf q
  dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin,
    hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped]
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  refine ⟨?_, ?_⟩
  · simp only [cDepth, eDepth, max_add_right_nat, Nat.add_assoc,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega
  · simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega

private theorem hybTransmit_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Δ (CryptoGames.FSAEAD.Costed.bt .ct))
    (specialEnc : Option (∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .msg)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Δ (CryptoGames.FSAEAD.Costed.bt .ct)))
    (hSI : ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
      cDepth (sampleIdeal x) ≤ eDepth x + 5 ∧ cBranches (sampleIdeal x) ≤ eBranches x)
    (hSE : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
          cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (transmitBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 45 ∧
    cBranches (transmitBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 2 := by
  intro ae G
  unfold transmitBody
  dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
    hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
  generalize hg0 : genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos _ _ = g0
  generalize he0 : encIdxBody
    (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
    ae G 1 1 mSlot sampleIdeal specialEnc (Γ := _) = e0
  have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
    rw [← hg0]
    exact ⟨(hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).1.trans
        (by simp only [Expr.v0, eDepth, max_add_right_nat, Nat.reduceAdd, Nat.max_le]; omega),
      (hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).2.trans
        (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
  have he0_b : cDepth e0 ≤ 25 ∧ cBranches e0 ≤ 1 := by
    rw [← he0]; exact hybEncIdx_db C ℓ encT idOf mSlot sampleIdeal specialEnc hSI hSE
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  refine ⟨?_, ?_⟩
  · simp only [cDepth, eDepth, max_add_right_nat, Nat.add_assoc,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega
  · simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega

private theorem hybChallenge_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (maxSkip jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Δ (CryptoGames.FSAEAD.Costed.bt .ct))
    (specialEnc : Option (∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .msg)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Δ (CryptoGames.FSAEAD.Costed.bt .ct)))
    (hSI : ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
      cDepth (sampleIdeal x) ≤ eDepth x + 5 ∧ cBranches (sampleIdeal x) ≤ eBranches x)
    (hSE : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
          cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (challengeBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 45 ∧
    cBranches (challengeBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := Δ)) ≤ 2 := by
  intro ae G
  unfold challengeBody
  dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
    hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, orE, isSomeE, callC]
  generalize hg0 : genUpToC (I₀ := I₀) ae G 1 1 maxSkip jPos _ _ = g0
  generalize he0 : encIdxBody
    (I := I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
    ae G 1 1 mSlot sampleIdeal specialEnc (Γ := _) = e0
  have hg0_b : cDepth g0 ≤ 33 ∧ cBranches g0 ≤ 1 := by
    rw [← hg0]
    exact ⟨(hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).1.trans
        (by simp only [Expr.v0, eDepth, max_add_right_nat, Nat.reduceAdd, Nat.max_le]; omega),
      (hybGenUpTo_db C ℓ encT idOf (I₀ := I₀) maxSkip jPos _ _).2.trans
        (by simp only [Expr.v0, eBranches, Nat.max_le]; omega)⟩
  have he0_b : cDepth e0 ≤ 25 ∧ cBranches e0 ≤ 1 := by
    rw [← he0]; exact hybEncIdx_db C ℓ encT idOf mSlot sampleIdeal specialEnc hSI hSE
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5]
  refine ⟨?_, ?_⟩
  · simp only [cDepth, eDepth, max_add_right_nat, Nat.add_assoc,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega
  · simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega

private theorem hybDeliver_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (maxSkip q jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .ct)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Δ (.opt (CryptoGames.FSAEAD.Costed.bt .msg))))
    (hSD : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
          cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (deliverBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := Δ)) ≤ 60 ∧
    cBranches (deliverBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := Δ)) ≤ 5 := by
  intro ae G
  unfold deliverBody
  dsimp only [findInTransitE, findInTransitBody, recMatchesE, eqAdE, eqCE, eqME,
    recIdx, recAd, recMsg, recCt, isCompromisedE, isCompromisedBody, challsContainsBody,
    removeFromTransitE, removeFromTransitBody, maxNatE, orE, mkHS, hsB, hsLastSent, hsCorrAt,
    hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey,
    hsSkipped, callE, callC]
  generalize hr0 : receiveBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot la specialDec (Γ := _) = r0
  have hr0_b : cDepth r0 ≤ 45 ∧ cBranches r0 ≤ 2 := by
    rw [← hr0]; exact hybReceive_db C ℓ encT idOf maxSkip jPos mSlot la specialDec hSD
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  refine ⟨?_, ?_⟩
  · simp only [cDepth, eDepth, max_add_right_nat, add_max_right_nat, Nat.add_assoc,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega
  · simp only [cBranches, eBranches, add_max_right_nat,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega

private theorem hybInject_db {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (maxSkip q jPos mSlot : ℕ) (la : Bool)
    (specialDec : Option (∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .ct)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Δ (.opt (CryptoGames.FSAEAD.Costed.bt .msg))))
    (hSD : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
          cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x) {Δ} :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (injectBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := Δ)) ≤ 60 ∧
    cBranches (injectBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := Δ)) ≤ 5 := by
  intro ae G
  unfold injectBody
  dsimp only [anyInTransitE, anyInTransitBody, recMatchesE, eqAdE, eqCE,
    recIdx, recAd, recCt, isCompromisedE, isCompromisedBody, removeFromTransitE,
    removeFromTransitBody, maxNatE, orE, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded,
    hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callE, callC]
  generalize hr0 : receiveBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot la specialDec (Γ := _) = r0
  have hr0_b : cDepth r0 ≤ 45 ∧ cBranches r0 ≤ 2 := by
    rw [← hr0]; exact hybReceive_db C ℓ encT idOf maxSkip jPos mSlot la specialDec hSD
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
  refine ⟨?_, ?_⟩
  · simp only [cDepth, eDepth, max_add_right_nat, add_max_right_nat, Nat.add_assoc,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega
  · simp only [cBranches, eBranches, add_max_right_nat,
      Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
    omega

private theorem hybSub_depth_branches {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ) T}
    (maxSkip q jPos mSlot : ℕ) (la : Bool)
    (sampleIdeal : ∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) →
      Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        Δ (CryptoGames.FSAEAD.Costed.bt .ct))
    (specialEnc : Option (∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .msg)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Δ (CryptoGames.FSAEAD.Costed.bt .ct)))
    (specialDec : Option (∀ {Δ},
      Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ
        (.prod (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
          (CryptoGames.FSAEAD.Costed.bt .ct)) →
        Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
          (I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
          Δ (.opt (CryptoGames.FSAEAD.Costed.bt .msg))))
    (hSI : ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
      cDepth (sampleIdeal x) ≤ eDepth x + 5 ∧ cBranches (sampleIdeal x) ≤ eBranches x)
    (hSE : match specialEnc with
      | none => True
      | some f => ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
          cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x)
    (hSD : match specialDec with
      | none => True
      | some f => ∀ {Δ} (x : Expr (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf) Δ _),
          cDepth (f x) ≤ eDepth x + 10 ∧ cBranches (f x) ≤ eBranches x) :
    let ae := lAeadR C clampedProtoSignalCodec ℓ encT idOf
    let G := lChainPRG C.F
    cDepth (hybHandlePreC (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la
      sampleIdeal specialEnc specialDec) ≤ 70 ∧
    cBranches (hybHandlePreC (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la
      sampleIdeal specialEnc specialDec) ≤ 5 ∧
    cDepth (hybResumeC (I₀ := I₀) ae G 1 1 maxSkip q la) ≤ 45 ∧
    cBranches (hybResumeC (I₀ := I₀) ae G 1 1 maxSkip q la) ≤ 3 := by
  intro ae G
  have hPre :
      cDepth (hybHandlePreC (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la
        sampleIdeal specialEnc specialDec) ≤ 70 ∧
      cBranches (hybHandlePreC (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la
        sampleIdeal specialEnc specialDec) ≤ 5 := by
    unfold hybHandlePreC
    dsimp only [anyUncompInTransitE, anyUncompInTransitBody, isCompromisedE,
      isCompromisedBody, recIdx, hsEnded, hsChalls, hsInTransit, hsCorrAt, orE, callE, callC]
    generalize htr0 : transmitBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := _) = tr0
    generalize hch0 : challengeBody (I₀ := I₀) ae G 1 1 maxSkip jPos mSlot sampleIdeal specialEnc (Γ := _) = ch0
    generalize hcs0 : corruptSenderBody (I₀ := I₀) ae G 1 1 q la (Γ := _) = cs0
    generalize hdl0 : deliverBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := _) = dl0
    generalize hij0 : injectBody (I₀ := I₀) ae G 1 1 maxSkip q jPos mSlot la specialDec (Γ := _) = ij0
    have htr0_b : cDepth tr0 ≤ 45 ∧ cBranches tr0 ≤ 2 := by
      rw [← htr0]; exact hybTransmit_db C ℓ encT idOf maxSkip jPos mSlot sampleIdeal specialEnc hSI hSE
    have hch0_b : cDepth ch0 ≤ 45 ∧ cBranches ch0 ≤ 2 := by
      rw [← hch0]; exact hybChallenge_db C ℓ encT idOf maxSkip jPos mSlot sampleIdeal specialEnc hSI hSE
    have hcs0_b : cDepth cs0 ≤ 35 ∧ cBranches cs0 ≤ 2 := by
      rw [← hcs0]; exact hybCorruptSender_db C ℓ encT idOf q la
    have hdl0_b : cDepth dl0 ≤ 60 ∧ cBranches dl0 ≤ 5 := by
      rw [← hdl0]; exact hybDeliver_db C ℓ encT idOf maxSkip q jPos mSlot la specialDec hSD
    have hij0_b : cDepth ij0 ≤ 60 ∧ cBranches ij0 ≤ 5 := by
      rw [← hij0]; exact hybInject_db C ℓ encT idOf maxSkip q jPos mSlot la specialDec hSD
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
    refine ⟨?_, ?_⟩
    · simp only [cDepth, eDepth, max_add_right_nat, add_max_right_nat, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
      omega
    · simp only [cBranches, eBranches, add_max_right_nat,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
      omega
  have hRes :
      cDepth (hybResumeC (I₀ := I₀) ae G 1 1 maxSkip q la) ≤ 45 ∧
      cBranches (hybResumeC (I₀ := I₀) ae G 1 1 maxSkip q la) ≤ 3 := by
    unfold hybResumeC corruptReceiverResumeBody
    dsimp only [corruptReceiverDBody, chainFromC, chainFromBody, prgGenE,
      mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
      hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, callC]
    generalize hsk0 : senderKeyBody (I₀ := I₀) ae G 1 1 q (Γ := _) = sk0
    have hsk0_b : cDepth sk0 ≤ 25 ∧ cBranches sk0 ≤ 1 := by
      rw [← hsk0]; exact hybSenderKey_db C ℓ encT idOf q
    dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6, Expr.v7]
    refine ⟨?_, ?_⟩
    · simp only [cDepth, eDepth, max_add_right_nat, Nat.add_assoc,
        Nat.reduceAdd, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
      omega
    · simp only [cBranches, eBranches, Nat.max_le, Nat.reduceLeDiff, true_and, and_true]
      omega
  exact ⟨hPre.1, hPre.2, hRes.1, hRes.2⟩

end HybDepthBounds

private theorem compReq_coin_le_2pow14 {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w) (hw64 : 64 ≤ w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t)
    (hc : cDepth c ≤ 400) :
    compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw) (fsCoinQC ℓ Pt C encT w hw n)
        concreteCompMapCfmCode)
      (Comp.inlR _ _
        (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
          (fsTblCoin ℓ Pt C encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw) c))) ≤ 2 ^ 14 := by
  rw [fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
  have hscR := (fsCoinSampCode_R ℓ Pt C encT (C_R := 7) hw (by decide)).req_le
  have hsc : ∀ s, (fsCoinSampCode ℓ Pt C encT w hw).rS s ≤ 5 := fun s => by have := hscR s; omega
  have hqc : ∀ g, (fsCoinQC ℓ Pt C encT w hw n).rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | g₀) | _)
    · change 1 ≤ 5; omega
    · exact nomatch hs
    · exact nomatch g₀
    · change 1 ≤ 5; omega
  refine (compReq_asm_le_cDepth (fsEMF0 ℓ Pt C encT w) (fsEMF0_extR ℓ Pt C encT w hw64)
    _ _ hsc hqc _).trans ?_
  rw [cDepth_inlR, cDepth_liftC_reSampC]
  have hl := cDepth_liftC_le (coinOnlyBaseIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
    (fsTblCoin ℓ Pt C encT) (fsTbl_postE_eDepth_le C encT _) c
  omega

private theorem compReq_slot_le_2pow14 {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w) (hw64 : 64 ≤ w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : cDepth c ≤ 400) :
    compReq (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w))
      (asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw) w hw)
        (slotOtccaQC ℓ Pt C encT w hw n)
        concreteCompMapCfmCode)
      (Comp.inlR _ _
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw))
          (reSampC (fsSampFn ℓ Pt w hw) c))) ≤ 2 ^ 14 := by
  rw [fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
  have hscR := (fsAdvSampCode_R ℓ Pt C encT (SlotG Pt ℓ)
    (J := slotOtccaTargetIfaceR ℓ Pt w hw) (C_R := 7) hw (by decide) rfl).req_le
  have hsc : ∀ s, (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ)
      (J := slotOtccaTargetIfaceR ℓ Pt w hw) w hw).rS s ≤ 5 := fun s => by have := hscR s; omega
  have hqc : ∀ g, (slotOtccaQC ℓ Pt C encT w hw n).rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _)
    · change 1 ≤ 5; omega
    · exact nomatch hs
    · change 1 ≤ 5; omega
    · change 1 ≤ 5; omega
  refine (compReq_asm_le_cDepth (fsEMF0 ℓ Pt C encT w) (fsEMF0_extR ℓ Pt C encT w hw64)
    _ _ hsc hqc _).trans ?_
  rw [cDepth_inlR, cDepth_liftC_reSampC]
  have hl := cDepth_liftC_le (slotOtccaTargetIface ℓ Pt)
    (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (fsTbl_postE_eDepth_le C encT _) c
  omega

private theorem prgRed_phase_req_of_fin {ℓ w n q m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w) (hw64 : 64 ≤ w)
    (fin : Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hQ : mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.Q = (fsaeadRatchetCodec ℓ Pt).Q)
    (hR : mapTy (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.R = (fsaeadRatchetCodec ℓ Pt).R)
    (hfinD : cDepth fin ≤ 20) (hfinB : cBranches fin ≤ 2) :
    let P₀ := CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps m
    let R₀ : TwoStageCostedReduction _ _ _ CryptoGames.FSAEAD.Costed.ratchetCodec
      (.prod (CryptoGames.FSAEAD.Costed.bt .ss) (CryptoGames.FSAEAD.Costed.bt .rs))
      .unit .bool .unit .unit .bool :=
      { σ := CryptoGames.FSAEAD.Thm5.Costed.stTy
        π := .unit
        init := P₀.init
        handlePre := P₀.handlePre
        chDone := P₀.chDone
        resume := P₀.resume
        handlePost := P₀.handlePost
        finish := fin }
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw) (fsCoinQC ℓ Pt C encT w hw n)
      concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧
    compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧
    compReq E EC RL.finish ≤ 2 ^ 14 := by
  let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
  have hM : ∀ {Γ t} (c : Comp _ _ Γ t),
      cDepth (compilePureComp M c) ≤ 2 * cDepth c + 35 * cBranches c :=
    cDepth_compilePureComp_le_branches M (hybOpMacro_eDepth_le C encT idOf)
      (prgSampMacro_cDepth_le C encT idOf) (fun g => nomatch g)
  let I₀' := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (.base .ad)) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  obtain ⟨hdP, hbP, hdR, hbR⟩ := hybSub_depth_branches (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
    maxForwardJumps (fsQ q) (m / 2) 0 (isLookaheadHop m)
    (fun {Δ} ia =>
      Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.PrgRedZeroIface' C ℓ encT)
        (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
    none none
    (fun {Δ} ia => ⟨show eDepth ia + 1 ≤ eDepth ia + 5 by omega, le_rfl⟩)
    trivial trivial
  intro P₀ R₀ RL E EC
  refine ⟨compReq_coin_le_2pow14 C encT hw hw64 _ ((hM _).trans ?_),
    compReq_coin_le_2pow14 C encT hw hw64 _
      ((cDepth_castHandlePre hQ hR _).trans_le ((hM _).trans ?_)),
    compReq_coin_le_2pow14 C encT hw hw64 _ ((hM _).trans ?_),
    compReq_coin_le_2pow14 C encT hw hw64 _
      ((cDepth_castResume hR _).trans_le ((hM _).trans ?_)),
    compReq_coin_le_2pow14 C encT hw hw64 _
      ((cDepth_castHandle hQ hR _).trans_le ((hM _).trans ?_)),
    compReq_coin_le_2pow14 C encT hw hw64 _ ((hM _).trans (by dsimp only [R₀]; omega))⟩
  · dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
      CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
      Expr.v0, Expr.v1, cDepth, eDepth, cBranches, eBranches]; omega
  · exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hdP) (Nat.mul_le_mul_left 35 hbP))
      (by omega)
  · dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
      CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, cDepth, eDepth, cBranches, eBranches]; omega
  · exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hdR) (Nat.mul_le_mul_left 35 hbR))
      (by omega)
  · dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.prgRedZeroProg,
      CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC, Expr.v0, cDepth, eDepth, cBranches, eBranches]
    omega

private theorem multiRed_phase_req_of_fin {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w) (hw64 : 64 ≤ w)
    (la : Bool)
    (fin : Comp (Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
      (Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
      [CryptoGames.FSAEAD.Thm5.Costed.stTy, .bool, .unit] .bool)
    (hQ : mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.Q = (fsaeadRatchetCodec ℓ Pt).Q)
    (hR : mapTy (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      CryptoGames.FSAEAD.Costed.ratchetCodec.R = (fsaeadRatchetCodec ℓ Pt).R)
    (hfinD : cDepth fin ≤ 20) (hfinB : cBranches fin ≤ 2) :
    let P₀ := CryptoGames.FSAEAD.Thm5.Costed.multiRedProg
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1 (fsQ q) maxForwardJumps
      (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
    let R₀ : TwoStageCostedReduction _ _ _ CryptoGames.FSAEAD.Costed.ratchetCodec
      .unit .unit .bool .unit .unit .bool :=
      { σ := CryptoGames.FSAEAD.Thm5.Costed.stTy
        π := .unit
        init := P₀.init
        handlePre := P₀.handlePre
        chDone := P₀.chDone
        resume := P₀.resume
        handlePost := P₀.handlePost
        finish := fin }
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
          (multiMacroBundle (Pt := Pt) C ℓ encT idOf) R₀ hQ hR))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw) w hw)
      (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧
    compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧
    compReq E EC RL.finish ≤ 2 ^ 14 := by
  let M := multiMacroBundle (Pt := Pt) C ℓ encT idOf
  have hM : ∀ {Γ t} (c : Comp _ _ Γ t),
      cDepth (compilePureComp M c) ≤ 2 * cDepth c + 35 * cBranches c :=
    cDepth_compilePureComp_le_branches M (hybOpMacro_eDepth_le C encT idOf)
      (multiSampMacro_cDepth_le C encT idOf) (multiQueryMacro_cDepth_le C encT idOf)
  let I₀' := CryptoGames.OTCCA.Costed.otccaIface
    (S := Computational.Proofs.ReductionDsl.FsAtomicBounds.HSig' Pt ℓ)
    (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
    (lIdeal C clampedProtoSignalCodec ℓ encT) 1
  obtain ⟨hdP, hbP, hdR, hbR⟩ := hybSub_depth_branches (Pt := Pt) C ℓ encT idOf (I₀ := I₀')
    maxForwardJumps (fsQ q) (if la then fsQ q + (maxForwardJumps + 1) else fsQ q)
    (if la then fsQ q + (maxForwardJumps + 1) else fsQ q) la
    (fun {Δ} ia =>
      Comp.sample (O := Computational.Proofs.ReductionDsl.FsAtomicBounds.HybOps' C ℓ encT idOf)
        (I := Computational.Proofs.ReductionDsl.FsAtomicBounds.MultiRedIface' C ℓ encT)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
    (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialEncC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (some (CryptoGames.FSAEAD.Thm5.Costed.otSpecialDecC
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
    (fun {Δ} ia => ⟨show eDepth ia + 1 ≤ eDepth ia + 5 by omega, le_rfl⟩)
    (fun {Δ} x =>
      ⟨show max (eDepth x + 1) (max (1 + 1) (max 1 (max (1 + 1 + 1) (1 + 1)) + 1) + 1) + 1 ≤
          eDepth x + 10 by omega,
        show max (eBranches x) (max 1 (max 1 (max 1 1))) ≤ eBranches x by
          have := eBranches_pos x; omega⟩)
    (fun {Δ} x => ⟨show eDepth x + 1 ≤ eDepth x + 10 by omega, le_rfl⟩)
  intro P₀ R₀ RL E EC
  refine ⟨compReq_slot_le_2pow14 C encT hw hw64 _ ((hM _).trans ?_),
    compReq_slot_le_2pow14 C encT hw hw64 _
      ((cDepth_castHandlePre hQ hR _).trans_le ((hM _).trans ?_)),
    compReq_slot_le_2pow14 C encT hw hw64 _ ((hM _).trans ?_),
    compReq_slot_le_2pow14 C encT hw hw64 _
      ((cDepth_castResume hR _).trans_le ((hM _).trans ?_)),
    compReq_slot_le_2pow14 C encT hw hw64 _
      ((cDepth_castHandle hQ hR _).trans_le ((hM _).trans ?_)),
    compReq_slot_le_2pow14 C encT hw hw64 _ ((hM _).trans (by dsimp only [R₀]; omega))⟩
  · dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
      CryptoGames.FSAEAD.Thm5.Costed.initHSE, CryptoGames.FSAEAD.Thm5.Costed.mkHS,
      Expr.v0, cDepth, eDepth, cBranches, eBranches]; omega
  · exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hdP) (Nat.mul_le_mul_left 35 hbP))
      (by omega)
  · dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
      CryptoGames.FSAEAD.Thm5.Costed.hybChDoneC, cDepth, eDepth, cBranches, eBranches]; omega
  · exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 2 hdR) (Nat.mul_le_mul_left 35 hbR))
      (by omega)
  · dsimp only [R₀, P₀, CryptoGames.FSAEAD.Thm5.Costed.multiRedProg,
      CryptoGames.FSAEAD.Thm5.Costed.hybHandlePostC, Expr.v0, cDepth, eDepth, cBranches, eBranches]
    omega

theorem prgRedZero_phase_costs {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsPrgRedZeroAtomic C ℓ encT idOf (fsQ q) m))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧
    RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧
    RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧
    RL.finish.cost ≤ 500 :=
  prgRed_phase_costs_of_fin C encT idOf hw hℓ hm _ rfl rfl rfl (by
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE, Expr.v0, Expr.v1, compCostBound, exprCostBound]
    omega)

theorem prgRedAuth_phase_costs {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (hm : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsPrgRedAuthAtomic C ℓ encT idOf (fsQ q) m))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧
    RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧
    RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧
    RL.finish.cost ≤ 500 :=
  prgRed_phase_costs_of_fin C encT idOf hw hℓ hm _ rfl rfl rfl (by
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, compCostBound, exprCostBound]
    omega)

theorem multiRed_phase_costs {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsMultiRedAtomic C ℓ encT idOf (fsQ q) la))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧
    RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧
    RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧
    RL.finish.cost ≤ 500 :=
  multiRed_phase_costs_of_fin C encT idOf hw hℓ la _ rfl rfl rfl (by
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC,
      CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
      CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.orE,
      CryptoGames.FSAEAD.Thm5.Costed.beqBoolE, Expr.v0, Expr.v1, compCostBound, exprCostBound]
    omega)

theorem multiRedAuth_phase_costs {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hℓ : ℓ < 10 ^ 6) (la : Bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsMultiRedAuthAtomic C ℓ encT idOf (fsQ q) la))
    RL.init.cost ≤ 5 * (500 + fsQ q) ∧
    RL.handlePre.cost ≤ 5 * (60000000 + 2000 * fsQ q) ∧
    RL.chDone.cost ≤ 50 ∧
    RL.resume.cost ≤ 5 * (20000 + 12000000 * fsQ q) ∧
    RL.handlePost.cost ≤ 100 ∧
    RL.finish.cost ≤ 500 :=
  multiRed_phase_costs_of_fin C encT idOf hw hℓ la _ rfl rfl rfl (by
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, compCostBound, exprCostBound]
    omega)

theorem prgRedZero_phase_req {ℓ w n q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hw64 : 64 ≤ w) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsPrgRedZeroAtomic C ℓ encT idOf (fsQ q) m))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw) (fsCoinQC ℓ Pt C encT w hw n)
      concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧
    compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧
    compReq E EC RL.finish ≤ 2 ^ 14 :=
  prgRed_phase_req_of_fin C encT idOf hw hw64 _ rfl rfl
    (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC,
          CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
          CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.orE,
          CryptoGames.FSAEAD.Thm5.Costed.beqBoolE, Expr.v0, Expr.v1, cDepth, eDepth]; omega)
    (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC,
          CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
          CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.orE,
          CryptoGames.FSAEAD.Thm5.Costed.beqBoolE, Expr.v0, Expr.v1, cBranches, eBranches]; omega)

theorem prgRedAuth_phase_req {ℓ w n q m : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hw64 : 64 ≤ w) :
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsPrgRedAuthAtomic C ℓ encT idOf (fsQ q) m))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC (fsCoinSampCode ℓ Pt C encT w hw) (fsCoinQC ℓ Pt C encT w hw n)
      concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧
    compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧
    compReq E EC RL.finish ≤ 2 ^ 14 :=
  prgRed_phase_req_of_fin C encT idOf hw hw64 _ rfl rfl
    (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, cDepth, eDepth]; omega)
    (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, cBranches, eBranches]; omega)

theorem multiRed_phase_req {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hw64 : 64 ≤ w) (la : Bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsMultiRedAtomic C ℓ encT idOf (fsQ q) la))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw) w hw)
      (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧
    compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧
    compReq E EC RL.finish ≤ 2 ^ 14 :=
  multiRed_phase_req_of_fin C encT idOf hw hw64 la _ rfl rfl
    (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC,
          CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
          CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.orE,
          CryptoGames.FSAEAD.Thm5.Costed.beqBoolE, Expr.v0, Expr.v1, cDepth, eDepth]; omega)
    (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishC,
          CryptoGames.FSAEAD.Thm5.Costed.hsLf, CryptoGames.FSAEAD.Thm5.Costed.hsB,
          CryptoGames.FSAEAD.Thm5.Costed.hsWin, CryptoGames.FSAEAD.Thm5.Costed.orE,
          CryptoGames.FSAEAD.Thm5.Costed.beqBoolE, Expr.v0, Expr.v1, cBranches, eBranches]; omega)

theorem multiRedAuth_phase_req {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (hw : 0 < w) (hw64 : 64 ≤ w) (la : Bool) :
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw) (fsMultiRedAuthAtomic C ℓ encT idOf (fsQ q) la))
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC := asmExtCodeC
      (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) (J := slotOtccaTargetIfaceR ℓ Pt w hw) w hw)
      (slotOtccaQC ℓ Pt C encT w hw n) concreteCompMapCfmCode
    compReq E EC RL.init ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePre ≤ 2 ^ 14 ∧
    compReq E EC RL.chDone ≤ 2 ^ 14 ∧
    compReq E EC RL.resume ≤ 2 ^ 14 ∧
    compReq E EC RL.handlePost ≤ 2 ^ 14 ∧
    compReq E EC RL.finish ≤ 2 ^ 14 :=
  multiRed_phase_req_of_fin C encT idOf hw hw64 la _ rfl rfl
    (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, cDepth, eDepth]; omega)
    (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.hybFinishAuthC, cBranches, eBranches]; omega)

/-! #### Width headroom & `XQ` / `compSz` site-weight bounds -/

theorem fits_of_le_queryHeadroom {ℓ w n qep q M : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hM : M ≤ 4 * n + 80 * ℓ + 2 ^ 24) :
    Fits w M ∧ Fits w (16 * w * (M + 1)) := by
  have hfit := sessQueryMaxSlot_fits_headroom hWin hℓ hW
  have hw64 : 64 ≤ w := hWin.1
  dsimp only [sessQueryMaxSlot] at hfit
  exact ⟨fits_mono hfit (by nlinarith), fits_mono hfit (by nlinarith)⟩

theorem fits_of_lt_2pow64 {w k : ℕ} (hWin : RAMWordWindow w) (hk : k < 2 ^ 64) :
    Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hWin.1)

theorem fsQ_lt_pow31 {q : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    fsQ q < 2 ^ 31 ∧ 25001 * fsQ q + 25005 < 2 ^ 47 := by
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  exact ⟨by omega, by omega⟩

private theorem sessOpTagBits_ptEnc_le : (sessOpTagBits .ptEnc).length ≤ 260 := by
  change (BitCodec.encode (3 : Nat)).length ≤ 260
  have := nat_encode_length_le_130 (k := 3) (by norm_num); omega

private theorem sessOpTagBits_hmac1_le :
    (sessOpTagBits (.sym (.hmacSha256Op 1))).length ≤ 400 := by
  change (BitCodec.encode (0 : Nat) ++ (BitCodec.encode (0 : Nat) ++ BitCodec.encode (1 : Nat))).length ≤ 400
  rw [List.length_append, List.length_append]
  have := nat_encode_length_le_130 (k := 0) (by norm_num)
  have := nat_encode_length_le_130 (k := 1) (by norm_num)
  omega

private theorem sessOpTagBits_sym_other_le (o : AtomicSymOp)
    (ho : ∀ w, o ≠ .hmacSha256Op w) :
    (sessOpTagBits (.sym o)).length ≤ 260 := by
  have heq : sessOpTagBits (.sym o) =
      BitCodec.encode (0 : Nat) ++ BitCodec.encode (SessionPrim.symOpList.idxOf o + 1) := by
    cases o with
    | hmacSha256Op w => exact (ho w rfl).elim
    | _ => rfl
  rw [heq, List.length_append]
  have hidx : SessionPrim.symOpList.idxOf o ≤ SessionPrim.symOpList.length :=
    List.idxOf_le_length
  have hlen : SessionPrim.symOpList.length = 10 := rfl
  have := nat_encode_length_le_130 (k := 0) (by norm_num)
  have := nat_encode_length_le_130 (k := SessionPrim.symOpList.idxOf o + 1) (by omega)
  omega

theorem fsCovPrimCode_ptEnc_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {pre : List Bool} (hpre : pre.length ≤ 1) (x : Pt) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inl .ptEncPk), rfl⟩).2.2.2 x ≤ 2 ^ 19 := by
  obtain ⟨kPt, hkPt, hPtLen⟩ := hPtF
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ht := prefixedFlatSer_time_le (w := w) regQ_ge13 (pre ++ sessOpTagBits .ptEnc)
    (sessDomTy ℓ Pt .ptEnc) rfl x
  have hfc : flatTimeConst (sessDomTy ℓ Pt .ptEnc) [] ≤ 100 :=
    (flatTimeConst_le_bound (sessDomTy ℓ Pt .ptEnc) []).trans (by
      dsimp only [sessDomTy, PtT, tyFlatConstBound, List.length_nil]; omega)
  have hbits : ((prefixedFlatSer (w := w) regQ_ge13 (pre ++ sessOpTagBits .ptEnc)
      (sessDomTy ℓ Pt .ptEnc) rfl).bits x).length ≤ 800 := by
    have hb_eq := sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre .ptEnc rfl x
    dsimp only [sessDomSer] at hb_eq
    rw [hb_eq]
    change (pre ++ (BitCodec.encode SessOp.ptEnc ++ BitCodec.encode x)).length ≤ 800
    rw [List.length_append, List.length_append, hPtLen x]
    have htag := sessOpTagBits_ptEnc_le
    dsimp only [sessOpTagBits] at htag
    omega
  omega

theorem fsCovPrimCode_hmac1_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × List (BitVec 8)) (hx : x.2.length ≤ 1) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr (.hmacSha256Op 1)), rfl⟩).2.2.2 x ≤ 2 ^ 19 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ht := prefixedFlatSer_time_le (w := w) regQ_ge13
    (pre ++ sessOpTagBits (.sym (.hmacSha256Op 1)))
    (sessDomTy ℓ Pt (.sym (.hmacSha256Op 1))) rfl x
  have hfc : flatTimeConst (sessDomTy ℓ Pt (.sym (.hmacSha256Op 1))) [] ≤ 200 :=
    (flatTimeConst_le_bound (sessDomTy ℓ Pt (.sym (.hmacSha256Op 1))) []).trans (by
      dsimp only [sessDomTy, AtomicSymOp.dom, BV256, B, tyFlatConstBound, List.length_nil]; omega)
  have hbits : ((prefixedFlatSer (w := w) regQ_ge13
      (pre ++ sessOpTagBits (.sym (.hmacSha256Op 1)))
      (sessDomTy ℓ Pt (.sym (.hmacSha256Op 1))) rfl).bits x).length ≤ 700 := by
    have hb_eq := sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre (.sym (.hmacSha256Op 1)) rfl x
    dsimp only [sessDomSer] at hb_eq
    rw [hb_eq]
    change (pre ++ (BitCodec.encode (SessOp.sym (.hmacSha256Op 1)) ++
      (BitCodec.encode x.1 ++ BitCodec.encode x.2))).length ≤ 700
    rw [List.length_append, List.length_append, List.length_append,
      bitvec_encode_length x.1, bytes_bv8_encode_length x.2]
    have htag := sessOpTagBits_hmac1_le
    dsimp only [sessOpTagBits] at htag
    omega
  omega

theorem fsCovPrimCode_deriveMsgKeys_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × BitVec 32 × Option (BitVec 256)) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .deriveMsgKeys), rfl⟩).2.2.2 x ≤ 2 ^ 19 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ht := prefixedFlatSer_time_le (w := w) regQ_ge13
    (pre ++ sessOpTagBits (.sym .deriveMsgKeys))
    (sessDomTy ℓ Pt (.sym .deriveMsgKeys)) rfl x
  have hfc : flatTimeConst (sessDomTy ℓ Pt (.sym .deriveMsgKeys)) [] ≤ 400 :=
    (flatTimeConst_le_bound (sessDomTy ℓ Pt (.sym .deriveMsgKeys)) []).trans (by
      dsimp only [sessDomTy, AtomicSymOp.dom, BV256, U32, tyFlatConstBound, List.length_nil]; omega)
  have hopt : (BitCodec.encode x.2.2).length ≤ 257 := by
    rcases x.2.2 with _ | sv
    · change ([false] : List Bool).length ≤ 257; simp only [List.length_singleton]; omega
    · change (true :: BitCodec.encode sv).length ≤ 257
      rw [List.length_cons, bitvec_encode_length sv]
  have hbits : ((prefixedFlatSer (w := w) regQ_ge13
      (pre ++ sessOpTagBits (.sym .deriveMsgKeys))
      (sessDomTy ℓ Pt (.sym .deriveMsgKeys)) rfl).bits x).length ≤ 850 := by
    have hb_eq := sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre (.sym .deriveMsgKeys) rfl x
    dsimp only [sessDomSer] at hb_eq
    rw [hb_eq]
    change (pre ++ (BitCodec.encode (SessOp.sym .deriveMsgKeys) ++
      (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)))).length ≤ 850
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      bitvec_encode_length x.1, bitvec_encode_length x.2.1]
    have htag := sessOpTagBits_sym_other_le .deriveMsgKeys (fun _ h => nomatch h)
    dsimp only [sessOpTagBits] at htag
    omega
  omega

theorem fsCovPrimCode_aes256CbcEnc_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × BitVec 128 × Plain ℓ) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .aes256CbcEnc), rfl⟩).2.2.2 x ≤ 2400 * ℓ + 2 ^ 23 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ht := prefixedFlatSer_time_le (w := w) regQ_ge13
    (pre ++ sessOpTagBits (.sym .aes256CbcEnc))
    (sessDomTy ℓ Pt (.sym .aes256CbcEnc)) rfl x
  have hfc : flatTimeConst (sessDomTy ℓ Pt (.sym .aes256CbcEnc)) [] ≤ 400 :=
    (flatTimeConst_le_bound (sessDomTy ℓ Pt (.sym .aes256CbcEnc)) []).trans (by
      dsimp only [sessDomTy, AtomicSymOp.dom, BV256, ReductionDsl.BV128, PlainT, tyFlatConstBound,
        List.length_nil]
      omega)
  have hbits : ((prefixedFlatSer (w := w) regQ_ge13
      (pre ++ sessOpTagBits (.sym .aes256CbcEnc))
      (sessDomTy ℓ Pt (.sym .aes256CbcEnc)) rfl).bits x).length ≤ 8 * ℓ + 700 := by
    have hb_eq := sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre (.sym .aes256CbcEnc) rfl x
    dsimp only [sessDomSer] at hb_eq
    rw [hb_eq]
    change (pre ++ (BitCodec.encode (SessOp.sym .aes256CbcEnc) ++
      (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)))).length ≤ _
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      bitvec_encode_length x.1, bitvec_encode_length x.2.1, plain_encode_length ℓ x.2.2]
    have htag := sessOpTagBits_sym_other_le .aes256CbcEnc (fun _ h => nomatch h)
    dsimp only [sessOpTagBits] at htag
    omega
  omega

theorem fsCovPrimCode_signalMsgEncode_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : (AtomicSymOp.dom ℓ Pt .signalMsgEncode).denote)
    (hct : 9 * x.2.1.length + 1 ≤ 24 * ℓ + 2 ^ 16)
    (hpq : x.2.2.1.length ≤ 96)
    (haddr : ∀ a ∈ x.2.2.2.1, a.length ≤ 128) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .signalMsgEncode), rfl⟩).2.2.2 x ≤ 4200 * ℓ + 2 ^ 24 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ht := prefixedFlatSer_time_le (w := w) regQ_ge13
    (pre ++ sessOpTagBits (.sym .signalMsgEncode))
    (sessDomTy ℓ Pt (.sym .signalMsgEncode)) rfl x
  have hfc : flatTimeConst (sessDomTy ℓ Pt (.sym .signalMsgEncode)) [] ≤ 1000 :=
    (flatTimeConst_le_bound (sessDomTy ℓ Pt (.sym .signalMsgEncode)) []).trans (by
      dsimp only [sessDomTy, AtomicSymOp.dom, ReductionDsl.U8, PK, U32, B, ReductionDsl.IdKey, BV256,
        ReductionDsl.signalHdrT, tyFlatConstBound, List.length_nil]
      omega)
  rcases x with ⟨⟨v, rk, c1, c2⟩, ct, pq, addrs, id1, id2, mk⟩
  dsimp only at hct hpq haddr
  have had_len : (BitCodec.encode addrs).length ≤ 1160 := by
    rcases addrs with _ | a
    · change ([false] : List Bool).length ≤ 1160; simp only [List.length_singleton]; omega
    · have ha := haddr a rfl
      change (true :: BitCodec.encode a).length ≤ 1160
      rw [List.length_cons, bytes_bv8_encode_length a]; omega
  have hrk : (BitCodec.encode rk).length = 256 :=
    Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length rk
  have hid1 : (BitCodec.encode id1.publicKey).length = 256 :=
    Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length id1.publicKey
  have hid2 : (BitCodec.encode id2.publicKey).length = 256 :=
    Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length id2.publicKey
  have hbits : ((prefixedFlatSer (w := w) regQ_ge13
      (pre ++ sessOpTagBits (.sym .signalMsgEncode))
      (sessDomTy ℓ Pt (.sym .signalMsgEncode)) rfl).bits
      ((v, (rk, (c1, c2))), (ct, (pq, (addrs, (id1, (id2, mk))))))).length ≤
        24 * ℓ + 2 ^ 16 + 4500 := by
    have hb_eq := sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre (.sym .signalMsgEncode) rfl
      ((v, (rk, (c1, c2))), (ct, (pq, (addrs, (id1, (id2, mk))))))
    dsimp only [sessDomSer] at hb_eq
    rw [hb_eq]
    have hv := bitvec_encode_length (v : BitVec 8)
    have hc1 := bitvec_encode_length (c1 : BitVec 32)
    have hc2 := bitvec_encode_length (c2 : BitVec 32)
    have hctl := bytes_bv8_encode_length (ct : List (BitVec 8))
    have hpql := bytes_bv8_encode_length (pq : List (BitVec 8))
    have hmkl := bitvec_encode_length (mk : BitVec 256)
    change (pre ++ (BitCodec.encode (SessOp.sym .signalMsgEncode) ++
      ((BitCodec.encode (v : BitVec 8) ++
          (BitCodec.encode rk ++ (BitCodec.encode (c1 : BitVec 32) ++ BitCodec.encode (c2 : BitVec 32)))) ++
        (BitCodec.encode (ct : List (BitVec 8)) ++
          (BitCodec.encode (pq : List (BitVec 8)) ++ (BitCodec.encode (addrs : Option (List (BitVec 8))) ++
            (BitCodec.encode id1.publicKey ++
              (BitCodec.encode id2.publicKey ++ BitCodec.encode (mk : BitVec 256))))))))).length ≤ _
    simp only [List.length_append]
    have htag := sessOpTagBits_sym_other_le .signalMsgEncode (fun _ h => nomatch h)
    dsimp only [sessOpTagBits] at htag
    dsimp only [AtomicSymOp.dom, B, Ty.denote] at had_len hct hpq
    omega
  omega

theorem fsCovPrimCode_signalMsgVerifyMac_le_tight {ℓ w n Lw La : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : (AtomicSymOp.dom ℓ Pt .signalMsgVerifyMac).denote)
    (hwl : x.1.length ≤ Lw) (hal : ∀ a ∈ x.2.1, a.length ≤ La) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .signalMsgVerifyMac), rfl⟩).2.2.2 x ≤ 880 * (Lw + La) + 2 ^ 20 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ht := prefixedFlatSer_time_le (w := w) regQ_ge13
    (pre ++ sessOpTagBits (.sym .signalMsgVerifyMac))
    (sessDomTy ℓ Pt (.sym .signalMsgVerifyMac)) rfl x
  have hfc : flatTimeConst (sessDomTy ℓ Pt (.sym .signalMsgVerifyMac)) [] ≤ 500 :=
    (flatTimeConst_le_bound (sessDomTy ℓ Pt (.sym .signalMsgVerifyMac)) []).trans (by
      dsimp only [sessDomTy, AtomicSymOp.dom, B, ReductionDsl.IdKey, BV256,
        tyFlatConstBound, List.length_nil]
      omega)
  rcases x with ⟨fw, addrs, id1, id2, mk⟩
  dsimp only at hwl hal
  have had_len : (BitCodec.encode addrs).length ≤ 9 * La + 2 := by
    rcases addrs with _ | a
    · change ([false] : List Bool).length ≤ 9 * La + 2; simp only [List.length_singleton]; omega
    · have ha := hal a rfl
      change (true :: BitCodec.encode a).length ≤ 9 * La + 2
      rw [List.length_cons, bytes_bv8_encode_length a]; omega
  have hid1 : (BitCodec.encode id1.publicKey).length = 256 :=
    Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length id1.publicKey
  have hid2 : (BitCodec.encode id2.publicKey).length = 256 :=
    Computational.Proofs.WordRAM.Compile.CompMFTable.encode_publicKey_length id2.publicKey
  have hbits : ((prefixedFlatSer (w := w) regQ_ge13
      (pre ++ sessOpTagBits (.sym .signalMsgVerifyMac))
      (sessDomTy ℓ Pt (.sym .signalMsgVerifyMac)) rfl).bits
      (fw, (addrs, (id1, (id2, mk))))).length ≤ 9 * (Lw + La) + 1100 := by
    have hb_eq := sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre (.sym .signalMsgVerifyMac) rfl
      (fw, (addrs, (id1, (id2, mk))))
    dsimp only [sessDomSer] at hb_eq
    rw [hb_eq]
    have hfwl := bytes_bv8_encode_length (fw : List (BitVec 8))
    have hmkl := bitvec_encode_length (mk : BitVec 256)
    change (pre ++ (BitCodec.encode (SessOp.sym .signalMsgVerifyMac) ++
      (BitCodec.encode (fw : List (BitVec 8)) ++
        (BitCodec.encode (addrs : Option (List (BitVec 8))) ++
          (BitCodec.encode id1.publicKey ++
            (BitCodec.encode id2.publicKey ++ BitCodec.encode (mk : BitVec 256))))))).length ≤ _
    simp only [List.length_append]
    have htag := sessOpTagBits_sym_other_le .signalMsgVerifyMac (fun _ h => nomatch h)
    dsimp only [sessOpTagBits] at htag
    dsimp only [AtomicSymOp.dom, B, Ty.denote] at had_len hwl
    omega
  omega

theorem fsCovPrimCode_signalMsgVerifyMac_le {ℓ w n Lw La : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : (AtomicSymOp.dom ℓ Pt .signalMsgVerifyMac).denote)
    (hwl : x.1.length ≤ Lw) (hal : ∀ a ∈ x.2.1, a.length ≤ La) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .signalMsgVerifyMac), rfl⟩).2.2.2 x ≤ 900 * (Lw + La) + 2 ^ 20 :=
  (fsCovPrimCode_signalMsgVerifyMac_le_tight hw hpre x hwl hal).trans (by omega)

theorem fsCovPrimCode_aes256CbcDec_le_tight {ℓ w n Lc : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × BitVec 128 × List (BitVec 8)) (hct : x.2.2.length ≤ Lc) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .aes256CbcDec), rfl⟩).2.2.2 x ≤ 880 * Lc + 700 * ℓ + 2 ^ 20 := by
  dsimp only [fsCovPrimCode, fsPrimAnsCap, sessDomSer]
  have ht := prefixedFlatSer_time_le (w := w) regQ_ge13
    (pre ++ sessOpTagBits (.sym .aes256CbcDec))
    (sessDomTy ℓ Pt (.sym .aes256CbcDec)) rfl x
  have hfc : flatTimeConst (sessDomTy ℓ Pt (.sym .aes256CbcDec)) [] ≤ 400 :=
    (flatTimeConst_le_bound (sessDomTy ℓ Pt (.sym .aes256CbcDec)) []).trans (by
      dsimp only [sessDomTy, AtomicSymOp.dom, BV256, ReductionDsl.BV128, B,
        tyFlatConstBound, List.length_nil]
      omega)
  have hbits : ((prefixedFlatSer (w := w) regQ_ge13
      (pre ++ sessOpTagBits (.sym .aes256CbcDec))
      (sessDomTy ℓ Pt (.sym .aes256CbcDec)) rfl).bits x).length ≤ 9 * Lc + 700 := by
    have hb_eq := sessDomSer_bits (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre (.sym .aes256CbcDec) rfl x
    dsimp only [sessDomSer] at hb_eq
    rw [hb_eq]
    change (pre ++ (BitCodec.encode (SessOp.sym .aes256CbcDec) ++
      (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ BitCodec.encode x.2.2)))).length ≤ _
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      bitvec_encode_length x.1, bitvec_encode_length x.2.1, bytes_bv8_encode_length x.2.2]
    have htag := sessOpTagBits_sym_other_le .aes256CbcDec (fun _ h => nomatch h)
    dsimp only [sessOpTagBits] at htag
    omega
  omega

theorem fsCovPrimCode_aes256CbcDec_le {ℓ w n Lc : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι' : Type} {T' : OracleSpec ι'}
    {pe : TEmbed (sessPrimSpec ℓ Pt) T'} (hw : 0 < w)
    {pre : List Bool} (hpre : pre.length ≤ 1)
    (x : BitVec 256 × BitVec 128 × List (BitVec 8)) (hct : x.2.2.length ≤ Lc) :
    (fsCovPrimCode (C := C) (encT := encT) (pe := pe) ℓ Pt w hw n pre
      ⟨.inr (.inr .aes256CbcDec), rfl⟩).2.2.2 x ≤ 900 * Lc + 700 * ℓ + 2 ^ 20 :=
  (fsCovPrimCode_aes256CbcDec_le_tight hw hpre x hct).trans (by omega)

theorem slotOtccaQC_enc_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (x : ((slotOtccaTargetIface ℓ Pt).dom .enc).denote)
    (hi : x.1.1 < 2 ^ 64)
    (had : (BitCodec.encode (fig8PubAdOfV x.1.2)).length ≤ sessSendMaxPub ℓ) :
    (slotOtccaQC ℓ Pt C encT w hw n).XQ (.inl (.inr (.inr .enc))) x ≤ 8000 * ℓ + 2 ^ 30 := by
  dsimp only [slotOtccaQC, fsSlotAnsCap, slotOtccaChalSer]
  have ht := prefixedFlatSer_time_le (w := w) regQ_ge13 ([true] ++ otccaChalPrefix .enc)
    (slotAdT.prod PlainT) rfl x
  have hfc : flatTimeConst (slotAdT (ℓ := ℓ) (Pt := Pt) |>.prod PlainT) [] ≤ 1000 :=
    (flatTimeConst_le_bound (slotAdT (ℓ := ℓ) (Pt := Pt) |>.prod PlainT) []).trans (by
      dsimp only [slotAdT, fig8PubAdT, ReductionDsl.fig8HdrT, PtT,
        ReductionDsl.lpubT, U32, B, BV256, PlainT, tyFlatConstBound, List.length_nil]
      omega)
  rcases x with ⟨⟨i, ad⟩, m⟩
  dsimp only at hi had
  have hbits : ((prefixedFlatSer (w := w) regQ_ge13 ([true] ++ otccaChalPrefix .enc)
      (slotAdT.prod PlainT) rfl).bits ((i, ad), m)).length ≤
      44 * ℓ + 2 ^ 20 + 2 ^ 18 := by
    have hb_eq := prefixedFlatSer_bits (w := w) regQ_ge13 ([true] ++ otccaChalPrefix .enc)
      (slotAdT.prod PlainT) rfl ((i, ad), m)
    rw [hb_eq]
    change ([true, false] ++
      (((slotAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (i, ad) ++ BitCodec.encode (m : Plain ℓ))).length ≤ _
    rw [bitCodec_slotAd _ (i, ad)]
    change ([true, false] ++ ((BitCodec.encode (i : ℕ) ++ BitCodec.encode (fig8PubAdOfV ad)) ++
      BitCodec.encode (m : Plain ℓ))).length ≤ _
    simp only [List.length_cons, List.length_nil, List.length_append, plain_encode_length ℓ m]
    have hni := nat_encode_length_le_130 hi
    dsimp only [sessSendMaxPub] at had
    omega
  omega

theorem slotOtccaQC_dec_le {ℓ w n Lad Lser : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (hw : 0 < w)
    (x : ((slotOtccaTargetIface ℓ Pt).dom .dec).denote)
    (hi : x.1.1 < 2 ^ 64)
    (had : (BitCodec.encode (fig8PubAdOfV x.1.2)).length ≤ Lad)
    (hser : x.2.1.1.length ≤ Lser) :
    (slotOtccaQC ℓ Pt C encT w hw n).XQ (.inl (.inr (.inr .dec))) x ≤
      100 * Lad + 900 * Lser + 1000 * ℓ + 2 ^ 22 := by
  dsimp only [slotOtccaQC, fsSlotAnsCap, slotOtccaChalSer]
  have ht := prefixedFlatSer_time_le (w := w) regQ_ge13 ([true] ++ otccaChalPrefix .dec)
    (slotAdT.prod wireSaltCtT) rfl x
  have hfc : flatTimeConst (slotAdT (ℓ := ℓ) (Pt := Pt) |>.prod wireSaltCtT) [] ≤ 1200 :=
    (flatTimeConst_le_bound (slotAdT (ℓ := ℓ) (Pt := Pt) |>.prod wireSaltCtT) []).trans (by
      dsimp only [slotAdT, fig8PubAdT, ReductionDsl.fig8HdrT, PtT,
        ReductionDsl.lpubT, U32, B, BV256, wireSaltCtT, U64, tyFlatConstBound, List.length_nil]
      omega)
  rcases x with ⟨⟨i, ad⟩, ⟨⟨ser, tag⟩, salt⟩⟩
  dsimp only at hi had hser
  have hbits : ((prefixedFlatSer (w := w) regQ_ge13 ([true] ++ otccaChalPrefix .dec)
      (slotAdT.prod wireSaltCtT) rfl).bits
      ((i, ad), ((ser, tag), salt))).length ≤ Lad + 9 * Lser + 500 := by
    have hb_eq := prefixedFlatSer_bits (w := w) regQ_ge13 ([true] ++ otccaChalPrefix .dec)
      (slotAdT.prod wireSaltCtT) rfl ((i, ad), ((ser, tag), salt))
    rw [hb_eq]
    have hserl := bytes_bv8_encode_length (ser : List (BitVec 8))
    have htagl := bitvec_encode_length (tag : BitVec 64)
    have hsaltl := bitvec_encode_length (salt : BitVec 256)
    change ([true, true] ++
      (((slotAdT (ℓ := ℓ) (Pt := Pt)).bitCodec _).encode (i, ad) ++
       ((BitCodec.encode (ser : List (BitVec 8)) ++ BitCodec.encode (tag : BitVec 64)) ++
         BitCodec.encode (salt : BitVec 256)))).length ≤ _
    rw [bitCodec_slotAd _ (i, ad)]
    change ([true, true] ++ ((BitCodec.encode (i : ℕ) ++ BitCodec.encode (fig8PubAdOfV ad)) ++
      ((BitCodec.encode (ser : List (BitVec 8)) ++ BitCodec.encode (tag : BitVec 64)) ++
        BitCodec.encode (salt : BitVec 256)))).length ≤ _
    simp only [List.length_cons, List.length_nil, List.length_append]
    have hni := nat_encode_length_le_130 hi
    omega
  omega

end HybridCostedShared


theorem compXBSum_le_dynX_of_fsOpB {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} (hw64 : 64 ≤ w)
    (A : AnsPred J) (hfin : GsuppFiniteAll J A)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicFsOps ℓ Pt C encT) J Γ t)
    (hOps : CompOps (fsOpB (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT)) cm) :
    CompXBSum A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC cm
      (dynX A (fsSiteD (w := w) EC) cm) := by
  obtain ⟨X, hX, hle⟩ := compXB_le_dynX_of_fsOpB hw64 A hfin EC cm hOps
  exact (CompXBSum.of_compXB hX).mono hle

end Computational.Proofs.WordRAM.Session.FsSim2Base
