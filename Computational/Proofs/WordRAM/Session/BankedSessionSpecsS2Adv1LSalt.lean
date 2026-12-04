/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.NativePhaseReloc  -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in dynFsLSaltRed_sessAdv1Spec_at
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec, sessAllPrimCap, sessPhaseTimeSlot, sessQueryMaxSaltPrf, sessQueryMaxSlot, sessSlotAnsCap, sessSlotQPred appear in exported lSaltRed theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynHop2CoinParamsTight, dynHop2PtPrfParamsTight appear in exported lSaltRed theorems
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported lSaltRed theorems
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in dynFsLSaltRed_sessAdv1Spec_at
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryPad
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.BankedSessionPhaseQ
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon
import Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore
import Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core
import Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsCodeDefs
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.FsIterSum
import Computational.Proofs.WordRAM.Session.FsLiftCost
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimLSaltInst
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSimSlotOps
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
import Computational.Proofs.WordRAM.Session.FsSimSlotStep
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Mathlib.Data.Nat.Log

/-!
# Unconditional `#22` Slice `s2` `lSaltRed` Banked Phase Spec (`BankedSessionSpecsS2Adv1LSalt`)

**Not trusted.** Discharges the `SessionRedsPhaseSpecs.lSaltRed` field (`BankedSessionSpecs.lean`)
for `(dynSessionRAMRedsTight …).fs.lSaltRed` with zero open obligations and zero `Fits w (qep + 1)`
hypothesis:

1. **`dynFsLSaltRed_sessAdv1Spec_at` & `dynFsLSaltRed_sessAdv1Spec`**: proves `SessAdv1Spec` on
   `SlotG Pt ℓ → SaltPrfG` at `sessPhaseTimeSlot` and `ratchetFsAdapterBudgetN (fsQ q) (qep + 1)`
   by transferring `lSalt_step_runtime` across `ElimDynTransfer*`, proving tight dynamic
   `CompXBSum` bounds (`XI ≤ fsSlotActualXI q`, `XS ≤ fsSlotActualXS ℓ n_red q`,
   `XF ≤ fsSlotActualXF`), and closing all 3 phases via
   `BankedSessionSpecsS2Adv1PhaseCore.dynFsSlot1_phases_closed`.
2. **Closed `0`-hypothesis Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20, qep = 105, q = 100`) &
   wide-word Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130, qep = 2 ^ 30 + 5, q = 2 ^ 30`, zero
   `ramWireMax`) witnesses** at both `BitVec 256` and ground `X25519Pt` (`realPEParams`, `x25519Dh`).

LEAVES: `#22` (`TCH-2` Session `s2` `lSaltRed`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.AEAD.Costed (lctTy saltWireOps saltWireSig slotAdTy wireTagTy)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (dummyKey)
open CryptoGames.Ratchet.LibsignalInst.Costed (chalOptTy chalPairTy eqChalSomeE eqSaltE lSaltDecC
  lSaltEncC lSaltRedProg orE saltOfE saltRedStTy)
open CryptoVerification.E2E (Bytes idsOf ratchetFsAdapterBudgetN)
open CryptoVerification.E2E.Abstract (instBitCodecX25519PtAbstract instInhabitedX25519PtAbstract
  saltPrfAnsBudget sessionWireMin)
open CryptoVerification.E2E.RAM (PtPrfG SaltPrfG SessPrimArgs SlotG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMInstr
  RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMSnapshot RAMWidthOK RAMWordWindow
  ShortAnsAt ansBudgetSum stepFuel)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (AtomicPureOp AtomicSort AtomicSymOp B BV256 Comp CostedReduction Env Expr Iface
  Ops PlainT Sig Ty U64 UniformSamplerTag Var atomicFsOps atomicPureOps atomicSig bits
  derivedMsgKeysT extractPtPrfBaseIface liftRen saltPrfTargetIface slotAdOfV slotAdT slotAdV
  slotOtccaCodec slotOtccaTargetIface toLEBytes wireSaltCtOfV wireSaltCtT wireSaltCtV
  wireSignalHdrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1LSalt

open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLSaltRedAtomic
  lSaltMacroBundle swBaseTy)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compWkTop1
  compilePureComp compilePureComp_queries_le compilePureExpr compilePureRed mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr
  clampedProtoSignalCodec eqSaltExpr exprWkTop1 idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym
  pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQTbl RestQ TEmbed guardQ
  inlRed liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_prod_len encode_sum_inl_len encode_sum_inr_len)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB_covers compMFTbl compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW gsupp numRegs opFitsK
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey
  lawful_saltPrfG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (encode_salt32OfV saltPrfCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec
  sessAdv1Spec_hQOutSem_of_qGame_le sessAllPrimCap sessPhaseTimeSlot sessQueryMaxSaltPrf
  sessQueryMaxSlot sessSlotAnsCap sessSlotQPred sessSlotQPred_encode_le
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_of_compXB noLIdsC_reSampC
  bits_div_256_of_fits_local bytesLen32_op_ok_local bytesTake32_op_ok_local
  bv256Lit0_op_ok_local slotLiftE_signalEncodeSerOnlyExpr_ok_local
  noLIdsE_liftStaticE noLIdsC_liftStaticC noLIdsE_renameM noLIdsC_renameM)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsLSaltRed_fsPreSmall
  fsLiftRest1_reSampR_small_and_ops fsPadSmallTag fsPadSmallTag_isLeft)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonSum_on
  saltPrfQC_canonOn stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore (
  dynFsSlot1_phases_closed fsSlotActualXF fsSlotActualXI fsSlotActualXS fsSlotTightDelta
  fsSlotTight_bank_and_fits fsSlot_wPrimExtra_sum_le mul_1536_wtStageExtra_le_saltPrfQC_XQ
  shortAnsAt_to_fsSaltPadA)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdOf
  dynExtOps dynInTy elimDynComp elimDynRed instDynComp instDynRed liftC_elimDynComp_queries_eq
  liftStaticC liftStaticE noLIdsC noLIdsE pureOpLiftFs ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFsLSaltRed dynFsLSaltRedExt
  dynFsLSaltRedExt_inst_fs dynFsLSaltRedR_ops fsLSaltRedAtomicExt lSaltMacroBundleExt)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynFsCompileCodeInst
  dynFsCompiledReds dynFsSlotCC)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (cDepth cDepth_inlR cDepth_renameM
  compFitsW_inlR_iff compFitsW_renameM_iff compNodes_inlR compNodes_renameM compQFit_inlR_iff
  compQFit_renameM_iff compReq_asm_le_cDepth cost_inlR eDepth eDepth_renameM exactX_inlR_eq
  exactX_renameM_eq gsupp_inlR_eq reSampC_elimDynComp reSampC_instDynComp reSampC_renameM
  reSampR_elimDynRed reSampR_instDynRed wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (PureOpEmb
  cDepth_liftC_elimDynComp_le compNodes_liftC_elimDynComp_le cost_liftC_elimDynComp_le maxLIdsC
  maxLIdsC_eq_zero_of_noLIds maxLIdsE maxLIdsE_eq_zero_of_noLIds pureOpEmbFs
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsOtherXMax fsPrimAnsCap fsSlotAnsCap saltPrfQC slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R fsAdvSampCode_ok35
  fsEMF fsEMF0 fsEMF0_opTableOKSize fsOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum compXBSum_sampleIdealBlocksC envRen
  fsEMF_eq_fsEMF0 sampleIdealBlocksC sampleIdealBlocksC_gsupp_len)
open Computational.Proofs.WordRAM.Session.FsLiftCost (lSaltRed_hcost)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (slotRTSer slotRTSer_bits_inl
  slotRTSer_bits_inr)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn saltPrfTargetIfaceR saltPrfWireSurjR
  slotOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (encode_vec8_length gsuppFiniteAll_of_padA
  inOK_of_len_le_slot nativeWire_decodeOut slotG_range_lawful)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (bindSumBound compXBSum_bind_of_finite)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsCovPrimAns fsSaltPadA fsSlotPadA
  padDomCodec padPairCodec slotG_sigma_split valFitsW_of_fsSaltPadA)
open Computational.Proofs.WordRAM.Session.FsSimLSaltInst (lSalt_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSimLWireBase (qFree_renameM_eq)
open Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps (slotLiftE_aeadKDecExpr_ok
  slotLiftE_aeadKEncExpr_ok slotLiftE_lHeaderExpr_ok slotLiftE_signalMsgEncode)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (ChalBound SlotAdBound SlotRespOK
  WireSaltCtBound encode_wireSaltCtOfV_len exactX_eq_dynX_direct fits_bytes_of_len fits_of_lt_2p64
  fits_opFitsK_of_headroom fsEMF_extR7 fsTbl_postE_nodes inlR_renameM sessOK_ite_max slotE
  slotE_opX_le slotLiftE slotQueryFit_dec_bound slotQueryFit_enc_bound slotSiteD valFitsW_bv256
  valFitsW_slotQenc valFitsW_u64)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (eqSaltExpr_ok idKeyLitExpr_ok
  liftC_renameM liftE_renameM qFree_idKeyLitExpr qFree_pkLitExpr qFree_saltOfSlotAdExpr
  sessOK_wk1 sessOK_wkTop1 slotLiftE_ite_eq slotLiftE_letE_eq slotLiftE_pair slotLiftE_renameM
  slotLiftE_ret_of_qFree wkTop1Ren)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (compNodes_liftC_le_tightCN exprNoOp
  srcExprN srcTightCN srcTightEN swOpB swOpMacro_exprNodes_le swOpMacro_tightEN_le swOpN tightCN
  tightCN_compilePureComp_le tightCN_reSampC tightCN_renameM tightEN tightENP)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (qFree_compile_eqChalSomeE
  slotCompileE slotLiftE_compile_eqChalSomeE_ok slotLiftE_inl_eq slotLiftE_inr_eq
  slotLiftE_or_sessOK slotLiftE_some slotLiftE_wkTop1)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessSendMaxSlot slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileExpr_fsEMF97_okT)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWire (RedGenOK1HTSum dynLSaltRed_genHTSum)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC)

/-! ## §1. Local Type Abbreviations, `pureOpEmbFs`, & `saltLiftE ↔ slotLiftE` `exactX` Transfer -/

section SaltSlotBridge

private abbrev saltStAT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod .bool (.opt (.prod slotAdT wireSaltCtT))

private abbrev saltReplyAT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum (.opt wireSaltCtT) (.opt PlainT)

private abbrev saltPadI (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :=
  fsPadIface ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)

private abbrev slotPadI (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :=
  fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)

private abbrev saltE (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (C : Crypto) (encT : Pt → PublicKey)
    (w : ℕ) :=
  fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)

private abbrev saltEC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n : ℕ) :
    ExtCodeC (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) :=
  asmExtCodeC (fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0)
    (saltPrfQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode

private theorem saltEC_sampX_eq {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (s x) :
    (saltEC ℓ Pt C encT w hw0 n).sampX s x = 6 :=
  congrArg (· + 6)
    (unifSampCodeR_XS (I := saltPadI ℓ Pt C encT w hw0) (atomicBaseRand ℓ Pt w hw0) rfl s x)

private abbrev slotEC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) (n : ℕ) :
    ExtCodeC (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) :=
  asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
    (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode

private abbrev saltLiftE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ t :=
  Comp.inlR _ _ (liftE (saltPrfTargetIfaceR ℓ Pt w hw0)
    (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _) e)

private abbrev saltLiftC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ t) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ t :=
  Comp.inlR _ _ (liftC (saltPrfTargetIfaceR ℓ Pt w hw0)
    (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG) (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _)
    (reSampC (fsSampFn ℓ Pt w hw0) c))

private theorem fsTblAdv_pure_none (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW) (p : AtomicPureOp) :
    (fsTblAdv ℓ Pt C encT W ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false :=
  rfl

private theorem inlR_renameM_symm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I' : Iface S T) (Rt : RestQ S T) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t) :
    Comp.inlR I' Rt (c.renameM ξ) = (Comp.inlR I' Rt c).renameM ξ :=
  (inlR_renameM I' Rt ξ c).symm

private theorem fsTblAdv_postE_renameM (ℓ : ℕ) (Pt : Type) [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW)
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTblAdv ℓ Pt C encT W o).isSome = true)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (((fsTblAdv ℓ Pt C encT W o).get h).postE Γ).renameM (liftRen (liftRen ξ)) =
      ((fsTblAdv ℓ Pt C encT W o).get h).postE Δ := by
  rcases o with _ | o₂
  · exact Bool.noConfusion h
  · rcases o₂ with ⟨⟩ | sop
    · rfl
    · cases sop <;> rfl

private theorem fsLiftC_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIfaceR ℓ Pt w hw0) Γ t) :
    liftC (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _) (c.renameM ξ) =
    (liftC (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _) c).renameM ξ :=
  liftC_renameM _ _ _ _ (fsTblAdv_postE_renameM ℓ Pt C encT SaltPrfG) ξ c

private theorem slotNatFit60_to_natFieldsFit {ℓ w : ℕ} {Pt : Type}
    (hw64 : 64 ≤ w) (t : (SlotG Pt ℓ).Domain)
    (h60 : BankedSessionSpecs.slotNatFit60 t) :
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t := by
  have hw60 : 2 ^ 60 < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le (by decide : 60 < 64) hw64)
  rcases t with ⟨⟨i, ⟨ep, T?⟩, pn, pq, salt, addrs⟩, m⟩ | ⟨⟨i, ⟨ep, T?⟩, pn, pq, salt, addrs⟩, c⟩
  · dsimp only [BankedSessionSpecs.slotNatFit60] at h60
    refine ⟨⟨lt_trans h60.1 hw60, ⟨lt_trans h60.2 hw60, ?_⟩,
      trivial, trivial, trivial, ?_⟩, trivial⟩
    · cases T? <;> trivial
    · cases addrs <;> trivial
  · dsimp only [BankedSessionSpecs.slotNatFit60] at h60
    refine ⟨⟨lt_trans h60.1 hw60, ⟨lt_trans h60.2 hw60, ?_⟩,
      trivial, trivial, trivial, ?_⟩, ⟨trivial, trivial⟩, trivial⟩
    · cases T? <;> trivial
    · cases addrs <;> trivial

private theorem costedRed_heq_parts {S : Sig} {O : Ops S} {ι₁ ι₂ : Type}
    {T : OracleSpec ι₁} {I : Iface S T} {G : OracleSpec ι₂} {gc : ReductionDsl.GameCodec S G}
    {rIn rOut aIn aOut : Ty S}
    {R₁ R₂ : CostedReduction O I G gc rIn rOut aIn aOut} (h : R₁ = R₂) :
    HEq R₁.init R₂.init ∧ HEq R₁.handle R₂.handle ∧ HEq R₁.finish R₂.finish := by
  subst h; exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

private theorem queries_inlR_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I : Iface S T) (r : RestQ S T) (wt : (Iface.addRest I r).Tag → ℕ) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      (Comp.inlR I r c).queries wt (fun _ => 0) =
        c.queries (fun g => wt (.inl g)) (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
    simp only [Comp.inlR, Comp.queries, queries_inlR_zero I r wt c, queries_inlR_zero I r wt k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
    simp only [Comp.inlR, Comp.queries, queries_inlR_zero I r wt c, queries_inlR_zero I r wt d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
    simp only [Comp.inlR, Comp.queries, queries_inlR_zero I r wt b]

private theorem queries_renameM_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wt : I.Tag → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      (c.renameM ξ).queries wt (fun _ => 0) = c.queries wt (fun _ => 0)
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .bind c k => by
    simp only [Comp.renameM, Comp.queries, queries_renameM_zero wt ξ c,
      queries_renameM_zero wt (liftRen ξ) k]
  | _, _, _, ξ, .ite _ c d => by
    simp only [Comp.renameM, Comp.queries, queries_renameM_zero wt ξ c,
      queries_renameM_zero wt ξ d]
  | _, _, _, ξ, .caseOpt _ c d => by
    simp only [Comp.renameM, Comp.queries, queries_renameM_zero wt ξ c,
      queries_renameM_zero wt (liftRen ξ) d]
  | _, _, _, ξ, .caseSum _ c d => by
    simp only [Comp.renameM, Comp.queries, queries_renameM_zero wt (liftRen ξ) c,
      queries_renameM_zero wt (liftRen ξ) d]
  | _, _, _, ξ, .iter _ _ b | _, _, _, ξ, .findM _ _ b | _, _, _, ξ, .anyM _ _ b
  | _, _, _, ξ, .mapM _ _ b | _, _, _, ξ, .consumeFirstM _ _ b _ => by
    simp only [Comp.renameM, Comp.queries, queries_renameM_zero wt (liftRen ξ) b]
  | _, _, _, ξ, .foldM _ _ _ b => by
    simp only [Comp.renameM, Comp.queries, queries_renameM_zero wt (liftRen (liftRen ξ)) b]

private theorem guardQ_queries_le {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S T}
    (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (c : Comp O I Γ t) (wt : I.Tag → ℕ) :
    (guardQ tbl e c).queries wt (fun _ => 0) ≤ c.queries wt (fun _ => 0) := by
  unfold guardQ
  split <;> [exact Nat.zero_le _; exact le_rfl]

private theorem liftE_queries_game_zero {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      (liftE I Emb tbl (noStbl I) e).queries
        (fun g : (withOpQ I Emb tbl (noStbl I)).Tag => match g with | .inr (.inr _) => 1 | _ => 0)
        (fun _ => 0) = 0
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .op o a => by
    dsimp only [liftE]
    split
    · simp only [Comp.queries, liftE_queries_game_zero I Emb tbl a]
    · exact Nat.eq_zero_of_le_zero ((guardQ_queries_le tbl _ _ _).trans
        (by simp only [Comp.queries, liftE_queries_game_zero I Emb tbl a]; omega))
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    Nat.eq_zero_of_le_zero ((guardQ_queries_le tbl _ _ _).trans
      (by simp only [Comp.queries, liftE_queries_game_zero I Emb tbl a]; omega))
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b =>
    Nat.eq_zero_of_le_zero ((guardQ_queries_le tbl _ _ _).trans
      (by simp only [Comp.queries, Comp.wk1, queries_renameM_zero,
            liftE_queries_game_zero I Emb tbl a, liftE_queries_game_zero I Emb tbl b]; omega))
  | _, _, .letE a b =>
    Nat.eq_zero_of_le_zero ((guardQ_queries_le tbl _ _ _).trans
      (by simp only [Comp.queries, liftE_queries_game_zero I Emb tbl a,
            liftE_queries_game_zero I Emb tbl b]; omega))
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    Nat.eq_zero_of_le_zero ((guardQ_queries_le tbl _ _ _).trans
      (by simp only [Comp.queries, Comp.wk1, Comp.wk2, queries_renameM_zero,
            liftE_queries_game_zero I Emb tbl c, liftE_queries_game_zero I Emb tbl a,
            liftE_queries_game_zero I Emb tbl b]; omega))
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
    Nat.eq_zero_of_le_zero ((guardQ_queries_le tbl _ _ _).trans
      (by simp only [Comp.queries, queries_renameM_zero,
            liftE_queries_game_zero I Emb tbl l, liftE_queries_game_zero I Emb tbl p]; omega))
  | _, _, .foldrB _ l z f =>
    Nat.eq_zero_of_le_zero ((guardQ_queries_le tbl _ _ _).trans
      (by simp only [Comp.queries, Comp.wk2, queries_renameM_zero,
            liftE_queries_game_zero I Emb tbl l, liftE_queries_game_zero I Emb tbl z,
            liftE_queries_game_zero I Emb tbl f]; omega))

set_option linter.unusedSimpArgs false in
private theorem liftC_queries_game_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      (liftC I Emb tbl (noStbl I) c).queries
        (fun g : (withOpQ I Emb tbl (noStbl I)).Tag => match g with | .inr (.inr _) => 1 | _ => 0)
        (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0)
  | _, _, .ret e => liftE_queries_game_zero I Emb tbl e
  | _, _, .sample s e => by
    have hnone : (noStbl (T' := T') I s).isSome = false := rfl
    dsimp only [liftC]
    simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, Comp.queries]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries,
        liftE_queries_game_zero I Emb tbl e]
  | _, _, .query _ e => by
    dsimp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, Comp.queries]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries,
        liftE_queries_game_zero I Emb tbl e, Nat.zero_add]
  | _, _, .bind c k => by
    simp only [liftC, Comp.queries, liftC_queries_game_eq I Emb tbl c,
      liftC_queries_game_eq I Emb tbl k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
    dsimp only [liftC]
    by_cases hq : qFree tbl b = true
    · simp only [hq, ↓reduceIte, Comp.queries, liftC_queries_game_eq I Emb tbl c,
        liftC_queries_game_eq I Emb tbl d]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1,
        queries_renameM_zero, liftE_queries_game_zero I Emb tbl b,
        liftC_queries_game_eq I Emb tbl c, liftC_queries_game_eq I Emb tbl d, Nat.zero_add]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
    dsimp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, Comp.queries, liftC_queries_game_eq I Emb tbl b]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries,
        queries_renameM_zero, liftE_queries_game_zero I Emb tbl e,
        liftC_queries_game_eq I Emb tbl b, Nat.zero_add]
  | _, _, .consumeFirstM _ l p mk => by
    dsimp only [liftC]
    by_cases hq : (qFree tbl l && qFree tbl mk) = true
    · simp only [hq, ↓reduceIte, Comp.queries, liftC_queries_game_eq I Emb tbl p]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, queries_renameM_zero,
        liftE_queries_game_zero I Emb tbl l, liftE_queries_game_zero I Emb tbl mk,
        liftC_queries_game_eq I Emb tbl p, Nat.zero_add, Nat.add_zero, Nat.mul_zero]
  | _, _, .foldM _ l z f => by
    dsimp only [liftC]
    by_cases hq : (qFree tbl l && qFree tbl z) = true
    · simp only [hq, ↓reduceIte, Comp.queries, liftC_queries_game_eq I Emb tbl f]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1,
        queries_renameM_zero, liftE_queries_game_zero I Emb tbl l,
        liftE_queries_game_zero I Emb tbl z,
        liftC_queries_game_eq I Emb tbl f, Nat.zero_add]

private def exprNonPureOps {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (atomicFsOps ℓ Pt C encT) Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op (Sum.inl _) a => exprNonPureOps a
  | _, _, .op (Sum.inr _) a => exprNonPureOps a + 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprNonPureOps a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b => exprNonPureOps a + exprNonPureOps b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      exprNonPureOps c + max (exprNonPureOps a) (exprNonPureOps b)
  | _, _, .tset c a b => exprNonPureOps c + exprNonPureOps a + exprNonPureOps b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      exprNonPureOps l + K * exprNonPureOps p
  | _, _, .foldrB K l z f => exprNonPureOps l + exprNonPureOps z + K * exprNonPureOps f

private def compNonPureOps {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (atomicFsOps ℓ Pt C encT) I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprNonPureOps e
  | _, _, .bind c k => compNonPureOps c + compNonPureOps k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprNonPureOps b + max (compNonPureOps c) (compNonPureOps d)
  | _, _, .iter K e b | _, _, .findM K e b | _, _, .anyM K e b | _, _, .mapM K e b =>
      exprNonPureOps e + K * compNonPureOps b
  | _, _, .consumeFirstM K l p mk =>
      exprNonPureOps l + K * compNonPureOps p + K * exprNonPureOps mk
  | _, _, .foldM K l z f => exprNonPureOps l + exprNonPureOps z + K * compNonPureOps f

set_option linter.unusedSimpArgs false in
private theorem liftE_queries_prim_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ιW : Type} {T : OracleSpec ι} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + W))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      (liftE I Emb (fsTblAdv ℓ Pt C encT W) (noStbl I) e).queries
        (fun g : (withOpQ I Emb (fsTblAdv ℓ Pt C encT W) (noStbl I)).Tag =>
          match g with | .inl _ => 1 | _ => 0)
        (fun _ => 0) ≤ exprNonPureOps e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
    dsimp only [liftE, exprNonPureOps, Comp.queries]; exact le_rfl
  | _, _, .op (Sum.inl o) a => by
    dsimp only [liftE]
    have hnone : (fsTblAdv ℓ Pt C encT W (Sum.inl o)).isSome = false := rfl
    simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
    exact (guardQ_queries_le _ _ _ _).trans
      (by simp only [Comp.queries, exprNonPureOps]; exact liftE_queries_prim_le W I Emb a)
  | _, _, .op (Sum.inr o) a => by
    dsimp only [liftE, exprNonPureOps]
    split
    · simp only [Comp.queries]; have := liftE_queries_prim_le W I Emb a; omega
    · exact (guardQ_queries_le _ _ _ _).trans
        (by simp only [Comp.queries]; have := liftE_queries_prim_le W I Emb a; omega)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    (guardQ_queries_le _ _ _ _).trans
      (by simp only [Comp.queries, exprNonPureOps]; exact liftE_queries_prim_le W I Emb a)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b =>
    (guardQ_queries_le _ _ _ _).trans
      (by simp only [Comp.queries, Comp.wk1, queries_renameM_zero, exprNonPureOps]
          have := liftE_queries_prim_le W I Emb a; have := liftE_queries_prim_le W I Emb b; omega)
  | _, _, .letE a b =>
    (guardQ_queries_le _ _ _ _).trans
      (by simp only [Comp.queries, exprNonPureOps]
          have := liftE_queries_prim_le W I Emb a; have := liftE_queries_prim_le W I Emb b; omega)
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
    (guardQ_queries_le _ _ _ _).trans
      (by simp only [Comp.queries, Comp.wk1, queries_renameM_zero, exprNonPureOps]
          have := liftE_queries_prim_le W I Emb c; have := liftE_queries_prim_le W I Emb a
          have := liftE_queries_prim_le W I Emb b; omega)
  | _, _, .tset c a b =>
    (guardQ_queries_le _ _ _ _).trans
      (by simp only [Comp.queries, Comp.wk1, Comp.wk2, queries_renameM_zero, exprNonPureOps]
          have := liftE_queries_prim_le W I Emb c; have := liftE_queries_prim_le W I Emb a
          have := liftE_queries_prim_le W I Emb b; omega)
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    (guardQ_queries_le _ _ _ _).trans
      (by simp only [Comp.queries, queries_renameM_zero, exprNonPureOps]
          exact Nat.add_le_add (liftE_queries_prim_le W I Emb l)
            (Nat.mul_le_mul_left K (liftE_queries_prim_le W I Emb p)))
  | _, _, .foldrB K l z f =>
    (guardQ_queries_le _ _ _ _).trans
      (by simp only [Comp.queries, Comp.wk2, queries_renameM_zero, exprNonPureOps]
          have hl := liftE_queries_prim_le W I Emb l
          have hz := liftE_queries_prim_le W I Emb z
          have hf := Nat.mul_le_mul_left K (liftE_queries_prim_le W I Emb f)
          omega)

set_option linter.unusedSimpArgs false in
private theorem liftC_queries_prim_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι ιW : Type} {T : OracleSpec ι} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T (unifSpec + (sessPrimSpec ℓ Pt + W))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) I Γ t),
      (liftC I Emb (fsTblAdv ℓ Pt C encT W) (noStbl I) c).queries
        (fun g : (withOpQ I Emb (fsTblAdv ℓ Pt C encT W) (noStbl I)).Tag =>
          match g with | .inl _ => 1 | _ => 0)
        (fun _ => 0) ≤ compNonPureOps c
  | _, _, .ret e => liftE_queries_prim_le W I Emb e
  | _, _, .sample s e => by
    have hnone : (noStbl (T' := unifSpec + (sessPrimSpec ℓ Pt + W)) I s).isSome = false := rfl
    dsimp only [liftC, compNonPureOps]
    simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
    by_cases hq : qFree (fsTblAdv ℓ Pt C encT W) e = true
    · simp only [hq, ↓reduceIte, Comp.queries]; exact Nat.zero_le _
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Nat.add_zero]
      exact liftE_queries_prim_le W I Emb e
  | _, _, .query _ e => by
    dsimp only [liftC, compNonPureOps]
    by_cases hq : qFree (fsTblAdv ℓ Pt C encT W) e = true
    · simp only [hq, ↓reduceIte, Comp.queries]; exact Nat.zero_le _
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Nat.add_zero]
      exact liftE_queries_prim_le W I Emb e
  | _, _, .bind c k => by
    simp only [liftC, Comp.queries, compNonPureOps]
    exact Nat.add_le_add (liftC_queries_prim_le W I Emb c) (liftC_queries_prim_le W I Emb k)
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
    dsimp only [liftC, compNonPureOps]
    have hb := liftE_queries_prim_le W I Emb b
    have hc := liftC_queries_prim_le W I Emb c
    have hd := liftC_queries_prim_le W I Emb d
    by_cases hq : qFree (fsTblAdv ℓ Pt C encT W) b = true <;>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1,
        queries_renameM_zero] <;> omega
  | _, _, .iter K e b | _, _, .findM K e b | _, _, .anyM K e b | _, _, .mapM K e b => by
    dsimp only [liftC, compNonPureOps]
    have he := liftE_queries_prim_le W I Emb e
    have hb := Nat.mul_le_mul_left K (liftC_queries_prim_le W I Emb b)
    by_cases hq : qFree (fsTblAdv ℓ Pt C encT W) e = true <;>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries,
        queries_renameM_zero] <;> omega
  | _, _, .consumeFirstM K l p mk => by
    dsimp only [liftC, compNonPureOps]
    have hl := liftE_queries_prim_le W I Emb l
    have hp := Nat.mul_le_mul_left K (liftC_queries_prim_le W I Emb p)
    have hmk := Nat.mul_le_mul_left K (liftE_queries_prim_le W I Emb mk)
    by_cases hq : (qFree (fsTblAdv ℓ Pt C encT W) l && qFree (fsTblAdv ℓ Pt C encT W) mk) = true <;>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, queries_renameM_zero,
        Nat.zero_add, Nat.add_zero] <;> omega
  | _, _, .foldM K l z f => by
    dsimp only [liftC, compNonPureOps]
    have hl := liftE_queries_prim_le W I Emb l
    have hz := liftE_queries_prim_le W I Emb z
    have hf := Nat.mul_le_mul_left K (liftC_queries_prim_le W I Emb f)
    by_cases hq : (qFree (fsTblAdv ℓ Pt C encT W) l && qFree (fsTblAdv ℓ Pt C encT W) z) = true <;>
      simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1,
        queries_renameM_zero] <;> omega

private theorem saltPadA_gsuppFinite {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (hPtL : LawfulBitCodec Pt) (C : Crypto) (encT : Pt → PublicKey) :
    GsuppFiniteAll (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) :=
  gsuppFiniteAll_of_padA hPtL (fun _ _ _ h => h)
    (fun _ => ⟨saltPrfCod_adm, 2048, fun _ _ h => h⟩)
    (fun _ _ _ h => h)

private theorem gsupp_ret_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (ρ : Env Γ) :
    gsupp I A (wireEval (.ret (O := O) (I := I) e) ρ) = {e.eval ρ} :=
  Set.ext fun _ => by simp [wireEval, gsupp]

private theorem gsupp_bind_eq {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {α β : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α)
    (f : α → OracleComp (unifSpec + wireSpec I) β) :
    gsupp I A (oa >>= f) = {y | ∃ x ∈ gsupp I A oa, y ∈ gsupp I A (f x)} := by
  refine Set.ext fun y => ⟨fun hy => mem_gsupp_bind hy, ?_⟩
  rintro ⟨x, hx, hy⟩
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM,
    mem_support_bind_iff] at hx hy ⊢
  exact ⟨some x, hx, hy⟩

private theorem gsupp_wireEval_query_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (g : I.Tag) {Γ : List (Ty S)}
    (e : Expr O Γ (I.dom g)) (ρ : Env Γ) :
    gsupp I A (wireEval (.query (O := O) (I := I) g e) ρ) = {y | A g (e.eval ρ) y} :=
  Set.Subset.antisymm (gsupp_query_inr_subset A g (e.eval ρ))
    (fun y hy => mem_gsupp_query A g (e.eval ρ) y hy)

private theorem ret_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (ρ : Env Γ) :
    gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
        (wireEval (.ret e) ρ) =
      gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (wireEval (.ret e) ρ) ∧
    exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) (.ret e) ρ =
      exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n) (.ret e) ρ :=
  ⟨(gsupp_ret_eq _ e ρ).trans (gsupp_ret_eq _ e ρ).symm, rfl⟩

private theorem bind_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {cS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ a}
    {cL : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ a}
    {kS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) (a :: Γ) b}
    {kL : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) (a :: Γ) b}
    {ρ : Env Γ}
    (hc : gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n) (wireEval cS ρ) =
        gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n) (wireEval cL ρ) ∧
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (saltEC ℓ Pt C encT w hw0 n) cS ρ =
        exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (slotEC ℓ Pt C encT w hw0 n) cL ρ)
    (hk : ∀ x : a.denote,
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
          (wireEval kS (.cons x ρ)) =
        gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
          (wireEval kL (.cons x ρ)) ∧
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (saltEC ℓ Pt C encT w hw0 n) kS (.cons x ρ) =
        exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (slotEC ℓ Pt C encT w hw0 n) kL (.cons x ρ)) :
    gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
        (wireEval (.bind cS kS) ρ) =
      gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (wireEval (.bind cL kL) ρ) ∧
    exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) (.bind cS kS) ρ =
      exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n) (.bind cL kL) ρ := by
  refine ⟨?_, ?_⟩
  · dsimp only [wireEval]
    rw [gsupp_bind_eq, gsupp_bind_eq, hc.1]
    exact Set.ext fun _ => exists_congr fun x => and_congr_right fun _ => by rw [(hk x).1]
  · dsimp only [exactX]
    refine congrArg₂ Nat.add hc.2 (congrArg sSup (Set.ext fun m => ?_))
    simp only [Set.mem_image, hc.1]
    exact exists_congr fun x => and_congr_right fun _ => by rw [(hk x).2]

private theorem inlR_renameM_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Δ Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Δ u → Var Γ u)
    (cS : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
        (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _)) Δ t)
    (cL : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)) Δ t)
    {ρ₀ : Env Δ} {ρ : Env Γ}
    (hξ : ∀ ⦃u⦄ (v : Var Δ u), ρ.get (ξ v) = ρ₀.get v)
    (hc : gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
          (wireEval (Comp.inlR _ _ cS) ρ₀) =
        gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
          (wireEval (Comp.inlR _ _ cL) ρ₀) ∧
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (saltEC ℓ Pt C encT w hw0 n) (Comp.inlR _ _ cS) ρ₀ =
        exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (slotEC ℓ Pt C encT w hw0 n) (Comp.inlR _ _ cL) ρ₀) :
    gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
        (wireEval (Comp.inlR _ _ (cS.renameM ξ)) ρ) =
      gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (wireEval (Comp.inlR _ _ (cL.renameM ξ)) ρ) ∧
    exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) (Comp.inlR _ _ (cS.renameM ξ)) ρ =
      exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n) (Comp.inlR _ _ (cL.renameM ξ)) ρ := by
  rw [inlR_renameM_symm, inlR_renameM_symm,
    wireEval_renameM_eq ξ _ hξ, wireEval_renameM_eq ξ _ hξ,
    exactX_renameM_eq _ _ _ ξ _ hξ, exactX_renameM_eq _ _ _ ξ _ hξ]
  exact hc

/-- Expr-only loop-query absence predicate (`true` on every expression in `lSaltRed`). -/
private def noLoopQE {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Expr (atomicFsOps ℓ Pt C encT) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a | _, _, .op _ a => noLoopQE C encT a
  | _, _, .letE a b | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .tget a b => noLoopQE C encT a && noLoopQE C encT b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      noLoopQE C encT c && noLoopQE C encT a && noLoopQE C encT b
  | _, _, e@(.findB _ _ _) | _, _, e@(.anyB _ _ _)
  | _, _, e@(.mapB _ _ _) | _, _, e@(.foldrB _ _ _ _) =>
      qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e

private theorem qFree_salt_eq_slot {ℓ : ℕ} {Pt : Type} (C : Crypto)
    (encT : Pt → PublicKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e = qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e
  | _, _, .var _ | _, _, .bool _ | _, _, .unit | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree_salt_eq_slot C encT a
  | _, _, .op o a => by
      have ha := qFree_salt_eq_slot C encT a
      have ho : (fsTblAdv ℓ Pt C encT SaltPrfG o).isSome =
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome := by
        rcases o with _ | ⟨_⟩ | _ <;> rfl
      simp only [qFree, ha, ho]
  | _, _, .letE a b | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .tget a b => by
      simp only [qFree, qFree_salt_eq_slot C encT a, qFree_salt_eq_slot C encT b]
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b => by
      simp only [qFree, qFree_salt_eq_slot C encT c, qFree_salt_eq_slot C encT a,
        qFree_salt_eq_slot C encT b]
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b => by
      simp only [qFree, qFree_salt_eq_slot C encT a, qFree_salt_eq_slot C encT b]
  | _, _, .foldrB _ a b c => by
      simp only [qFree, qFree_salt_eq_slot C encT a, qFree_salt_eq_slot C encT b,
        qFree_salt_eq_slot C encT c]

private theorem guardQ_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (cS : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
        (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _)) Γ t)
    (cL : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)) Γ t)
    (ρ : Env Γ)
    (hc : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e = false →
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
          (wireEval (Comp.inlR _ _ cS) ρ) =
        gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
          (wireEval (Comp.inlR _ _ cL) ρ) ∧
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (saltEC ℓ Pt C encT w hw0 n) (Comp.inlR _ _ cS) ρ =
        exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (slotEC ℓ Pt C encT w hw0 n) (Comp.inlR _ _ cL) ρ) :
    gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
        (wireEval (Comp.inlR _ _ (guardQ (fsTblAdv ℓ Pt C encT SaltPrfG) e cS)) ρ) =
      gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (wireEval (Comp.inlR _ _ (guardQ (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e cL)) ρ) ∧
    exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n)
        (Comp.inlR _ _ (guardQ (fsTblAdv ℓ Pt C encT SaltPrfG) e cS)) ρ =
      exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n)
        (Comp.inlR _ _ (guardQ (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e cL)) ρ := by
  dsimp only [guardQ]
  rw [← qFree_salt_eq_slot C encT e]
  cases hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hc hq
  · simp only [↓reduceIte, Comp.inlR]; exact ret_gsupp_exactX_eq hw0 C encT e ρ

private theorem fsTblAdv_isSome_salt_eq_slot {ℓ : ℕ} {Pt : Type} (C : Crypto)
    (encT : Pt → PublicKey) (o : (atomicFsOps ℓ Pt C encT).Op) :
    (fsTblAdv ℓ Pt C encT SaltPrfG o).isSome =
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome := by
  rcases o with _ | ⟨_⟩ | _ <;> rfl

private theorem op_some_gsupp_exactX_eq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (atomicFsOps ℓ Pt C encT).Op)
    (hS : (fsTblAdv ℓ Pt C encT SaltPrfG o).isSome = true)
    (hL : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome = true)
    (x : ((atomicFsOps ℓ Pt C encT).dom o).denote) (ρ : Env Γ) :
    let IS := withOpQ (saltPrfTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG)
      (fsTblAdv ℓ Pt C encT SaltPrfG) (noStbl _)
    let IL := withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
    gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
        (wireEval (Comp.inlR IS _ (.bind (Comp.query (I := IS) (Sum.inl ⟨o, hS⟩) (.var .zero))
          (.ret (((fsTblAdv ℓ Pt C encT SaltPrfG o).get hS).postE Γ)))) (.cons x ρ)) =
      gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (wireEval (Comp.inlR IL _ (.bind (Comp.query (I := IL) (Sum.inl ⟨o, hL⟩) (.var .zero))
          (.ret (((fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).get hL).postE Γ)))) (.cons x ρ)) ∧
    exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n)
        (Comp.inlR IS _ (.bind (Comp.query (I := IS) (Sum.inl ⟨o, hS⟩) (.var .zero))
          (.ret (((fsTblAdv ℓ Pt C encT SaltPrfG o).get hS).postE Γ)))) (.cons x ρ) =
      exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n)
        (Comp.inlR IL _ (.bind (Comp.query (I := IL) (Sum.inl ⟨o, hL⟩) (.var .zero))
          (.ret (((fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).get hL).postE Γ)))) (.cons x ρ) := by
  intro IS IL
  rcases o with _ | o₂
  · exact Bool.noConfusion hS
  · rcases o₂ with ⟨⟩ | sop
    · dsimp only [Comp.inlR]
      refine bind_gsupp_exactX_eq hw0 C encT ⟨?_, rfl⟩
        (fun r => ret_gsupp_exactX_eq hw0 C encT _ (.cons r (.cons x ρ)))
      let gS : (saltPadI ℓ Pt C encT w hw0).Tag := .inl (.inl ⟨_, hS⟩)
      let gL : (slotPadI ℓ Pt C encT w hw0).Tag := .inl (.inl ⟨_, hL⟩)
      exact (gsupp_wireEval_query_eq (fsSaltPadA ℓ Pt C encT w hw0 n) gS
        (.var (O := atomicFsOps ℓ Pt C encT) .zero) (.cons x ρ)).trans
        (gsupp_wireEval_query_eq (fsSlotPadA ℓ Pt C encT w hw0 n) gL
          (.var (O := atomicFsOps ℓ Pt C encT) .zero) (.cons x ρ)).symm
    · dsimp only [Comp.inlR]
      refine bind_gsupp_exactX_eq hw0 C encT ⟨?_, rfl⟩
        (fun r => ret_gsupp_exactX_eq hw0 C encT _ (.cons r (.cons x ρ)))
      let gS : (saltPadI ℓ Pt C encT w hw0).Tag := .inl (.inl ⟨_, hS⟩)
      let gL : (slotPadI ℓ Pt C encT w hw0).Tag := .inl (.inl ⟨_, hL⟩)
      exact (gsupp_wireEval_query_eq (fsSaltPadA ℓ Pt C encT w hw0 n) gS
        (.var (O := atomicFsOps ℓ Pt C encT) .zero) (.cons x ρ)).trans
        (gsupp_wireEval_query_eq (fsSlotPadA ℓ Pt C encT w hw0 n) gL
          (.var (O := atomicFsOps ℓ Pt C encT) .zero) (.cons x ρ)).symm

/-- `gsupp` and `exactX` of `saltLiftE` coincide identically with `slotLiftE` on all loop-query-free
expressions (`aeadKEncExpr`, `aeadKDecExpr`, `eqChalSomeE`, `lHeaderExpr`, `signalEncodeSerOnlyExpr`). -/
private theorem gsupp_and_exactX_saltLiftE_eq_slotLiftE {ℓ w n : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      noLoopQE C encT e = true →
      ∀ (ρ : Env Γ),
        gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
            (wireEval (saltLiftE hw0 C encT e) ρ) =
          gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
            (wireEval (slotLiftE hw0 C encT e) ρ) ∧
        exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
            (saltEC ℓ Pt C encT w hw0 n) (saltLiftE hw0 C encT e) ρ =
          exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
            (slotEC ℓ Pt C encT w hw0 n) (slotLiftE hw0 C encT e) ρ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      intro _ ρ; exact ret_gsupp_exactX_eq hw0 C encT _ ρ
  | findB _ _ _ | anyB _ _ _ | mapB _ _ _ | foldrB _ _ _ _ =>
      intro hno ρ
      dsimp only [saltLiftE, slotLiftE, liftE]
      exact guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun hqf =>
        Bool.noConfusion (hno.symm.trans hqf)
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      intro hno ρ
      dsimp only [saltLiftE, slotLiftE, liftE]
      refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
      dsimp only [Comp.inlR]
      exact bind_gsupp_exactX_eq hw0 C encT (iha hno ρ)
        (fun x => ret_gsupp_exactX_eq hw0 C encT _ (.cons x ρ))
  | op o a iha =>
      intro hno ρ
      dsimp only [saltLiftE, slotLiftE, liftE]
      by_cases hS : (fsTblAdv ℓ Pt C encT SaltPrfG o).isSome = true
      · have hL : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome = true :=
          (fsTblAdv_isSome_salt_eq_slot C encT o).symm.trans hS
        simp only [hS, hL, ↓reduceDIte]
        change gsupp _ _ (wireEval (.bind (saltLiftE hw0 C encT a) _) ρ) =
            gsupp _ _ (wireEval (.bind (slotLiftE hw0 C encT a) _) ρ) ∧
          exactX _ _ _ (.bind (saltLiftE hw0 C encT a) _) ρ =
            exactX _ _ _ (.bind (slotLiftE hw0 C encT a) _) ρ
        exact bind_gsupp_exactX_eq hw0 C encT (iha hno ρ)
          (fun x => op_some_gsupp_exactX_eq hw0 C encT o hS hL x ρ)
      · have hL : ¬ (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome = true := by
          rw [← fsTblAdv_isSome_salt_eq_slot C encT o]; exact hS
        simp only [hS, hL]
        refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
        dsimp only [Comp.inlR]
        exact bind_gsupp_exactX_eq hw0 C encT (iha hno ρ)
          (fun x => ret_gsupp_exactX_eq hw0 C encT _ (.cons x ρ))
  | letE a b iha ihb =>
      intro hno ρ
      simp only [noLoopQE, Bool.and_eq_true] at hno
      dsimp only [saltLiftE, slotLiftE, liftE]
      refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
      dsimp only [Comp.inlR]
      exact bind_gsupp_exactX_eq hw0 C encT (iha hno.1 ρ) (fun x => ihb hno.2 (.cons x ρ))
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
      intro hno ρ
      simp only [noLoopQE, Bool.and_eq_true] at hno
      dsimp only [saltLiftE, slotLiftE, liftE]
      refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
      dsimp only [Comp.inlR, Comp.wk1]
      exact bind_gsupp_exactX_eq hw0 C encT (iha hno.1 ρ) fun x =>
        bind_gsupp_exactX_eq hw0 C encT
          (inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (ihb hno.2 ρ))
          fun y => ret_gsupp_exactX_eq hw0 C encT _ (.cons y (.cons x ρ))
  | ite c a b ihc iha ihb =>
      intro hno ρ
      simp only [noLoopQE, Bool.and_eq_true] at hno
      dsimp only [saltLiftE, slotLiftE, liftE]
      refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
      dsimp only [Comp.inlR, Comp.wk1]
      refine bind_gsupp_exactX_eq hw0 C encT (ihc hno.1.1 ρ) fun x => ?_
      dsimp only [wireEval, exactX, Expr.eval, Env.get, exprExtra]
      cases x <;> simp only [Nat.zero_add]
      · exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (ihb hno.2 ρ)
      · exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (iha hno.1.2 ρ)
  | caseOpt c a b ihc iha ihb =>
      intro hno ρ
      simp only [noLoopQE, Bool.and_eq_true] at hno
      dsimp only [saltLiftE, slotLiftE, liftE]
      refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
      dsimp only [Comp.inlR, Comp.wk1]
      refine bind_gsupp_exactX_eq hw0 C encT (ihc hno.1.1 ρ) fun x => ?_
      dsimp only [wireEval, exactX, Expr.eval, Env.get, exprExtra]
      cases x with
      | none =>
          simp only [Nat.zero_add]
          exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (iha hno.1.2 ρ)
      | some v =>
          simp only [Nat.zero_add]
          exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _
            (fun _ k => by cases k <;> rfl) (ihb hno.2 (.cons v ρ))
  | caseSum c a b ihc iha ihb =>
      intro hno ρ
      simp only [noLoopQE, Bool.and_eq_true] at hno
      dsimp only [saltLiftE, slotLiftE, liftE]
      refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
      dsimp only [Comp.inlR]
      refine bind_gsupp_exactX_eq hw0 C encT (ihc hno.1.1 ρ) fun x => ?_
      dsimp only [wireEval, exactX, Expr.eval, Env.get, exprExtra]
      cases x with
      | inl va =>
          simp only [Nat.zero_add]
          exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _
            (fun _ k => by cases k <;> rfl) (iha hno.1.2 (.cons va ρ))
      | inr vb =>
          simp only [Nat.zero_add]
          exact inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _
            (fun _ k => by cases k <;> rfl) (ihb hno.2 (.cons vb ρ))
  | tset c a b ihc iha ihb =>
      intro hno ρ
      simp only [noLoopQE, Bool.and_eq_true] at hno
      dsimp only [saltLiftE, slotLiftE, liftE]
      refine guardQ_gsupp_exactX_eq hw0 C encT _ _ _ ρ fun _ => ?_
      dsimp only [Comp.inlR, Comp.wk1, Comp.wk2]
      exact bind_gsupp_exactX_eq hw0 C encT (ihc hno.1.1 ρ) fun xc =>
        bind_gsupp_exactX_eq hw0 C encT
          (inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (iha hno.1.2 ρ))
          fun xa =>
            bind_gsupp_exactX_eq hw0 C encT
              (inlR_renameM_gsupp_exactX_eq hw0 C encT _ _ _ (fun _ _ => rfl) (ihb hno.2 ρ))
              fun xb => ret_gsupp_exactX_eq hw0 C encT _ (.cons xb (.cons xa (.cons xc ρ)))

private theorem exactX_saltLiftE_le_slotDynX {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (hno : noLoopQE C encT e = true) (ρ : Env Γ) :
    exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) (saltLiftE hw0 C encT e) ρ ≤
      dynX (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
        (slotLiftE hw0 C encT e) ρ := by
  rw [(gsupp_and_exactX_saltLiftE_eq_slotLiftE hw0 C encT e hno ρ).2,
    exactX_eq_dynX_direct]
  exact le_rfl

end SaltSlotBridge

/-! ## §2. Static `exactX` & Dynamic `CompXBSum` + `DynReach` Transfer for `dynFsLSaltRed` -/

section DynLSaltTransfer

private theorem csSup_image_le_of_bdd {α : Type} {S : Set α} (hfin : S.Finite)
    (f : α → ℕ) (B : ℕ) (h : ∀ x ∈ S, f x ≤ B) :
    sSup (f '' S) ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le (hne.image f) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

private theorem saltPrfQC_queryX_chal_le {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (x : BitVec 256) :
    (saltEC ℓ Pt C encT w hw0 n).queryX (.inl (.inr (.inr ()))) x ≤ 2 ^ 20 := by
  have ht := Computational.Proofs.WordRAM.Native.SessQuerySer.prefixedFlatSer_time_le
    (S := atomicSig ℓ Pt) (w := w)
    Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true]
    (BV256 (ℓ := ℓ) (Pt := Pt)) rfl x
  have hbits : ((Computational.Proofs.WordRAM.Native.SessQuerySer.saltPrfChalSer
      (ℓ := ℓ) (Pt := Pt) w
      Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true]).bits x).length = 257 := by
    rw [Computational.Proofs.WordRAM.Native.SessQuerySer.saltPrfChalSer_bits
        (ℓ := ℓ) (Pt := Pt) w
        Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true] x,
      List.length_append, List.length_singleton]
    have hs : (BitCodec.encode ((saltPrfWireBij ℓ Pt).toQ () x : SaltPrfG.Domain)).length = 256 :=
      encode_vec8_length _
    omega
  have hfc : Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst
      (BV256 (ℓ := ℓ) (Pt := Pt)) [] ≤ 256 := Nat.le_of_ble_eq_true rfl
  change (2 * (5 + (Computational.Proofs.WordRAM.Native.SessQuerySer.saltPrfChalSer
        (ℓ := ℓ) (Pt := Pt) w
        Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true]).time x + 5) +
      (((Computational.Proofs.WordRAM.Native.SessQuerySer.saltPrfChalSer
        (ℓ := ℓ) (Pt := Pt) w
        Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true]).bits x).length + 2048) + 4 +
      (66 * 2048 + 2 ^ 16) + 12) + 6 ≤ 2 ^ 20
  change (Computational.Proofs.WordRAM.Native.SessQuerySer.saltPrfChalSer
      (ℓ := ℓ) (Pt := Pt) w
      Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true]).time x ≤
    48 * ((Computational.Proofs.WordRAM.Native.SessQuerySer.saltPrfChalSer
      (ℓ := ℓ) (Pt := Pt) w
      Computational.Proofs.WordRAM.Native.SessQuerySer.regQ_ge13 [true]).bits x).length +
      Computational.Proofs.WordRAM.Native.SessQuerySer.flatTimeConst
        (BV256 (ℓ := ℓ) (Pt := Pt)) [] at ht
  omega

private theorem slotLiftE_sampleIdeal_tail_ok_local {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) :
    let Γ₂ : List (Ty (atomicSig ℓ Pt)) := [U64, B 32, slotAdT]
    let aVar : Expr (atomicFsOps ℓ Pt C encT) Γ₂ slotAdT := .var (.succ (.succ .zero))
    let hdrE := lHeaderExpr ℓ Pt C encT aVar
    let serE := Expr.letE (.pair hdrE (.var (.succ .zero)))
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
    let retE : Expr (atomicFsOps ℓ Pt C encT) Γ₂ wireSaltCtT :=
      .pair (.pair serE (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT aVar)
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ'' : Env Γ₂ =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ''))) ∧
        9 * (envHd (envTl ρ'')).length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (slotLiftE hw0 C encT retE)
      (fun _ _ => True)
      (10000 * ℓ + 2 ^ 28) := by
  intro Γ₂ aVar hdrE serE retE
  let P2 : Env Γ₂ → Prop := fun ρ'' =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ''))) ∧
    9 * (envHd (envTl ρ'')).length + 1 ≤ 24 * ℓ + 2 ^ 16
  have hqHdr : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) hdrE = false := by
    dsimp only [hdrE, lHeaderExpr, qFree, opPure, opPtEncPk]; rw [qFree_pkLitExpr]; rfl
  have hqSer : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) serE = false := by
    dsimp only [serE, qFree]; rw [hqHdr]; simp
  have hHdr := slotLiftE_lHeaderExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT
    (P := P2) aVar rfl (fun _ _ _ => ⟨trivial, le_refl 0⟩)
  have hCtVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2
      (slotLiftE hw0 C encT (.var (.succ .zero) : Expr _ Γ₂ (B 32)))
      (fun ρ'' ct => ct = envHd (envTl ρ'')) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
      (fun ρ'' _ _ => by
        dsimp only [Γ₂] at ρ''
        cases ρ'' with | cons _ ρ1 => cases ρ1 with | cons _ _ => rfl)
      (fun _ _ _ => le_refl 0)
  have hHdrCt : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2
      (slotLiftE hw0 C encT (.pair hdrE (.var (.succ .zero))))
      (fun _ p =>
        9 * p.2.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧
        9 * p.1.2.1.length + 1 ≤ sessSendMaxSlot ℓ ∧
        ∀ ad ∈ p.1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ)
      ((0 + 2 ^ 21) + 0) :=
    (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqHdr]; simp) hHdr hCtVar).conseq
      (fun _ h => h)
      (fun ρ'' p hp h => by
        have haEv : aVar.eval ρ'' = envHd (envTl (envTl ρ'')) := by
          dsimp only [aVar, Γ₂] at ρ'' ⊢
          cases ρ'' with | cons _ ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2 with | cons _ _ => rfl
        rw [h.2, h.1.1, h.1.2, haEv]
        exact ⟨hp.2, hp.1.1, hp.1.2⟩)
      le_rfl
  have hWkEq : exprWkTop1 ℓ Pt C encT (Γ := Γ₂) (signalEncodeSerOnlyExpr ℓ Pt C encT) =
      (signalEncodeSerOnlyExpr ℓ Pt C encT).renameM
        (wkTop1Ren (Γ := Γ₂) (a := .prod wireSignalHdrT (B 32))) := by
    dsimp only [exprWkTop1]
    congr 1; funext _ v; cases v with | zero => rfl | succ u => exact nomatch u
  have hSer : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2
      (slotLiftE hw0 C encT serE)
      (fun _ _ => True)
      (((0 + 2 ^ 21) + 0) + (8000 * ℓ + 2 ^ 26)) := by
    dsimp only [serE]
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqSer, hWkEq, slotLiftE_renameM hw0 C encT]
    have hEnc := sessOK_wkTop1
      (a := .prod wireSignalHdrT (B 32))
      (t := B 32)
      (P := fun p =>
        9 * p.2.length + 1 ≤ 24 * ℓ + 2 ^ 16 ∧
        9 * p.1.2.1.length + 1 ≤ sessSendMaxSlot ℓ ∧
        ∀ ad ∈ p.1.2.2, 9 * ad.length + 1 ≤ sessSendMaxSlot ℓ)
      (Q := fun _ (ser : Bytes) => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (Γ := Γ₂)
      (slotLiftE_signalEncodeSerOnlyExpr_ok_local hWin hw0 hℓ hW C encT)
    exact SessOK.bind (b := B 32) (Qb := fun _ _ => True)
      hHdrCt (hEnc.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)
  have hTagVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2
      (slotLiftE hw0 C encT (.var .zero : Expr _ Γ₂ U64)) (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
      (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hSaltVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2
      (slotLiftE hw0 C encT (saltOfSlotAdExpr ℓ Pt C encT aVar)) (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT (qFree_saltOfSlotAdExpr C encT aVar rfl)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  exact (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqSer]; simp)
    (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqSer]; simp) hSer hTagVar)
    hSaltVar).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

/-- Tight `exactX` bound on `saltLiftC (sampleU64Comp ...)` + `saltLiftE tailE` (`≤ 10000 * ℓ + 2 ^ 29`). -/
private theorem exactX_sampleIdeal_rest_le {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) :
    let tailE : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] wireSaltCtT :=
      let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT :=
        .var (.succ (.succ .zero))
      let hdr := lHeaderExpr ℓ Pt C encT a
      let ser := .letE (.pair hdr (.var (.succ .zero)))
        (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
      .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)
    let restC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
        [B 32, slotAdT] wireSaltCtT :=
      .bind (saltLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT
          (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
        (saltLiftE hw0 C encT tailE)
    ∀ (ct : Bytes) (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote),
      SlotAdBound (sessSendMaxSlot ℓ) a →
      ct.length = 16 * nBlocks ℓ →
      ValFitsW w (aEnc ℓ Pt) slotAdT a →
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) restC
        (.cons ct (.cons a .nil) : Env [B 32, slotAdT]) ≤ 10000 * ℓ + 2 ^ 29 := by
  intro tailE restC ct a hsa hct hva
  let ρ_ca : Env [B 32, slotAdT] := .cons ct (.cons a .nil)
  have hfin : GsuppFiniteAll _ _ := saltPadA_gsuppFinite (ℓ := ℓ) (n := n) hw0 hPtL C encT
  have hnb : nBlocks ℓ = ℓ / 16 + 1 := rfl
  have hdiv16 : 16 * (ℓ / 16) ≤ ℓ := Nat.mul_div_le ℓ 16
  have hct24 : 9 * ct.length + 1 ≤ 24 * ℓ + 2 ^ 16 := by omega
  have hctH : 9 * ct.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
    unfold sessQueryMaxSlot; omega
  have hvCt : ValFitsW w (aEnc ℓ Pt) (B 32) ct :=
    fits_bytes_of_len hWin hℓ hW ct
      (by
        have hSMEq : Computational.Proofs.WordRAM.Session.LinkSlices.sessQueryMaxSlot ℓ n =
            sessQueryMaxSlot ℓ n := rfl
        rw [hSMEq]; exact hctH)
  have hU64 : exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n)
      (saltLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT
        (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
      ρ_ca ≤ 2 ^ 18 := by
    dsimp only [saltE]
    rw [fsEMF_eq_fsEMF0 C encT (ℓ := ℓ) (Pt := Pt) (w := w)]
    have htbl := fsEMF0_opTableOKSize ℓ Pt C encT w hWin.1
    have hcov1 : (compMFTbl ℓ Pt w).Covers .bv128ToBytes16 :=
      compMFOpB_covers ℓ Pt w hWin.1 .bv128ToBytes16 rfl
    have hcov2 : (compMFTbl ℓ Pt w).Covers (.bytesTakeK 16 8) :=
      compMFOpB_covers ℓ Pt w hWin.1 (.bytesTakeK 16 8) rfl
    have hcov3 : (compMFTbl ℓ Pt w).Covers .bytesToU64Le :=
      compMFOpB_covers ℓ Pt w hWin.1 .bytesToU64Le rfl
    have hop1 : ∀ u : BitVec 128, (fsEMF0 ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u ≤ 50000 := by
      intro u
      have hlen : (toLEBytes 16 u).length = 16 := by simp [toLEBytes]
      have h := htbl (.inl .bv128ToBytes16) hcov1 u
      change (fsEMF0 ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u ≤
        1377 * 16 + 1377 * (1 + (((toLEBytes 16 u).length + 31) / 32 + 1)) at h
      rw [hlen] at h; omega
    have hop2 : ∀ bs : Bytes, bs.length = 16 →
        (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesTakeK 16 8)) bs ≤ 60000 := by
      intro bs hbs
      have ht : (bs.take 8).length ≤ 8 := List.length_take_le 8 bs
      have hc2 : (atomicPureOps ℓ Pt).cost (.bytesTakeK 16 8) ≤ 32 := by
        dsimp only [atomicPureOps, AtomicPureOp.cost]; decide
      have hio2 : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) bs ≤ 4 := by
        change ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) ≤ 4
        rw [hbs]; omega
      have h := htbl (.inl (.bytesTakeK 16 8)) hcov2 bs
      change (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesTakeK 16 8)) bs ≤
        1377 * (atomicPureOps ℓ Pt).cost (.bytesTakeK 16 8) +
          1377 * (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) bs at h
      omega
    have hop3 : ∀ bs : Bytes, bs.length ≤ 8 →
        (fsEMF0 ℓ Pt C encT w).opX (.inl .bytesToU64Le) bs ≤ 30000 := by
      intro bs hbs
      have hc3 : (atomicPureOps ℓ Pt).cost .bytesToU64Le ≤ 16 := by
        dsimp only [atomicPureOps, AtomicPureOp.cost]; decide
      have hio3 : (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs ≤ 3 := by
        change ((bs.length + 31) / 32 + 1) + 1 ≤ 3
        omega
      have h := htbl (.inl .bytesToU64Le) hcov3 bs
      change (fsEMF0 ℓ Pt C encT w).opX (.inl .bytesToU64Le) bs ≤
        1377 * (atomicPureOps ℓ Pt).cost .bytesToU64Le +
          1377 * (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs at h
      omega
    let tag128 : (saltPadI ℓ Pt C encT w hw0).smp.Samp := UniformSamplerTag.base .bv128
    have hsmp := saltEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) hw0 C encT tag128 ()
    have hsU : saltLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT (Γ := [B 32, slotAdT])
        (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)) =
      .bind (Comp.sample (O := atomicFsOps ℓ Pt C encT) (I := saltPadI ℓ Pt C encT w hw0)
          (Γ := [B 32, slotAdT]) tag128 .unit)
        (.ret (opPure ℓ Pt C encT .bytesToU64Le
          (opPure ℓ Pt C encT (.bytesTakeK 16 8)
            (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero))))) := by
      dsimp only [sampleU64Comp, saltLiftC, reSampC, liftC]
      have hnone : (noStbl (T' := unifSpec + (sessPrimSpec ℓ Pt + SaltPrfG))
          (saltPrfTargetIfaceR ℓ Pt w hw0)
          (UniformSamplerTag.base .bv128)).isSome = false := rfl
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte, qFree, ↓reduceIte]
      rw [Computational.Proofs.WordRAM.Session.FsSim1Inst.liftE_of_qFree _ _ _ _ _ rfl]
      rfl
    rw [hsU]
    dsimp only [exactX]
    have hSup1 : sSup ((fun u : BitVec 128 =>
        exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (fsEMF0 ℓ Pt C encT w)
          (saltEC ℓ Pt C encT w hw0 n)
          (.ret (opPure ℓ Pt C encT .bytesToU64Le
            (opPure ℓ Pt C encT (.bytesTakeK 16 8)
              (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero)))))
          (.cons u ρ_ca)) ''
        gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
          (wireEval (Comp.sample (O := atomicFsOps ℓ Pt C encT) tag128 .unit) ρ_ca)) ≤
        2 ^ 18 - 64 := by
      refine csSup_image_le_of_bdd (hfin _) _ (2 ^ 18 - 64) (fun u _ => ?_)
      have hlen16 : (toLEBytes 16 u).length = 16 := by simp [toLEBytes]
      have hlen8 : ((toLEBytes 16 u).take 8).length ≤ 8 := List.length_take_le 8 _
      have h1 := hop1 u
      have h2 := hop2 (toLEBytes 16 u) hlen16
      have h3 := hop3 ((toLEBytes 16 u).take 8) hlen8
      change ((0 + (fsEMF0 ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u) +
        (fsEMF0 ℓ Pt C encT w).opX (.inl (.bytesTakeK 16 8)) (toLEBytes 16 u)) +
        (fsEMF0 ℓ Pt C encT w).opX (.inl .bytesToU64Le) ((toLEBytes 16 u).take 8) ≤ 2 ^ 18 - 64
      omega
    exact (Nat.add_le_add (by change 0 + (saltEC ℓ Pt C encT w hw0 n).sampX tag128 () ≤ 64; omega)
      hSup1).trans (by omega)
  have hTail : ∀ u : (U64 (ℓ := ℓ) (Pt := Pt)).denote,
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) (saltLiftE hw0 C encT tailE)
        (.cons u ρ_ca) ≤ 10000 * ℓ + 2 ^ 28 := by
    intro u
    have hno : noLoopQE C encT tailE = true := rfl
    refine (exactX_saltLiftE_le_slotDynX hw0 C encT tailE hno _).trans ?_
    have hTailOK := slotLiftE_sampleIdeal_tail_ok_local (n := n) (qep := qep) (q := q)
      hWin hw0 (ptBitsOf_spec hPtF).1 (ptBitsOf_spec hPtF).2 hℓ hW C encT
    exact hTailOK.dyn (.cons u ρ_ca) ⟨hsa, hct24⟩ ⟨valFitsW_u64 hWin.1 u, hvCt, hva, trivial⟩
  change exactX _ _ _ restC ρ_ca ≤ _
  dsimp only [restC, exactX]
  have h2 : sSup ((fun u => exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) (saltLiftE hw0 C encT tailE)
      (.cons u ρ_ca)) ''
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
        (wireEval (saltLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT
          (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt)
            (UniformSamplerTag.base b) .unit))) ρ_ca)) ≤
      10000 * ℓ + 2 ^ 28 :=
    csSup_image_le_of_bdd (hfin _) _ _ (fun u _ => hTail u)
  change exactX _ _ _ _ ρ_ca + _ ≤ _
  omega

/-- Dynamic `CompXBSum` on lifted `sampleIdealComp` in any context `slotAdT :: Γ` (`≤ 1,210,000 * ℓ + 2 ^ 30`). -/
private theorem compXBSum_dyn_sampleIdealComp {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} :
    ∃ X : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ) → Nat,
      CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n)
        (saltLiftC hw0 C encT (compWkTop1 (Γ := Γ) (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
        X ∧
      ∀ ρ : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ),
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) →
        ValFitsW w (aEnc ℓ Pt) slotAdT (envHd ρ) →
        X ρ ≤ 1210000 * ℓ + 2 ^ 30 := by
  have hfin : GsuppFiniteAll _ _ := saltPadA_gsuppFinite (ℓ := ℓ) (n := n) hw0 hPtL C encT
  let samp128 : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      [B 32, slotAdT] (.base .bv128) :=
    saltLiftC hw0 C encT (Comp.sample (I := saltPrfTargetIface ℓ Pt)
      (UniformSamplerTag.base .bv128) .unit)
  have hsamp128 : CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n)
      (fsEMF0 ℓ Pt C encT w) (saltEC ℓ Pt C encT w hw0 n) samp128 (fun _ => 64) :=
    .sample _ _ _ fun _ => by
      let tag : (saltPadI ℓ Pt C encT w hw0).smp.Samp := UniformSamplerTag.base .bv128
      have h := saltEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) hw0 C encT tag ()
      change 0 + (saltEC ℓ Pt C encT w hw0 n).sampX tag () ≤ 64
      omega
  obtain ⟨Xb, hBlocksSum, hXb_le⟩ :=
    compXBSum_sampleIdealBlocksC C encT hWin.1 hℓ
      (fsSaltPadA ℓ Pt C encT w hw0 n) (saltEC ℓ Pt C encT w hw0 n) samp128 hsamp128
  let tailE : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] wireSaltCtT :=
    let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT :=
      .var (.succ (.succ .zero))
    let hdr := lHeaderExpr ℓ Pt C encT a
    let ser := .letE (.pair hdr (.var (.succ .zero)))
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
    .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)
  let restC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      [B 32, slotAdT] wireSaltCtT :=
    .bind (saltLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT
        (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
      (saltLiftE hw0 C encT tailE)
  have hRestSum : CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) restC
      (exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) restC) :=
    compXBSum_of_compXB (compXB_exactX _ _ _ hfin restC)
  let P0 : Env [slotAdT (ℓ := ℓ) (Pt := Pt)] → Prop := fun ρ =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) ∧ ValFitsW w (aEnc ℓ Pt) slotAdT (envHd ρ)
  have hComb := compXBSum_bind_of_finite hfin hBlocksSum hRestSum P0
    (fun _ (ct : (B 32 : Ty (atomicSig ℓ Pt)).denote) => ct.length = 16 * nBlocks ℓ)
    (fun _ => 10000 * ℓ + 2 ^ 29)
    (fun ρ _ ct hct =>
      sampleIdealBlocksC_gsupp_len C encT (fsSaltPadA ℓ Pt C encT w hw0 n) samp128 ρ hct)
    (fun ρ hp ct hct => by
      cases ρ with
      | cons a ρ0 =>
        cases ρ0 with
        | nil =>
          exact exactX_sampleIdeal_rest_le (n := n) (qep := qep) (q := q)
            hWin hw0 hPtL hPtF hℓ hW C encT ct a hp.1 hct hp.2)
  let X0 := bindSumBound (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
    (sampleIdealBlocksC ℓ Pt C encT samp128) Xb
    (exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) restC)
    P0 (fun _ => 10000 * ℓ + 2 ^ 29)
  have hX0 : CompXBSum (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n)
      (saltLiftC hw0 C encT (sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
      X0 := hComb.1
  have hWkEq : saltLiftC hw0 C encT (compWkTop1 (Γ := Γ) (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))) =
      (saltLiftC hw0 C encT (sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt)
          (UniformSamplerTag.base b) .unit))).renameM (wkTop1Ren (Γ := Γ) (a := slotAdT)) := by
    show Comp.inlR _ _ (liftC _ _ _ _ (reSampC _ ((sampleIdealComp _ _ _ _ _).renameM _))) = _
    rw [reSampC_renameM, fsLiftC_renameM hw0 C encT, inlR_renameM_symm]
    congr 1
  rw [hWkEq]
  refine ⟨fun ρ => X0 (envRen (wkTop1Ren (Γ := Γ) (a := slotAdT)) ρ),
    hX0.renameM (wkTop1Ren (Γ := Γ) (a := slotAdT)), fun ρ hsa hv => ?_⟩
  cases ρ with | cons a _ =>
    have heq := hComb.2 (.cons a .nil) ⟨hsa, hv⟩
    have h1 := hXb_le (.cons a .nil)
    dsimp only [X0, envRen, wkTop1Ren, slotAdT]
    simp only [Env.get_cons_zero]
    rw [heq]; omega

/-- Static `exactX` on `realBr` (`≤ 40000 * ℓ + 2 ^ 29`). -/
private theorem exactX_static_realBr_le {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let Γ_enc : List (Ty (atomicSig ℓ Pt)) :=
      [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let Γ_mk : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_enc
    let realCtE : Expr (atomicFsOps ℓ Pt C encT) Γ_mk wireSaltCtT :=
      .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
        (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf))
    let realBrE : Expr (atomicFsOps ℓ Pt C encT) Γ_mk (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      .pair (.inl (.some realCtE))
        (.pair (.fst (.var (.succ (.succ .zero))))
          (.some (.pair (.fst (.var (.succ .zero))) realCtE)))
    ∀ (mk : derivedMsgKeysT.denote)
      (am : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (PlainT (ℓ := ℓ) (Pt := Pt)).denote)
      (st : (saltStAT ℓ Pt).denote) (qv : (slotOtccaCodec ℓ Pt).Q.denote),
      ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk →
      ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) am →
      ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) st →
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q qv →
      SlotAdBound (sessSendMaxSlot ℓ) am.1 →
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) (saltLiftE hw0 C encT realBrE)
        (.cons mk (.cons am (.cons st (.cons qv .nil)))) ≤ 40000 * ℓ + 2 ^ 29 := by
  intro Γ_enc Γ_mk realCtE realBrE mk am st qv hmk ham hst hqv hsa
  have _ := hPtL
  have hno : noLoopQE C encT realBrE = true := rfl
  refine (exactX_saltLiftE_le_slotDynX hw0 C encT realBrE hno _).trans ?_
  have hqRealCt : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) realCtE = false := by
    dsimp only [realCtE, Expr.wkTop1, qFree]
    rw [qFree_renameM_eq]
    rfl
  let P_r : Env Γ_mk → Prop := fun ρ' => SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1
  have hCtOK : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P_r (slotLiftE hw0 C encT realCtE)
      (fun _ _ => True) (20000 * ℓ + 2 ^ 28) := by
    dsimp only [realCtE]
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqRealCt, slotLiftE_wkTop1 hw0 C encT]
    have hArg : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P_r
        (slotLiftE hw0 C encT (.pair (.var .zero)
          (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
        (fun _ x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl
        (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
        (fun ρ' hp _ => by
          dsimp only [P_r, Γ_mk, Γ_enc] at ρ' hp
          cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hp)
        (fun _ _ _ => le_refl 0)
    have hK := sessOK_wkTop1
      (a := .prod derivedMsgKeysT (.prod slotAdT PlainT))
      (t := wireSaltCtT)
      (P := fun x : (Ty.prod derivedMsgKeysT (.prod slotAdT PlainT)).denote =>
        SlotAdBound (sessSendMaxSlot ℓ) x.2.1)
      (Q := fun _ _ => True) (Γ := Γ_mk)
      ((slotLiftE_aeadKEncExpr_ok hWin hw0 (ptBitsOf_spec hPtF).1 (ptBitsOf_spec hPtF).2
        hℓ hW C encT idOf).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)
    exact (SessOK.bind (b := wireSaltCtT) (Qb := fun _ _ => True)
      hArg (hK.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hRepOK : SessOK (t := saltReplyAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P_r (slotLiftE hw0 C encT (.inl (.some realCtE)))
      (fun _ _ => True) (20000 * ℓ + 2 ^ 28) := by
    rw [slotLiftE_inl_eq hw0 C encT _ (by dsimp only [qFree]; rw [hqRealCt])]
    exact (SessOK.bind (b := saltReplyAT ℓ Pt) (Qb := fun _ _ => True)
      (slotLiftE_some hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]) hCtOK)
      (SessOK.ret _ _ (e := .inl (.var .zero)) (Q := fun _ _ => True)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hAdVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P_r (slotLiftE hw0 C encT (.fst (.var (.succ .zero))))
      (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hBVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P_r
      (slotLiftE hw0 C encT (.fst (.var (.succ (.succ .zero))) : Expr _ Γ_mk .bool))
      (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hPairCh := slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hAdVar hCtOK
  have hSomeCh := slotLiftE_some hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hPairCh
  have hNewSt := slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hBVar hSomeCh
  have hAll := (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl)
    hRepOK hNewSt).conseq (fun _ h => h) (fun _ _ _ _ => trivial)
    (show (20000 * ℓ + 2 ^ 28) + (0 + (0 + (20000 * ℓ + 2 ^ 28))) ≤ 40000 * ℓ + 2 ^ 29 by omega)
  exact hAll.dyn (.cons mk (.cons am (.cons st (.cons qv .nil)))) hsa ⟨hmk, ham, hst, hqv, trivial⟩

private abbrev saltChalTag (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :
    (saltPadI ℓ Pt C encT w hw0).Tag :=
  .inl (.inr (.inr (show (saltPrfTargetIfaceR ℓ Pt w hw0).Tag from ())))

private theorem saltLiftC_bind_ret_letE_prfQuery {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    (a : Expr (atomicFsOps ℓ Pt C encT) Γ u)
    (b : Expr (atomicFsOps ℓ Pt C encT) (u :: Γ) BV256)
    (hq : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (.letE a b) = true) :
    saltLiftC hw0 C encT (.bind (.ret (.letE a b))
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero)))) =
    .bind (.ret (.letE a b))
      (.query (I := saltPadI ℓ Pt C encT w hw0) (saltChalTag ℓ Pt C encT w hw0) (.var .zero)) := by
  dsimp only [saltLiftC, saltChalTag, compWkTop1, reSampC, liftC, liftE, guardQ, Comp.renameM]
  rw [hq]
  rfl

section DynLSaltRuntime

private theorem exactX_bind_ret_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S} (e : Expr O Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    exactX A E EC (.bind (.ret e) k) ρ =
      exprExtra E e ρ + exactX A E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX]
  rw [gsupp_ret_eq, Set.image_singleton, csSup_singleton]

private theorem exactX_bind_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (hfin : GsuppFiniteAll I A)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S)} {a b : Ty S} (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ)
    (B₁ B₂ : ℕ) (hc : exactX A E EC c ρ ≤ B₁)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactX A E EC k (.cons x ρ) ≤ B₂) :
    exactX A E EC (.bind c k) ρ ≤ B₁ + B₂ := by
  dsimp only [exactX]
  exact Nat.add_le_add hc (csSup_image_le_of_bdd (hfin _) _ B₂ hk)

private theorem exactX_static_decLifted_cap_le {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    let Γ_dec : List (Ty (atomicSig ℓ Pt)) :=
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let decLifted : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_dec
        (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      saltLiftC hw0 C encT
        (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
          (lSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1
            (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])))
    ∀ (ac : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
      (st : (saltStAT ℓ Pt).denote) (qv : (slotOtccaCodec ℓ Pt).Q.denote),
      ValFitsW w (aEnc ℓ Pt) (.prod slotAdT wireSaltCtT) ac →
      ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) st →
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q qv →
      ChalBound st.2 →
      SlotAdBound cap ac.1 →
      WireSaltCtBound cap ac.2 →
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) decLifted
        (.cons ac (.cons st (.cons qv .nil))) ≤
        340 * cap + 3000 * ℓ + 2 ^ 28 := by
  intro Γ_dec decLifted ac st qv hac hst hqv hChal hadB hctB
  have hadSlot : SlotAdBound (sessQueryMaxSlot ℓ n) ac.1 :=
    ⟨hadB.1.trans hcap, fun ad h => (hadB.2 ad h).trans hcap⟩
  have hctSlot : WireSaltCtBound (sessQueryMaxSlot ℓ n) ac.2 := hctB.trans hcap
  have hfin : GsuppFiniteAll _ _ := saltPadA_gsuppFinite (ℓ := ℓ) (n := n) hw0 hPtL C encT
  let Γ_sw := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: saltRedStTy (Pt := Pt) ℓ ::
    [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]
  let eqChSw := eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
  let eqSaltSw := eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.snd (.snd (.var .zero)))
    (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)))
  let guardE : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool :=
    compilePureExpr (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
      (orE C clampedProtoSignalCodec ℓ encT idOf 1
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)
        (.not eqSaltSw))
  have hGuardEqSlot : guardE =
      slotCompileE C ℓ encT idOf
        (orE C clampedProtoSignalCodec ℓ encT idOf 1
          (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)
          (.not eqSaltSw)) := rfl
  have hqEqChL := qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)
    (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
  have hqOr1L : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)) =
      false := by
    dsimp only [orE, slotCompileE, compilePureExpr, qFree]
    change (true && (true && qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf eqChSw))) = false
    rw [hqEqChL]; rfl
  have hqGuardL : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) guardE = false := by
    rw [hGuardEqSlot]
    dsimp only [orE, slotCompileE, compilePureExpr, qFree]
    change (qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)) && _) =
      false
    rw [hqOr1L]; rfl
  have hqGuardS : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) guardE = false :=
    (qFree_salt_eq_slot C encT guardE).trans hqGuardL
  let P_dec : Env Γ_dec → Prop := fun ρ =>
    ChalBound (envHd (envTl ρ)).2 ∧
    SlotAdBound (sessQueryMaxSlot ℓ n) (envHd ρ).1 ∧
    WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2
  have hGuardSlotOK : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P_dec (slotLiftE hw0 C encT guardE)
      (fun _ _ => True) (400 * ℓ + 2 ^ 26 + 2 ^ 16) := by
    have hEqChOK := slotLiftE_compile_eqChalSomeE_ok hWin hw0
      (ptBitsOf_spec hPtF).1 (ptBitsOf_spec hPtF).2 hℓ hW C encT idOf
      (Γ := Γ_sw) (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
      (P := P_dec) rfl rfl rfl
      (fun ρ hp _ => by
        dsimp only [Γ_sw, mapPureCtx, mapTy, swBaseTy, slotAdTy, lctTy, wireTagTy, saltRedStTy,
          chalOptTy, chalPairTy] at ρ
        cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ _ => exact ⟨trivial, rfl, hp.1⟩)
      (fun ρ _ hp _ => by
        dsimp only [Γ_sw, mapPureCtx, mapTy, swBaseTy, slotAdTy, lctTy, wireTagTy, saltRedStTy,
          chalOptTy, chalPairTy] at ρ
        cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ _ =>
          exact ⟨trivial, rfl, hp.2.1, trivial, rfl, hp.2.2⟩)
    have hOr1OK := slotLiftE_or_sessOK hw0 C encT (P := P_dec)
      (a := (.fst (.var (.succ .zero)) : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool))
      (b := slotCompileE C ℓ encT idOf eqChSw)
      rfl hqEqChL (fun _ _ _ => ⟨trivial, le_refl 0⟩) hEqChOK
    let notSaltA : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool :=
      .not (.letE (.pair (.snd (.snd (.var .zero)))
          (.letE (.fst (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))))
        (eqSaltExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
    have hNotSaltOK : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P_dec (slotLiftE hw0 C encT notSaltA)
        (fun _ _ => True) (2 ^ 16) := by
      refine slotLiftE_ret_of_qFree hw0 C encT rfl (fun ρ _ _ => ?_)
        (fun _ _ _ => trivial) (fun ρ _ _ => ?_)
      · dsimp only [Γ_dec] at ρ
        cases ρ with | cons qv0 ρ1 =>
          have hb := (eqSaltExpr_ok hWin hℓ hW C encT (.fst (.var .zero)) (.snd (.var .zero))
            (.cons (qv0.2.2, qv0.1.2.2.2.2.1) (.cons qv0 ρ1)) trivial trivial).1
          exact ⟨⟨trivial, trivial, trivial⟩, hb⟩
      · dsimp only [Γ_dec] at ρ
        cases ρ with | cons qv0 ρ1 =>
          have hb := (eqSaltExpr_ok hWin hℓ hW C encT (.fst (.var .zero)) (.snd (.var .zero))
            (.cons (qv0.2.2, qv0.1.2.2.2.2.1) (.cons qv0 ρ1)) trivial trivial).2
          dsimp only [notSaltA, saltOfSlotAdExpr, exprWork, Expr.eval] at hb ⊢
          simp only [Env.get_cons_zero] at hb ⊢
          omega
    let or1A : Expr (atomicFsOps ℓ Pt C encT) Γ_dec .bool :=
      .ite (.fst (.var (.succ .zero))) (.bool true) (slotCompileE C ℓ encT idOf eqChSw)
    have hGuardEqA : guardE = .ite or1A (.bool true) notSaltA := rfl
    have hqGuardA : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.ite or1A (.bool true) notSaltA) =
        false := hGuardEqA ▸ hqGuardL
    change SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P_dec
      (slotLiftE hw0 C encT (.ite or1A (.bool true) notSaltA))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26 + 2 ^ 16)
    rw [slotLiftE_ite_eq hw0 C encT _ _ _ hqGuardA]
    have hTrueBr : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env (.bool :: Γ_dec) => (P_dec (envTl ρ') ∧ True) ∧
          (Expr.var .zero : Expr (atomicFsOps ℓ Pt C encT) (.bool :: Γ_dec) .bool).eval ρ' = true)
        (slotLiftE hw0 C encT (.bool true)).wk1 (fun _ _ => True) 0 :=
      SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
    have hIte : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env (.bool :: Γ_dec) => P_dec (envTl ρ') ∧ True)
        (.ite (.var .zero) (slotLiftE hw0 C encT (.bool true)).wk1
          (slotLiftE hw0 C encT notSaltA).wk1)
        (fun _ _ => True) (0 + max 0 (2 ^ 16)) :=
      sessOK_ite_max (Bb := 0) (fun _ _ _ => ⟨trivial, le_refl 0⟩)
        hTrueBr
        ((sessOK_wk1 (a := .bool) hNotSaltOK).conseq
          (fun _ h => h.1.1) (fun _ _ _ _ => trivial) le_rfl)
    exact (SessOK.bind (Qb := fun _ _ => True) hOr1OK hIte).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  let ρ_dec : Env Γ_dec := .cons ac (.cons st (.cons qv .nil))
  have hP_dec : P_dec ρ_dec := ⟨hChal, hadSlot, hctSlot⟩
  have hEnv_dec : EnvFitsW w (aEnc ℓ Pt) ρ_dec := ⟨hac, hst, hqv, trivial⟩
  have hnoGuard : noLoopQE C encT guardE = true := rfl
  have hGuardX : exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) (saltLiftE hw0 C encT guardE) ρ_dec ≤
      400 * ℓ + 2 ^ 26 + 2 ^ 16 :=
    (exactX_saltLiftE_le_slotDynX hw0 C encT guardE hnoGuard ρ_dec).trans
      (hGuardSlotOK.dyn ρ_dec hP_dec hEnv_dec)
  let Γ_dmk : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_dec
  let decKE_E : Expr (atomicFsOps ℓ Pt C encT) Γ_dmk (.opt PlainT) :=
    .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
      (Expr.wkTop1 (aeadKDecExpr ℓ Pt C encT idOf))
  let decRetE : Expr (atomicFsOps ℓ Pt C encT) Γ_dmk (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .pair (.inr decKE_E) (.var (.succ (.succ .zero)))
  have hDecRetX : ∀ (mk : derivedMsgKeysT.denote),
      ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk →
      exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
        (saltEC ℓ Pt C encT w hw0 n) (saltLiftE hw0 C encT decRetE) (.cons mk ρ_dec) ≤
        340 * cap + 2000 * ℓ + 2 ^ 27 := by
    intro mk hmk
    have hnoD : noLoopQE C encT decRetE = true := rfl
    refine (exactX_saltLiftE_le_slotDynX hw0 C encT decRetE hnoD _).trans ?_
    have hqDecKE : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) decKE_E = false := by
      have h : ∀ (a b c d e f : Bool), c = false →
          ((true && (true && true)) && ((a && b) && (((c && d) && e) && f))) = false := by
        intro _ _ c _ _ _ hc; subst hc; simp
      dsimp only [decKE_E, Expr.wkTop1, qFree]
      rw [qFree_renameM_eq]
      exact h _ _ _ _ _ _ rfl
    let P_dmk : Env Γ_dmk → Prop := fun ρ' =>
      SlotAdBound cap (envHd (envTl ρ')).1 ∧
      WireSaltCtBound cap (envHd (envTl ρ')).2
    have hDecKE_OK : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P_dmk (slotLiftE hw0 C encT decKE_E)
        (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) := by
      dsimp only [decKE_E]
      rw [slotLiftE_letE_eq hw0 C encT _ _ hqDecKE, slotLiftE_wkTop1 hw0 C encT]
      have hArg : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
          (slotSiteD ℓ Pt C encT w hw0 n) P_dmk
          (slotLiftE hw0 C encT (.pair (.var .zero)
            (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
          (fun _ x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2) 0 :=
        slotLiftE_ret_of_qFree hw0 C encT rfl
          (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
          (fun ρ' hp _ => by
            dsimp only [P_dmk, Γ_dmk, Γ_dec] at ρ' hp
            cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hp)
          (fun _ _ _ => le_refl 0)
      have hKD := sessOK_wkTop1
        (a := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT))
        (t := .opt PlainT)
        (P := fun x : (Ty.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)).denote =>
          SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2)
        (Q := fun _ _ => True) (Γ := Γ_dmk)
        (slotLiftE_aeadKDecExpr_ok hWin hw0 (ptBitsOf_spec hPtF).1 (ptBitsOf_spec hPtF).2
          hℓ hW C encT idOf cap hcap)
      exact (SessOK.bind (b := .opt PlainT) (Qb := fun _ _ => True) hArg
        (hKD.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hInrOK : SessOK (t := saltReplyAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P_dmk (slotLiftE hw0 C encT (.inr decKE_E))
        (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) := by
      rw [slotLiftE_inr_eq hw0 C encT _ hqDecKE]
      have hInrRet : SessOK (t := saltReplyAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
          (slotSiteD ℓ Pt C encT w hw0 n)
          (fun ρ'' : Env (.opt PlainT :: Γ_dmk) => P_dmk (envTl ρ'') ∧ True)
          (.ret (.inr (.var .zero))) (fun _ _ => True) 0 :=
        SessOK.ret _ _ (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
      exact (SessOK.bind (b := saltReplyAT ℓ Pt) (Qb := fun _ _ => True)
        hDecKE_OK hInrRet).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hStOK : SessOK (t := saltStAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P_dmk (slotLiftE hw0 C encT (.var (.succ (.succ .zero))))
        (fun _ _ => True) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
    have hPairOK := (slotLiftE_pair hw0 C encT
      (by dsimp only [qFree]; rw [hqDecKE]; rfl) hInrOK hStOK).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial)
      (show (340 * cap + 2000 * ℓ + 2 ^ 26) + 0 ≤
        340 * cap + 2000 * ℓ + 2 ^ 27 by omega)
    exact hPairOK.dyn (.cons mk ρ_dec) ⟨hadB, hctB⟩ ⟨hmk, hEnv_dec⟩
  let saltArgD : Expr (atomicFsOps ℓ Pt C encT) Γ_dec BV256 :=
    .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
  let prfQryD : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_dec derivedMsgKeysT :=
    saltLiftC hw0 C encT (.bind (.ret saltArgD)
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
  let acceptC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_dec
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .bind prfQryD (saltLiftE hw0 C encT decRetE)
  let rejectC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_dec
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ret (.pair (.inr .none) (.var (.succ .zero)))
  have hDecEq : decLifted = .bind (saltLiftE hw0 C encT guardE)
      (.ite (.var .zero) rejectC.wk1 acceptC.wk1) := by
    let cRej : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_dec
        (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      .ret (.pair (.inr .none) (.var (.succ .zero)))
    let cAcc : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_dec
        (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
      .bind (.bind (.ret saltArgD)
        (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
        (.ret decRetE)
    change saltLiftC hw0 C encT (.ite guardE cRej cAcc) = _
    unfold saltLiftC
    dsimp only [reSampC, liftC]
    simp only [hqGuardS, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Comp.inlR, Comp.wk1]
    rw [inlR_renameM_symm, inlR_renameM_symm]
    rfl
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp) := fits_fsPrimAnsCap hWin hℓ hW
  have hqSaltArgD : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) saltArgD = true := by
    rw [qFree_salt_eq_slot]
    dsimp only [saltArgD, Expr.wkTop1, qFree]
    rw [qFree_renameM_eq]; rfl
  rw [hDecEq]
  dsimp only [exactX]
  have hPrfDX : exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) prfQryD ρ_dec ≤ 2 ^ 20 := by
    dsimp only [prfQryD, saltArgD]
    rw [saltLiftC_bind_ret_letE_prfQuery hw0 C encT _ _ hqSaltArgD]
    dsimp only [exactX]
    have hex0 : exprExtra (saltE ℓ Pt C encT w)
        (.letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))))
        ρ_dec = 0 := rfl
    rw [hex0, Nat.zero_add]
    refine csSup_image_le_of_bdd (hfin _) _ (2 ^ 20) (fun s0 _ => ?_)
    have hq := saltPrfQC_queryX_chal_le (ℓ := ℓ) (Pt := Pt) (n := n) hw0 C encT s0
    change 0 + (saltEC ℓ Pt C encT w hw0 n).queryX (.inl (.inr (.inr ()))) s0 ≤ 2 ^ 20
    omega
  have hAccX : exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
      (saltEC ℓ Pt C encT w hw0 n) acceptC ρ_dec ≤
      2 ^ 20 + (340 * cap + 2000 * ℓ + 2 ^ 27) := by
    dsimp only [acceptC, exactX]
    refine Nat.add_le_add hPrfDX ?_
    refine csSup_image_le_of_bdd (hfin _) _ _ (fun mk hmk => ?_)
    have hvMk : ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk := by
      dsimp only [prfQryD, saltArgD] at hmk
      rw [saltLiftC_bind_ret_letE_prfQuery hw0 C encT _ _ hqSaltArgD] at hmk
      dsimp only [wireEval] at hmk
      obtain ⟨s0, _, hy⟩ := mem_gsupp_bind hmk
      exact valFitsW_of_fsSaltPadA (ℓ := ℓ) (Pt := Pt) (n := n) (C := C) (encT := encT) (hw := hw0)
        hWin.1 hcapP (saltChalTag ℓ Pt C encT w hw0) s0 mk (gsupp_query_inr_subset _ _ _ hy)
    exact hDecRetX mk hvMk
  have hBrSup : sSup ((fun b : (Ty.bool : Ty (atomicSig ℓ Pt)).denote =>
      exprExtra (saltE ℓ Pt C encT w) (.var .zero) (.cons b ρ_dec) +
        if b then exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (saltEC ℓ Pt C encT w hw0 n) rejectC.wk1 (.cons b ρ_dec)
        else exactX (fsSaltPadA ℓ Pt C encT w hw0 n) (saltE ℓ Pt C encT w)
          (saltEC ℓ Pt C encT w hw0 n) acceptC.wk1 (.cons b ρ_dec)) ''
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n)
        (wireEval (saltLiftE hw0 C encT guardE) ρ_dec)) ≤
      2 ^ 20 + (340 * cap + 2000 * ℓ + 2 ^ 27) := by
    refine csSup_image_le_of_bdd (hfin _) _ _ (fun b _ => ?_)
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [exprExtra, Comp.wk1]
      rw [Nat.zero_add, exactX_renameM_eq _ _ _ (fun ⦃_⦄ v => .succ v) acceptC (fun _ _ => rfl)]
      exact hAccX
    · simp only [↓reduceIte]
      dsimp only [exprExtra, Comp.wk1]
      rw [exactX_renameM_eq _ _ _ (fun ⦃_⦄ v => .succ v) rejectC (fun _ _ => rfl)]
      dsimp only [rejectC, exactX, exprExtra]
      omega
  exact (Nat.add_le_add hGuardX hBrSup).trans (by omega)


private theorem noLoopQE_renameM {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey) :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (atomicFsOps ℓ Pt C encT) Γ t),
      noLoopQE C encT (e.renameM ξ) = noLoopQE C encT e
  | _, _, _, _, .var _ | _, _, _, _, .unit | _, _, _, _, .bool _
  | _, _, _, _, .nat _ | _, _, _, _, .none | _, _, _, _, .nil => rfl
  | _, _, _, ξ, .mulK _ a | _, _, _, ξ, .divK _ a | _, _, _, ξ, .modK _ a
  | _, _, _, ξ, .not a | _, _, _, ξ, .fst a | _, _, _, ξ, .snd a
  | _, _, _, ξ, .inl a | _, _, _, ξ, .inr a | _, _, _, ξ, .some a
  | _, _, _, ξ, .len a | _, _, _, ξ, .tconst a | _, _, _, ξ, .op _ a =>
      noLoopQE_renameM C encT ξ a
  | _, _, _, ξ, .letE a b => by
      dsimp only [Expr.renameM, noLoopQE]
      rw [noLoopQE_renameM C encT ξ a, noLoopQE_renameM C encT (liftRen ξ) b]
  | _, _, _, ξ, .add a b | _, _, _, ξ, .sub a b | _, _, _, ξ, .lt a b
  | _, _, _, ξ, .eqN a b | _, _, _, ξ, .and a b | _, _, _, ξ, .pair a b
  | _, _, _, ξ, .cons a b | _, _, _, ξ, .take a b | _, _, _, ξ, .appendL _ a b
  | _, _, _, ξ, .tget a b => by
      dsimp only [Expr.renameM, noLoopQE]
      rw [noLoopQE_renameM C encT ξ a, noLoopQE_renameM C encT ξ b]
  | _, _, _, ξ, .ite c a b | _, _, _, ξ, .tset c a b => by
      dsimp only [Expr.renameM, noLoopQE]
      rw [noLoopQE_renameM C encT ξ c, noLoopQE_renameM C encT ξ a, noLoopQE_renameM C encT ξ b]
  | _, _, _, ξ, .caseOpt c a b => by
      dsimp only [Expr.renameM, noLoopQE]
      rw [noLoopQE_renameM C encT ξ c, noLoopQE_renameM C encT ξ a,
        noLoopQE_renameM C encT (liftRen ξ) b]
  | _, _, _, ξ, .caseSum c a b => by
      dsimp only [Expr.renameM, noLoopQE]
      rw [noLoopQE_renameM C encT ξ c, noLoopQE_renameM C encT (liftRen ξ) a,
        noLoopQE_renameM C encT (liftRen ξ) b]
  | _, _, _, ξ, .findB K a b => by
      change qFree (fsTblAdv ℓ Pt C encT SaltPrfG) ((Expr.findB K a b).renameM ξ) = _
      exact qFree_renameM_eq _ ξ _
  | _, _, _, ξ, .anyB K a b => by
      change qFree (fsTblAdv ℓ Pt C encT SaltPrfG) ((Expr.anyB K a b).renameM ξ) = _
      exact qFree_renameM_eq _ ξ _
  | _, _, _, ξ, .mapB K a b => by
      change qFree (fsTblAdv ℓ Pt C encT SaltPrfG) ((Expr.mapB K a b).renameM ξ) = _
      exact qFree_renameM_eq _ ξ _
  | _, _, _, ξ, .foldrB K a b c => by
      change qFree (fsTblAdv ℓ Pt C encT SaltPrfG) ((Expr.foldrB K a b c).renameM ξ) = _
      exact qFree_renameM_eq _ ξ _

private theorem noLoopQE_letE {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (x : Expr (atomicFsOps ℓ Pt C encT) Γ a) (y : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) b) :
    noLoopQE C encT (.letE x y) = (noLoopQE C encT x && noLoopQE C encT y) := rfl

private theorem noLoopQE_pair {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (x : Expr (atomicFsOps ℓ Pt C encT) Γ a) (y : Expr (atomicFsOps ℓ Pt C encT) Γ b) :
    noLoopQE C encT (.pair x y) = (noLoopQE C encT x && noLoopQE C encT y) := rfl

private theorem noLoopQE_inl {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (x : Expr (atomicFsOps ℓ Pt C encT) Γ a) :
    noLoopQE C encT (Expr.inl (u := b) x) = noLoopQE C encT x := rfl

private theorem noLoopQE_inr {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (x : Expr (atomicFsOps ℓ Pt C encT) Γ b) :
    noLoopQE C encT (Expr.inr (t := a) x) = noLoopQE C encT x := rfl

private theorem noLoopQE_some {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (x : Expr (atomicFsOps ℓ Pt C encT) Γ a) :
    noLoopQE C encT (Expr.some x) = noLoopQE C encT x := rfl

private theorem noLoopQE_aeadKEncExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    noLoopQE C encT (aeadKEncExpr ℓ Pt C encT idOf) = true := rfl

private theorem noLoopQE_aeadKDecExpr {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    noLoopQE C encT (aeadKDecExpr ℓ Pt C encT idOf) = true := rfl

private theorem wireEval_ite_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    (b : Expr O Γ .bool) (c d : Comp O I Γ t) (ρ : Env Γ) :
    wireEval (.ite b c d) ρ = if b.eval ρ then wireEval c ρ else wireEval d ρ := rfl

private theorem wireEval_bind_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {a b : Ty S}
    (c : Comp O I Γ a) (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.bind c k) ρ = (wireEval c ρ >>= fun x => wireEval k (.cons x ρ)) := rfl

private theorem mem_gsupp_bind_snd_var {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I} {Γ : List (Ty S)} {a b : Ty S}
    {c : Comp O I Γ a} {v : Var Γ b} {ρ : Env Γ} {y : a.denote × b.denote}
    (hy : y ∈ gsupp I A (wireEval (.bind c (.bind (Comp.ret (I := I) (.var v)).wk1
      (.ret (.pair (.var (.succ .zero)) (.var .zero))))) ρ)) :
    y.2 = ρ.get v := by
  obtain ⟨x, _, h1⟩ := mem_gsupp_bind hy
  obtain ⟨z, hz, h2⟩ := mem_gsupp_bind h1
  cases mem_gsupp_pure hz
  cases mem_gsupp_pure h2
  rfl

private theorem realBrE_post_of_ct {ℓ w n_red B : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    (realCtE : Expr (atomicFsOps ℓ Pt C encT)
      (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])
      wireSaltCtT)
    (hnoCt : noLoopQE C encT realCtE = true)
    (hqRealCt : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) realCtE = false)
    (hCtOK : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotSiteD ℓ Pt C encT w hw0 n_red)
      (fun (ρ' : Env (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])) => SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1)
      (slotLiftE hw0 C encT realCtE)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) B)
    (mk : derivedMsgKeysT.denote)
    (am : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (PlainT (ℓ := ℓ) (Pt := Pt)).denote)
    (st : (saltStAT ℓ Pt).denote) (qv : (slotOtccaCodec ℓ Pt).Q.denote)
    (hmk : ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk)
    (ham : ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) am)
    (hst : ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) st)
    (hqv : ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q qv)
    (hadB : SlotAdBound (sessSendMaxSlot ℓ) am.1)
    (v : (saltReplyAT ℓ Pt).denote × (saltStAT ℓ Pt).denote)
    (hv : v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (saltLiftE hw0 C encT
        (.pair (.inl (.some realCtE))
          (.pair (.fst (.var (.succ (.succ .zero))))
            (.some (.pair (.fst (.var (.succ .zero))) realCtE)))))
        (.cons mk (.cons am (.cons st (.cons qv .nil)))))) :
    ChalBound v.2.2 := by
  have hno : noLoopQE C encT
      (.pair (.inl (.some realCtE))
        (.pair (.fst (.var (.succ (.succ .zero))))
          (.some (.pair (.fst (.var (.succ .zero))) realCtE))) :
        Expr (atomicFsOps ℓ Pt C encT) _ (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) = true := by
    rw [noLoopQE_pair, noLoopQE_inl, noLoopQE_some, noLoopQE_pair, noLoopQE_some, noLoopQE_pair, hnoCt]
    rfl
  have hvSlot : v ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (slotLiftE hw0 C encT
        (.pair (.inl (.some realCtE))
          (.pair (.fst (.var (.succ (.succ .zero))))
            (.some (.pair (.fst (.var (.succ .zero))) realCtE)))))
        (.cons mk (.cons am (.cons st (.cons qv .nil))))) :=
    Eq.mp (congrArg (v ∈ ·)
      (gsupp_and_exactX_saltLiftE_eq_slotLiftE (n := n_red) hw0 C encT _ hno _).1) hv
  let P_r : Env (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) → Prop :=
    fun ρ' => SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1
  have hRepOK : SessOK (t := saltReplyAT ℓ Pt) w (aEnc ℓ Pt)
      (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotSiteD ℓ Pt C encT w hw0 n_red) P_r (slotLiftE hw0 C encT (.inl (.some realCtE)))
      (fun _ _ => True) B := by
    rw [slotLiftE_inl_eq hw0 C encT _ (by dsimp only [qFree]; rw [hqRealCt])]
    exact (SessOK.bind (b := saltReplyAT ℓ Pt) (Qb := fun _ _ => True)
      (slotLiftE_some hw0 C encT (by dsimp only [qFree]; rw [hqRealCt])
        (hCtOK.conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
      (SessOK.ret _ _ (e := .inl (.var .zero)) (Q := fun _ _ => True)
        (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hAdVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotSiteD ℓ Pt C encT w hw0 n_red) P_r (slotLiftE hw0 C encT (.fst (.var (.succ .zero))))
      (fun _ ad => SlotAdBound (sessSendMaxSlot ℓ) ad) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => trivial)
      (fun ρ' hp _ => by dsimp only [P_r] at ρ' hp; cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hp)
      (fun _ _ _ => le_refl 0)
  have hBVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotSiteD ℓ Pt C encT w hw0 n_red) P_r
      (slotLiftE hw0 C encT (.fst (.var (.succ (.succ .zero))) : Expr _ _ .bool))
      (fun _ _ => True) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
  have hPairCh := slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hAdVar hCtOK
  have hSomeCh := slotLiftE_some hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hPairCh
  have hNewSt := slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hBVar hSomeCh
  have hAll := slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqRealCt]; rfl) hRepOK hNewSt
  have hPost := hAll.post
    (.cons mk (.cons am (.cons st (.cons qv .nil))))
    hadB ⟨hmk, ham, hst, hqv, trivial⟩ v hvSlot
  rcases v with ⟨_, b', ch'⟩
  cases ch' with
  | none => trivial
  | some p => exact hPost.2.2 p rfl

private theorem decPairE_post_of_ke {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    (decKE_E : Expr (atomicFsOps ℓ Pt C encT)
      (derivedMsgKeysT :: [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])
      (.opt PlainT))
    (hnoKE : noLoopQE C encT decKE_E = true)
    (hqDecKE_L : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) decKE_E = false)
    (mk : derivedMsgKeysT.denote)
    (ac : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
    (st : (saltStAT ℓ Pt).denote) (qv : (slotOtccaCodec ℓ Pt).Q.denote)
    (v : (saltReplyAT ℓ Pt).denote × (saltStAT ℓ Pt).denote)
    (hv : v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (saltLiftE hw0 C encT
        (.pair (.inr decKE_E) (.var (.succ (.succ .zero)))))
        (.cons mk (.cons ac (.cons st (.cons qv .nil)))))) :
    v.2 = st := by
  have hnoD : noLoopQE C encT
      (.pair (.inr decKE_E) (.var (.succ (.succ .zero))) :
        Expr (atomicFsOps ℓ Pt C encT) _ (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))) = true := by
    rw [noLoopQE_pair, noLoopQE_inr, hnoKE]
    rfl
  have hvSlot : v ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (slotLiftE hw0 C encT
        (.pair (.inr decKE_E) (.var (.succ (.succ .zero)))))
        (.cons mk (.cons ac (.cons st (.cons qv .nil))))) :=
    Eq.mp (congrArg (v ∈ ·)
      (gsupp_and_exactX_saltLiftE_eq_slotLiftE (n := n_red) hw0 C encT _ hnoD _).1) hv
  rw [Computational.Proofs.WordRAM.Session.FsSimSlotOps.slotLiftE_pair_eq hw0 C encT _ _
    (by dsimp only [qFree]; rw [hqDecKE_L]; rfl)] at hvSlot
  exact mem_gsupp_bind_snd_var (v := .succ (.succ .zero)) hvSlot

private theorem realCtE_sessOK {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let Γ_mk : List (Ty (atomicSig ℓ Pt)) :=
      derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let realCtE : Expr (atomicFsOps ℓ Pt C encT) Γ_mk wireSaltCtT :=
      .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
        (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf))
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotSiteD ℓ Pt C encT w hw0 n_red)
      (fun (ρ' : Env (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])) => SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1)
      (slotLiftE hw0 C encT realCtE)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (20000 * ℓ + 2 ^ 28) := by
  intro Γ_mk realCtE
  have hqRealCt : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) realCtE = false := by
    dsimp only [realCtE, Expr.wkTop1, qFree]
    rw [qFree_renameM_eq]
    rfl
  let P_r : Env Γ_mk → Prop := fun ρ' =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1
  dsimp only [realCtE]
  rw [slotLiftE_letE_eq hw0 C encT _ _ hqRealCt, slotLiftE_wkTop1 hw0 C encT]
  have hArg : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotSiteD ℓ Pt C encT w hw0 n_red) P_r
      (slotLiftE hw0 C encT (.pair (.var .zero)
        (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
      (fun _ x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl
      (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩⟩)
      (fun ρ' hp _ => by dsimp only [P_r, Γ_mk] at ρ' hp; cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hp)
      (fun _ _ _ => le_refl 0)
  have hK := sessOK_wkTop1
    (a := .prod derivedMsgKeysT (.prod slotAdT PlainT))
    (t := wireSaltCtT)
    (P := fun x : (Ty.prod derivedMsgKeysT (.prod slotAdT PlainT)).denote =>
      SlotAdBound (sessSendMaxSlot ℓ) x.2.1)
    (Q := fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (Γ := Γ_mk)
    ((slotLiftE_aeadKEncExpr_ok (n := n_red) (qep := qep) (q := q)
      hWin hw0 (ptBitsOf_spec hPtFixed).1 (ptBitsOf_spec hPtFixed).2
      hℓ hWRAM C encT idOf).conseq
      (fun _ h => h)
      (fun _ _ _ h => by dsimp only [WireSaltCtBound, fsSlotAnsCap] at h ⊢; omega) le_rfl)
  exact (SessOK.bind (b := wireSaltCtT) (Qb := fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct)
    hArg (hK.conseq (fun _ h => h.2) (fun _ _ _ h => h) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem saltLiftC_ite_true {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ t)
    (hb : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) b = true) :
    saltLiftC hw0 C encT (.ite b c₁ c₂) =
      .ite b (saltLiftC hw0 C encT c₁) (saltLiftC hw0 C encT c₂) := by
  unfold saltLiftC
  dsimp only [reSampC, liftC]
  simp only [hb, ↓reduceIte]
  rfl

private theorem saltLiftC_ite_false {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool)
    (c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ t)
    (hb : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) b = false) :
    saltLiftC hw0 C encT (.ite b c₁ c₂) =
      .bind (saltLiftE hw0 C encT b)
        (.ite (.var .zero) (saltLiftC hw0 C encT c₁).wk1 (saltLiftC hw0 C encT c₂).wk1) := by
  unfold saltLiftC saltLiftE
  dsimp only [reSampC, liftC]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  dsimp only [Comp.inlR, Comp.wk1]
  rw [inlR_renameM_symm, inlR_renameM_symm]

private theorem saltLiftC_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ a)
    (k : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) (a :: Γ) b) :
    saltLiftC hw0 C encT (.bind c k) = .bind (saltLiftC hw0 C encT c) (saltLiftC hw0 C encT k) := rfl

private theorem saltLiftC_ret {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    saltLiftC hw0 C encT (.ret e) = saltLiftE hw0 C encT e := rfl

private theorem saltLiftC_caseSum_true {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b))
    (cl : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) (a :: Γ) t)
    (cr : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) (b :: Γ) t)
    (he : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) e = true) :
    saltLiftC hw0 C encT (.caseSum e cl cr) =
      .caseSum e (saltLiftC hw0 C encT cl) (saltLiftC hw0 C encT cr) := by
  unfold saltLiftC
  dsimp only [reSampC, liftC]
  simp only [he, ↓reduceIte]
  rfl

private theorem enc_case_chalBound {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (prfQryS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] derivedMsgKeysT)
    (idealSampS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]) wireSaltCtT)
    (realBrS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      (derivedMsgKeysT :: [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)))
    (am : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (PlainT (ℓ := ℓ) (Pt := Pt)).denote)
    (st st' : (saltStAT ℓ Pt).denote) (qv : (slotOtccaCodec ℓ Pt).Q.denote)
    (o : Option wireSaltCtT.denote)
    (hadB : SlotAdBound (sessSendMaxSlot ℓ) am.1)
    (hChal : ChalBound st.2)
    (hrok : (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ 48 * ℓ + 2 ^ 23)
    (hreal : ∀ mk,
      mk ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
        (wireEval prfQryS (.cons am (.cons (false, none) (.cons qv .nil)))) →
      ((Sum.inl o : (saltReplyAT ℓ Pt).denote), st') ∈
        gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
          (wireEval realBrS (.cons mk (.cons am (.cons (false, none) (.cons qv .nil))))) →
      ChalBound st'.2)
    (hv : ((Sum.inl o : (saltReplyAT ℓ Pt).denote), st') ∈
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
        (wireEval
          (.ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true))
            (.ret (.pair (.inl .none) (.var (.succ .zero))))
            (.bind prfQryS (.ite (.fst (.var (.succ (.succ .zero))))
              (.bind idealSampS (.ret (.pair (.inl (.some (.var .zero)))
                (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                  (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero)))))))
              realBrS)))
          (.cons am (.cons st (.cons qv .nil))))) :
    ChalBound st'.2 := by
  rcases st with ⟨b_st, ch_st⟩
  cases ch_st with
  | some p =>
      rw [wireEval_ite_eq] at hv
      dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hv
      simp only [↓reduceIte] at hv
      cases mem_gsupp_pure hv
      exact hChal
  | none =>
      rw [wireEval_ite_eq] at hv
      dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hv
      simp only [Bool.false_eq_true, ↓reduceIte] at hv
      rw [wireEval_bind_eq] at hv
      obtain ⟨mk, hmk0, hbr⟩ := mem_gsupp_bind hv
      cases b_st
      · rw [wireEval_ite_eq] at hbr
        dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hbr
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        exact hreal mk hmk0 hbr
      · rw [wireEval_ite_eq] at hbr
        dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hbr
        simp only [↓reduceIte] at hbr
        rw [wireEval_bind_eq] at hbr
        obtain ⟨ctI, _, hbr2⟩ := mem_gsupp_bind hbr
        cases mem_gsupp_pure hbr2
        dsimp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ] at hrok ⊢
        have hlen := encode_wireSaltCtOfV_len ctI
        rw [Option.map_some, encode_option_some_len, hlen] at hrok
        refine ⟨hadB, ?_⟩
        dsimp only [WireSaltCtBound, fsSlotAnsCap] at hrok ⊢
        omega

private theorem dec_case_chalBound {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (guardC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] .bool)
    (prfQryS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] derivedMsgKeysT)
    (decPairC : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      (derivedMsgKeysT :: [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)))
    (ac : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote)
    (st st' : (saltStAT ℓ Pt).denote) (qv : (slotOtccaCodec ℓ Pt).Q.denote)
    (o : Option (Plain ℓ))
    (hChal : ChalBound st.2)
    (hdec : ∀ mk,
      ((Sum.inr o : (saltReplyAT ℓ Pt).denote), st') ∈
        gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
          (wireEval decPairC (.cons mk (.cons ac (.cons st (.cons qv .nil))))) →
      st' = st)
    (hv : ((Sum.inr o : (saltReplyAT ℓ Pt).denote), st') ∈
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
        (wireEval
          (.bind guardC
            (.ite (.var .zero)
              (Comp.ret (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero)))).wk1
              (Comp.bind prfQryS decPairC).wk1))
          (.cons ac (.cons st (.cons qv .nil))))) :
    ChalBound st'.2 := by
  rw [wireEval_bind_eq] at hv
  obtain ⟨bG, _, hvG⟩ := mem_gsupp_bind hv
  cases bG
  · rw [wireEval_ite_eq] at hvG
    dsimp only [Expr.eval, Env.get_cons_zero] at hvG
    simp only [Bool.false_eq_true, ↓reduceIte] at hvG
    dsimp only [Comp.wk1] at hvG
    rw [wireEval_renameM_eq (fun ⦃_⦄ v => .succ v) _ (fun _ _ => rfl), wireEval_bind_eq] at hvG
    obtain ⟨mk, _, hvD⟩ := mem_gsupp_bind hvG
    rw [hdec mk hvD]
    exact hChal
  · rw [wireEval_ite_eq] at hvG
    dsimp only [Expr.eval, Env.get_cons_zero] at hvG
    simp only [↓reduceIte] at hvG
    dsimp only [Comp.wk1] at hvG
    rw [wireEval_renameM_eq (fun ⦃_⦄ v => .succ v) _ (fun _ _ => rfl)] at hvG
    cases mem_gsupp_pure hvG
    exact hChal


private def lSaltAtomicHandleC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
  (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).handle

private theorem wireEval_lSaltHandle_enc_eq {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    let Γ_encS : List (Ty (atomicSig ℓ Pt)) :=
      [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
    let Γ_mkS : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_encS
    let saltArgS : Expr (atomicFsOps ℓ Pt C encT) Γ_encS BV256 :=
      .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
    let prfQryS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_encS derivedMsgKeysT :=
      saltLiftC hw0 C encT (.bind (.ret saltArgS)
        (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
    let idealSampS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_mkS wireSaltCtT :=
      saltLiftC hw0 C encT (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
        (Γ := .base .msgKey :: .prod (slotAdTy Pt ℓ) (.base .plain) :: saltRedStTy (Pt := Pt) ℓ ::
          [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])
        (CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC C clampedProtoSignalCodec
          ℓ encT idOf 1 1 (.fst (.var (.succ .zero)))))
    let realCtS : Expr (atomicFsOps ℓ Pt C encT) Γ_mkS wireSaltCtT :=
      .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
        (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT idOf))
    ∀ (st : (saltStAT ℓ Pt).denote)
      (a : ℕ × CryptoGames.SM.Construction.Header Pt ×
        CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
      (m : Plain ℓ),
    wireEval (I := saltPadI ℓ Pt C encT w hw0)
      (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf))
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil)) =
    wireEval (I := saltPadI ℓ Pt C encT w hw0)
      (.ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true))
        (.ret (.pair (.inl .none) (.var (.succ .zero))))
        (.bind prfQryS (.ite (.fst (.var (.succ (.succ .zero))))
          (.bind idealSampS (.ret (.pair (.inl (.some (.var .zero)))
            (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero)))))))
          (saltLiftE hw0 C encT (.pair (.inl (.some realCtS))
            (.pair (.fst (.var (.succ (.succ .zero))))
              (.some (.pair (.fst (.var (.succ .zero))) realCtS))))))))
      (.cons (slotAdV a, m)
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil))) := by
  intro Γ_encS Γ_mkS saltArgS prfQryS idealSampS realCtS st a m
  let cNone : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_encS
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ret (.pair (.inl .none) (.var (.succ .zero)))
  let cIdealS : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_mkS wireSaltCtT :=
    compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
      (Γ := .base .msgKey :: .prod (slotAdTy Pt ℓ) (.base .plain) :: saltRedStTy (Pt := Pt) ℓ ::
        [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])
      (CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC C clampedProtoSignalCodec
        ℓ encT idOf 1 1 (.fst (.var (.succ .zero))))
  let cPrfS : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_encS derivedMsgKeysT :=
    .bind (.ret saltArgS)
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero)))
  let cIdealBr : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_mkS
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .bind cIdealS (.ret (.pair (.inl (.some (.var .zero)))
      (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
        (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero))))))
  let cRealBr : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_mkS
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ret (.pair (.inl (.some realCtS))
      (.pair (.fst (.var (.succ (.succ .zero))))
        (.some (.pair (.fst (.var (.succ .zero))) realCtS))))
  let cEncRaw : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt) Γ_encS
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true))
      cNone (.bind cPrfS (.ite (.fst (.var (.succ (.succ .zero)))) cIdealBr cRealBr))
  let cDecRaw : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
      (lSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1
        (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))
  have hHdlInner :
      lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf =
      Comp.caseSum (t := .prod slotAdT PlainT) (u := .prod slotAdT wireSaltCtT)
        (v := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
        (.var (.succ .zero)) cEncRaw cDecRaw := rfl
  have hEncLift :
      saltLiftC hw0 C encT cEncRaw =
      .ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true))
        (.ret (.pair (.inl .none) (.var (.succ .zero))))
        (.bind prfQryS (.ite (.fst (.var (.succ (.succ .zero))))
          (.bind idealSampS (.ret (.pair (.inl (.some (.var .zero)))
            (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero)))))))
          (saltLiftE hw0 C encT (.pair (.inl (.some realCtS))
            (.pair (.fst (.var (.succ (.succ .zero))))
              (.some (.pair (.fst (.var (.succ .zero))) realCtS))))))) := by
    dsimp only [cEncRaw]
    rw [saltLiftC_ite_true hw0 C encT _ _ _ rfl]
    dsimp only [cNone, cIdealBr, cRealBr]
    rw [show saltLiftC hw0 C encT (.ret (.pair (.inl .none) (.var (.succ .zero)))) =
          .ret (.pair (.inl .none) (.var (.succ .zero))) from rfl,
        saltLiftC_bind (c := cPrfS), saltLiftC_ite_true hw0 C encT _ _ _ rfl,
        saltLiftC_bind (c := cIdealS),
        show saltLiftC hw0 C encT (.ret (.pair (.inl (.some (.var .zero)))
          (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
            (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero)))))) =
          .ret (.pair (.inl (.some (.var .zero)))
            (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero))))) from rfl,
        saltLiftC_ret]
  have hHdlEq :
      saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf) =
      Comp.caseSum (t := .prod slotAdT PlainT) (u := .prod slotAdT wireSaltCtT)
        (v := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
        (.var (.succ .zero)) (saltLiftC hw0 C encT cEncRaw) (saltLiftC hw0 C encT cDecRaw) :=
    (congrArg (saltLiftC hw0 C encT) hHdlInner).trans (saltLiftC_caseSum_true hw0 C encT _ _ _ rfl)
  have h1 := congrArg (fun cm => wireEval (I := saltPadI ℓ Pt C encT w hw0) cm
    (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil))) hHdlEq
  have h2 :
      wireEval (I := saltPadI ℓ Pt C encT w hw0)
        (Comp.caseSum (t := .prod slotAdT PlainT) (u := .prod slotAdT wireSaltCtT)
          (v := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
          (.var (.succ .zero)) (saltLiftC hw0 C encT cEncRaw) (saltLiftC hw0 C encT cDecRaw))
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil)) =
      wireEval (I := saltPadI ℓ Pt C encT w hw0)
        (saltLiftC hw0 C encT cEncRaw)
        (.cons (slotAdV a, m)
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil))) := rfl
  have h3 := congrArg (fun cm => wireEval (I := saltPadI ℓ Pt C encT w hw0) cm
    (.cons (slotAdV a, m)
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil)))) hEncLift
  exact (h1.trans h2).trans h3


set_option linter.constructorNameAsVariable false in
private theorem static_lSaltEnc_chalBound {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    (a : ℕ × CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (m : Plain ℓ) (st st' : (saltStAT ℓ Pt).denote) (o : Option wireSaltCtT.denote)
    (hqf : slotQueryFit ℓ n_red (.inl (a, m)))
    (hqvFit : ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))))
    (hChal : ChalBound st.2)
    (hrok : (BitCodec.encode (o.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    (hv0 : ((Sum.inl o : (saltReplyAT ℓ Pt).denote), st') ∈
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
        (wireEval (I := saltPadI ℓ Pt C encT w hw0)
          (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB)))
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) .nil)))) :
    ChalBound st'.2 := by
  have hcapPRed : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hWRAM
  have hadB := slotQueryFit_enc_bound a m hqf
  let Γ_encS : List (Ty (atomicSig ℓ Pt)) :=
    [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
  let Γ_mkS : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_encS
  let saltArgS : Expr (atomicFsOps ℓ Pt C encT) Γ_encS BV256 :=
    .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
  let prfQryS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_encS derivedMsgKeysT :=
    saltLiftC hw0 C encT (.bind (.ret saltArgS)
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
  let idealSampS : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ_mkS wireSaltCtT :=
    saltLiftC hw0 C encT (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
      (Γ := .base .msgKey :: .prod (slotAdTy Pt ℓ) (.base .plain) :: saltRedStTy (Pt := Pt) ℓ ::
        [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])
      (CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC C clampedProtoSignalCodec
        ℓ encT (idsOf idA idB) 1 1 (.fst (.var (.succ .zero)))))
  let realCtS : Expr (atomicFsOps ℓ Pt C encT) Γ_mkS wireSaltCtT :=
    .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
      (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT (idsOf idA idB)))
  have hnoCt : noLoopQE C encT realCtS = true := by
    dsimp only [realCtS, Expr.wkTop1]
    rw [noLoopQE_letE, noLoopQE_renameM, noLoopQE_aeadKEncExpr]
    rfl
  have hqRealCt : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) realCtS = false := by
    dsimp only [realCtS, Expr.wkTop1, qFree]
    rw [qFree_renameM_eq]
    rfl
  have hCtOK := realCtE_sessOK (n_red := n_red) (qep := qep) (q := q)
    hWin hw0 hPtFixed hℓ hWRAM C encT (idsOf idA idB)
  have hWeq := wireEval_lSaltHandle_enc_eq hw0 C encT (idsOf idA idB) st a m
  have hv1 := Eq.mp (congrArg (((Sum.inl o : (saltReplyAT ℓ Pt).denote), st') ∈
    gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red) ·) hWeq) hv0
  refine enc_case_chalBound (n_red := n_red) hw0 C encT prfQryS idealSampS
    (saltLiftE hw0 C encT (.pair (.inl (.some realCtS))
      (.pair (.fst (.var (.succ (.succ .zero))))
        (.some (.pair (.fst (.var (.succ .zero))) realCtS)))))
    (slotAdV a, m) st st' ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m))) o hadB hChal
    (by dsimp only [fsSlotAnsCap] at hrok; exact hrok)
    (fun mk hmk0 => realBrE_post_of_ct (n_red := n_red) hw0 C encT realCtS hnoCt hqRealCt hCtOK
      mk (slotAdV a, m) (false, none) ((slotOtccaCodec ℓ Pt).qenc (.inl (a, m)))
      (by
        have hqSAS : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) saltArgS = true := by
          rw [qFree_salt_eq_slot]
          dsimp only [saltArgS, Expr.wkTop1, qFree]
          rw [qFree_renameM_eq]; rfl
        dsimp only [prfQryS, saltArgS] at hmk0
        rw [saltLiftC_bind_ret_letE_prfQuery hw0 C encT _ _ hqSAS] at hmk0
        dsimp only [wireEval] at hmk0
        obtain ⟨s0, _, hy0⟩ := mem_gsupp_bind hmk0
        exact valFitsW_of_fsSaltPadA (ℓ := ℓ) (Pt := Pt) (n := n_red) (C := C)
          (encT := encT) (hw := hw0) hWin.1 hcapPRed (saltChalTag ℓ Pt C encT w hw0)
          s0 mk (gsupp_query_inr_subset _ _ _ hy0))
      hqvFit ⟨trivial, trivial⟩ hqvFit hadB ((Sum.inl o : (saltReplyAT ℓ Pt).denote), st'))
    hv1



private def lSaltDecGuardE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (atomicFsOps ℓ Pt C encT)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] .bool :=
  let Γ_sw : List (Ty (saltWireSig Pt ℓ)) := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: saltRedStTy (Pt := Pt) ℓ ::
    [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]
  let eqChSw := eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
  let eqSaltSw := eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.snd (.snd (.var .zero)))
    (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)))
  compilePureExpr (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) (Γ := Γ_sw)
    (orE C clampedProtoSignalCodec ℓ encT idOf 1
      (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)
      (.not eqSaltSw))

private def lSaltDecKE_E {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    Expr (atomicFsOps ℓ Pt C encT)
      (derivedMsgKeysT :: [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])
      (.opt PlainT) :=
  .letE (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
    (Expr.wkTop1 (aeadKDecExpr ℓ Pt C encT idOf))

private def lSaltDecPrfQryS {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) :
    Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] derivedMsgKeysT :=
  let saltArgD : Expr (atomicFsOps ℓ Pt C encT)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] BV256 :=
    .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
  saltLiftC hw0 C encT (.bind (.ret saltArgD)
    (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))

private theorem lSaltDecGuardE_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (fsTblAdv ℓ Pt C encT SaltPrfG) (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf) = false := by
  let Γ_sw : List (Ty (saltWireSig Pt ℓ)) := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: saltRedStTy (Pt := Pt) ℓ ::
    [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]
  let eqChSw := eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
  let eqSaltSw := eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1 (Γ := Γ_sw)
    (.snd (.snd (.var .zero)))
    (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var .zero)))
  have hGuardEqSlot : lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf = slotCompileE C ℓ encT idOf
      (orE C clampedProtoSignalCodec ℓ encT idOf 1
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)
        (.not eqSaltSw)) := rfl
  have hqEqChL := qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)
    (.snd (.var (.succ .zero))) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))
  have hqOr1L : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)) =
      false := by
    dsimp only [orE, slotCompileE, compilePureExpr, qFree]
    change (true && (true && qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf eqChSw))) = false
    rw [hqEqChL]; rfl
  have hqGuardL : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf) = false := by
    rw [hGuardEqSlot]
    dsimp only [orE, slotCompileE, compilePureExpr, qFree]
    change (qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))) eqChSw)) && _) =
      false
    rw [hqOr1L]; rfl
  exact (qFree_salt_eq_slot C encT _).trans hqGuardL

private theorem lSaltDecKE_E_noLoopQE {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    noLoopQE C encT (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf) = true := by
  dsimp only [lSaltDecKE_E, Expr.wkTop1]
  rw [noLoopQE_letE, noLoopQE_renameM, noLoopQE_aeadKDecExpr]
  rfl

private theorem lSaltDecKE_E_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf) = false := by
  have h : ∀ (a0 b0 c0 d0 e0 f0 : Bool), c0 = false →
      ((true && (true && true)) && ((a0 && b0) && (((c0 && d0) && e0) && f0))) = false := by
    intro _ _ c0 _ _ _ hc0; subst hc0; simp
  dsimp only [lSaltDecKE_E, Expr.wkTop1, qFree]
  rw [qFree_renameM_eq]
  exact h _ _ _ _ _ _ rfl

private theorem wireEval_caseSum_inr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t u v : Ty S}
    (e : Expr O Γ (.sum t u)) (c1 : Comp O I (t :: Γ) v) (c2 : Comp O I (u :: Γ) v)
    (ρ : Env Γ) (y : u.denote) (he : e.eval ρ = .inr y) :
    wireEval (.caseSum e c1 c2) ρ = wireEval c2 (.cons y ρ) := by
  dsimp only [wireEval]; rw [he]

private theorem wireEval_lSaltHandle_dec_eq {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (st : (saltStAT ℓ Pt).denote)
    (a : ℕ × CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32) :
    wireEval (I := saltPadI ℓ Pt C encT w hw0)
      (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf))
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil)) =
    wireEval (I := saltPadI ℓ Pt C encT w hw0)
      (.bind (saltLiftE hw0 C encT (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf))
        (.ite (.var .zero)
          (Comp.ret (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
            (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero)))).wk1
          (Comp.bind (lSaltDecPrfQryS (ℓ := ℓ) (Pt := Pt) hw0 C encT)
            (saltLiftE hw0 C encT (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
              (.pair (Expr.inr (t := .opt wireSaltCtT) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf))
                (.var (.succ (.succ .zero)))))).wk1))
      (.cons (slotAdV a, wireSaltCtV c)
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil))) := by
  let saltArgD : Expr (atomicFsOps ℓ Pt C encT)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] BV256 :=
    .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
  let cRej : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ret (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero)))
  let cAcc : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .bind (.bind (.ret saltArgD)
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
      (.ret (.pair (Expr.inr (t := .opt wireSaltCtT) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf))
        (.var (.succ (.succ .zero)))))
  let cDecRaw : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT wireSaltCtT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .ite (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf) cRej cAcc
  let cEncRaw : Comp (atomicFsOps ℓ Pt C encT) (saltPrfTargetIface ℓ Pt)
      [.prod slotAdT PlainT, saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q]
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf)
      (lSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1
        (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))
  have hHdlInner :
      lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf =
      Comp.caseSum (t := .prod slotAdT PlainT) (u := .prod slotAdT wireSaltCtT)
        (v := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
        (.var (.succ .zero)) cEncRaw cDecRaw := rfl
  have hDecLift :
      saltLiftC hw0 C encT cDecRaw =
      .bind (saltLiftE hw0 C encT (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT idOf))
        (.ite (.var .zero)
          (Comp.ret (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
            (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero)))).wk1
          (Comp.bind (lSaltDecPrfQryS (ℓ := ℓ) (Pt := Pt) hw0 C encT)
            (saltLiftE hw0 C encT (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
              (.pair (Expr.inr (t := .opt wireSaltCtT) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT idOf))
                (.var (.succ (.succ .zero)))))).wk1) := by
    dsimp only [cDecRaw]
    rw [saltLiftC_ite_false hw0 C encT _ cRej cAcc (lSaltDecGuardE_qFree (ℓ := ℓ) (Pt := Pt) C encT idOf)]
    dsimp only [cRej, cAcc, lSaltDecPrfQryS]
    rw [show saltLiftC hw0 C encT (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
          (.ret (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero)))) =
          .ret (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
            (.pair (Expr.inr (t := .opt wireSaltCtT) .none) (.var (.succ .zero))) from rfl,
        saltLiftC_bind, saltLiftC_ret]
  have hHdlEq :
      saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf) =
      Comp.caseSum (t := .prod slotAdT PlainT) (u := .prod slotAdT wireSaltCtT)
        (v := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
        (.var (.succ .zero)) (saltLiftC hw0 C encT cEncRaw) (saltLiftC hw0 C encT cDecRaw) :=
    (congrArg (saltLiftC hw0 C encT) hHdlInner).trans (saltLiftC_caseSum_true hw0 C encT _ _ _ rfl)
  have h1 := congrArg (fun cm => wireEval (I := saltPadI ℓ Pt C encT w hw0) cm
    (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil))) hHdlEq
  have h2 := wireEval_caseSum_inr (I := saltPadI ℓ Pt C encT w hw0)
    (.var (.succ .zero)) (saltLiftC hw0 C encT cEncRaw) (saltLiftC hw0 C encT cDecRaw)
    (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil))
    (slotAdV a, wireSaltCtV c) rfl
  have h3 := congrArg (fun cm => wireEval (I := saltPadI ℓ Pt C encT w hw0) cm
    (.cons (slotAdV a, wireSaltCtV c)
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil)))) hDecLift
  exact (h1.trans h2).trans h3

section IrredDecChal

attribute [local irreducible] lSaltDecGuardE lSaltDecKE_E lSaltDecPrfQryS lSaltAtomicHandleC

set_option linter.constructorNameAsVariable false in
private theorem static_lSaltDec_chalBound {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    (a : ℕ × CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
    (c : CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
    (st st' : (saltStAT ℓ Pt).denote) (o : Option (Plain ℓ))
    (hChal : ChalBound st.2)
    (hv0 : ((Sum.inr o : (saltReplyAT ℓ Pt).denote), st') ∈
      gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
        (wireEval (I := saltPadI ℓ Pt C encT w hw0)
          (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB)))
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) .nil)))) :
    ChalBound st'.2 := by
  have hWeq := wireEval_lSaltHandle_dec_eq (ℓ := ℓ) hw0 C encT (idsOf idA idB) st a c
  have hv1 := Eq.mp (congrArg (((Sum.inr o : (saltReplyAT ℓ Pt).denote), st') ∈
    gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red) ·) hWeq) hv0
  exact dec_case_chalBound (n_red := n_red) hw0 C encT
    (saltLiftE hw0 C encT (lSaltDecGuardE (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB)))
    (lSaltDecPrfQryS (ℓ := ℓ) (Pt := Pt) hw0 C encT)
    (saltLiftE hw0 C encT (t := .prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt))
      (.pair (Expr.inr (t := .opt wireSaltCtT) (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB)))
        (.var (.succ (.succ .zero)))))
    (slotAdV a, wireSaltCtV c) st st' ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c))) o hChal
    (fun mk => decPairE_post_of_ke (n_red := n_red) hw0 C encT
      (lSaltDecKE_E (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB))
      (lSaltDecKE_E_noLoopQE (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB))
      (lSaltDecKE_E_qFree (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB))
      mk (slotAdV a, wireSaltCtV c) st ((slotOtccaCodec ℓ Pt).qenc (.inr (a, c)))
      ((Sum.inr o : (saltReplyAT ℓ Pt).denote), st'))
    hv1

end IrredDecChal


section FsInstIrred

attribute [local irreducible]
  CryptoGames.Ratchet.LibsignalInst.lIds
  CryptoGames.AEAD.Costed.libsignalAeadKeyIndexedAd
  CryptoGames.Ratchet.LibsignalInst.lAeadK
  CryptoGames.Ratchet.LibsignalInst.lAeadR
  Computational.Proofs.ReductionDsl.FsAtomicBundles.fsCostedRedsBoundedWitness

private theorem fsCostedRedsInst_lSaltRed_eq {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) :
    (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT idOf qR).lSaltRed =
      fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf := by
  dsimp only [fsCostedRedsInst]
  split_ifs
  rfl

private theorem dynFsLSaltRedExt_eq_atomic {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) :
    dynFsLSaltRedExt (Pt := Pt) ℓ C encT = fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT := by
  dsimp only [dynFsLSaltRedExt]
  split_ifs
  rfl

private theorem fsLSaltRedAtomicExt_inst_eq {ℓ : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (idA idB : IdentityKey) :
    instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT) =
      fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) :=
  (congrArg (instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB)
    (dynFsLSaltRedExt_eq_atomic hℓ C encT).symm).trans
    ((dynFsLSaltRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB 1).trans
      (fsCostedRedsInst_lSaltRed_eq hℓ C encT (idsOf idA idB) 1))

private theorem dynFsLSaltRed_eq_Rdyn0 {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey) :
    fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT)) =
    fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT)
        (reSampR (fsSampFn ℓ Pt w hw0) (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT))) := by
  dsimp only [dynFsLSaltRed]
  exact congrArg (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0))
    ((congrArg (fun R => reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) R))
      (dynFsLSaltRedExt_eq_atomic hℓ C encT)).trans
      (reSampR_elimDynRed _ _ _))

end FsInstIrred

attribute [local irreducible]
  CryptoGames.Ratchet.LibsignalInst.lIds
  CryptoGames.Ratchet.LibsignalInst.lAeadK
  CryptoGames.Ratchet.LibsignalInst.lAeadR
  Computational.Proofs.ReductionDsl.FsAtomicBundles.fsCostedRedsBoundedWitness

private theorem noLIdsE_aeadKEncExprExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKEncExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKEncExprExt,
    Computational.Proofs.WordRAM.Session.DynIdBase.dynPartyIdKeyE,
    Computational.Proofs.WordRAM.Session.DynIdBase.dynIdKeyE, noLIdsE]
  simp only [noLIdsE_liftStaticE, Bool.and_self]

private theorem noLIdsE_aeadKDecExprExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKDecExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadKDecExprExt,
    Computational.Proofs.WordRAM.Session.DynIdBase.dynPartyIdKeyE,
    Computational.Proofs.WordRAM.Session.DynIdBase.dynIdKeyE, noLIdsE]
  simp only [noLIdsE_liftStaticE, Bool.and_self]

private theorem noLIdsE_aeadREncExprExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadREncExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadREncExprExt, noLIdsE]
  rw [noLIdsE_liftStaticE, noLIdsE_renameM, noLIdsE_aeadKEncExprExt]; rfl

private theorem noLIdsE_aeadRDecExprExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadRDecExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.aeadRDecExprExt, noLIdsE]
  rw [noLIdsE_liftStaticE, noLIdsE_liftStaticE, noLIdsE_renameM, noLIdsE_aeadKDecExprExt]; rfl

private def swNoIdsP {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op → Prop
  | .inr (.inr .idsOf) => False
  | _ => True

private theorem noLIdsE_swOpMacroExt_noIds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ (o : (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op),
      swNoIdsP (Pt := Pt) C encT o →
      noLIdsE (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpMacroExt (Pt := Pt) ℓ C encT o) = true
  | .inl .enc, _ => noLIdsE_aeadKEncExprExt C encT
  | .inl .dec, _ => noLIdsE_aeadKDecExprExt C encT
  | .inl .saltOf, _ | .inl .eqAD, _ | .inl .eqM, _ | .inl .eqC, _ | .inl .eqSalt, _ =>
    noLIdsE_liftStaticE _
  | .inr (.inl .enc), _ => noLIdsE_aeadREncExprExt C encT
  | .inr (.inl .dec), _ => noLIdsE_aeadRDecExprExt C encT
  | .inr (.inl .saltOf), _ | .inr (.inl .eqAD), _ | .inr (.inl .eqM), _
  | .inr (.inl .eqC), _ | .inr (.inl .eqSalt), _ => noLIdsE_liftStaticE _
  | .inr (.inr .idsOf), ho => False.elim ho
  | .inr (.inr .hdrOf), _ | .inr (.inr .eqHdr), _ | .inr (.inr .fitPlainOp), _ =>
    noLIdsE_liftStaticE _

private theorem noLIdsE_compilePureExpr_on {S₁ : Sig} {O₁ : Ops S₁}
    {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (P : O₁.Op → Prop)
    (hop : ∀ o, P o → noLIdsE (M.opMacro o) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      ExprOps P e → noLIdsE (compilePureExpr M e) = true := by
  intro Γ t e he
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
    dsimp only [compilePureExpr, Expr.wkTop1, noLIdsE]
    rw [iha he.2, noLIdsE_renameM, hop o he.1]; rfl
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha => exact iha he
  | letE a b iha ihb | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb
  | mapB _ a b iha ihb =>
    dsimp only [compilePureExpr, noLIdsE]; rw [iha he.1, ihb he.2]; rfl
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb | foldrB _ c a b ihc iha ihb =>
    dsimp only [compilePureExpr, noLIdsE]; rw [ihc he.1, iha he.2.1, ihb he.2.2]; rfl

private theorem noLIdsC_compilePureComp_on {S₁ : Sig} {O₁ : Ops S₁}
    {ℓ : ℕ} {Pt : Type} {O₂ : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (dynExtOps O₂) I₁ I₂) (P : O₁.Op → Prop)
    (hop : ∀ o, P o → noLIdsE (M.opMacro o) = true)
    (hsmp : ∀ s, noLIdsC (M.sampMacro s) = true)
    (hqry : ∀ g, noLIdsC (M.queryMacro g) = true) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      CompOps P c → noLIdsC (compilePureComp M c) = true := by
  intro Γ t c hc
  induction c with
  | ret e => exact noLIdsE_compilePureExpr_on M P hop e hc
  | sample s e =>
    dsimp only [compilePureComp, compWkTop1, noLIdsC]
    rw [noLIdsE_compilePureExpr_on M P hop e hc, noLIdsC_renameM, hsmp s]; rfl
  | query g e =>
    dsimp only [compilePureComp, compWkTop1, noLIdsC]
    rw [noLIdsE_compilePureExpr_on M P hop e hc, noLIdsC_renameM, hqry g]; rfl
  | bind c k ihc ihk =>
    dsimp only [compilePureComp, noLIdsC]; rw [ihc hc.1, ihk hc.2]; rfl
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    dsimp only [compilePureComp, noLIdsC]
    rw [noLIdsE_compilePureExpr_on M P hop b hc.1, ihc hc.2.1, ihd hc.2.2]; rfl
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
    dsimp only [compilePureComp, noLIdsC]
    rw [noLIdsE_compilePureExpr_on M P hop e hc.1, ihb hc.2]; rfl
  | consumeFirstM _ l p mk ihp =>
    dsimp only [compilePureComp, noLIdsC]
    rw [noLIdsE_compilePureExpr_on M P hop l hc.1, ihp hc.2.1,
      noLIdsE_compilePureExpr_on M P hop mk hc.2.2]; rfl
  | foldM _ l z f ihf =>
    dsimp only [compilePureComp, noLIdsC]
    rw [noLIdsE_compilePureExpr_on M P hop l hc.1,
      noLIdsE_compilePureExpr_on M P hop z hc.2.1, ihf hc.2.2]; rfl

private theorem noLIdsC_lSaltMacroBundleExt_parts {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    (∀ s, noLIdsC ((lSaltMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s) = true) ∧
    (∀ g, noLIdsC ((lSaltMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g) = true) :=
  ⟨fun _ => noLIdsC_liftStaticC _, fun _ => noLIdsC_liftStaticC _⟩

private theorem noLIdsC_fsLSaltRedAtomicExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsC (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT).init = true ∧
    noLIdsC (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT).handle = true ∧
    noLIdsC (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT).finish = true := by
  let P := swNoIdsP (Pt := Pt) (ℓ := ℓ) C encT
  obtain ⟨hsmp, hqry⟩ := noLIdsC_lSaltMacroBundleExt_parts (Pt := Pt) C encT (ℓ := ℓ)
  have hop := noLIdsE_swOpMacroExt_noIds (Pt := Pt) (ℓ := ℓ) C encT
  dsimp only [fsLSaltRedAtomicExt, compilePureRed, castHandle]
  refine ⟨noLIdsC_compilePureComp_on _ P hop hsmp hqry _ ?_,
    noLIdsC_compilePureComp_on _ P hop hsmp hqry _ ?_,
    noLIdsC_compilePureComp_on _ P hop hsmp hqry _ ?_⟩
  · dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC, Expr.v0, Expr.v1, CompOps, ExprOps]
    simp only [and_self]
  · dsimp only [P, swNoIdsP,
      lSaltRedProg, lSaltEncC, lSaltDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
      saltOfE, CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
      CryptoGames.Ratchet.LibsignalInst.Costed.encKE, orE, eqChalSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqCE, eqSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, CompOps, ExprOps]
    simp only [and_self]
  · dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqBoolE, Expr.v0, Expr.v1, CompOps, ExprOps]
    simp only [and_self]

private theorem exprNonPureOps_renameM {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} :
    ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t₁ : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (ex : Expr (atomicFsOps ℓ Pt C encT) Γ₁ t₁),
      exprNonPureOps (ex.renameM ξ) = exprNonPureOps ex := by
  intro Γ₁ Γ₂ t₁ ξ ex
  induction ex generalizing Γ₂ with
  | op o a ih =>
    rcases o with _ | _ <;> (dsimp only [Expr.renameM, exprNonPureOps]; rw [ih])
  | _ => simp only [Expr.renameM, exprNonPureOps, *]

private theorem compNonPureOps_reSampC_eq {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (f : SampFn I) :
    ∀ {Γ₁ : List (Ty (atomicSig ℓ Pt))} {t₁ : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicFsOps ℓ Pt C encT) I Γ₁ t₁),
      compNonPureOps (reSampC f cm) = compNonPureOps cm := by
  intro Γ₁ t₁ cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => rfl
  | _ => simp only [reSampC, compNonPureOps, *]

private theorem compNonPureOps_renameM {ℓ : ℕ} {Pt : Type} {C : Crypto}
    {encT : Pt → PublicKey} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ₁ Γ₂ : List (Ty (atomicSig ℓ Pt))} {t₁ : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (cm : Comp (atomicFsOps ℓ Pt C encT) I Γ₁ t₁),
      compNonPureOps (cm.renameM ξ) = compNonPureOps cm := by
  intro Γ₁ Γ₂ t₁ ξ cm
  induction cm generalizing Γ₂ <;>
    simp only [Comp.renameM, compNonPureOps, exprNonPureOps_renameM, *]

private def srcNonPureE {S : Sig} {O : Ops S} (opQ : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => srcNonPureE opQ a + opQ o
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => srcNonPureE opQ a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b
  | _, _, .letE a b => srcNonPureE opQ a + srcNonPureE opQ b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
    srcNonPureE opQ c + max (srcNonPureE opQ a) (srcNonPureE opQ b)
  | _, _, .tset c a b => srcNonPureE opQ c + srcNonPureE opQ a + srcNonPureE opQ b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    srcNonPureE opQ l + K * srcNonPureE opQ p
  | _, _, .foldrB K l z f => srcNonPureE opQ l + srcNonPureE opQ z + K * srcNonPureE opQ f

private def srcNonPureC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface S T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (gQ : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => srcNonPureE opQ e
  | _, _, .sample s e => srcNonPureE opQ e + sQ s
  | _, _, .query g e => srcNonPureE opQ e + gQ g
  | _, _, .bind c k => srcNonPureC opQ sQ gQ c + srcNonPureC opQ sQ gQ k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    srcNonPureE opQ b + max (srcNonPureC opQ sQ gQ c) (srcNonPureC opQ sQ gQ d)
  | _, _, .iter K e b | _, _, .findM K e b | _, _, .anyM K e b | _, _, .mapM K e b =>
    srcNonPureE opQ e + K * srcNonPureC opQ sQ gQ b
  | _, _, .consumeFirstM K l p mk =>
    srcNonPureE opQ l + K * srcNonPureC opQ sQ gQ p + K * srcNonPureE opQ mk
  | _, _, .foldM K l z f =>
    srcNonPureE opQ l + srcNonPureE opQ z + K * srcNonPureC opQ sQ gQ f

private theorem exprNonPureOps_compilePureExpr_le {S₁ : Sig} {O₁ : Ops S₁}
    {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂) (opQ : O₁.Op → ℕ)
    (hopQ : ∀ o, exprNonPureOps (M.opMacro o) ≤ opQ o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprNonPureOps (compilePureExpr M e) ≤ srcNonPureE opQ e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    dsimp only [compilePureExpr, exprNonPureOps, srcNonPureE]; exact le_rfl
  | op o a iha =>
    dsimp only [compilePureExpr, Expr.wkTop1, exprNonPureOps, srcNonPureE]
    rw [exprNonPureOps_renameM]
    exact Nat.add_le_add iha (hopQ o)
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    dsimp only [compilePureExpr, exprNonPureOps, srcNonPureE]
    exact Nat.add_le_add ihl (Nat.mul_le_mul_left K ihp)
  | foldrB K l z f ihl ihz ihf =>
    dsimp only [compilePureExpr, exprNonPureOps, srcNonPureE]
    exact Nat.add_le_add (Nat.add_le_add ihl ihz) (Nat.mul_le_mul_left K ihf)
  | _ => dsimp only [compilePureExpr, exprNonPureOps, srcNonPureE]; omega

private theorem compNonPureOps_compilePureComp_le {S₁ : Sig} {O₁ : Ops S₁}
    {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T}
    {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    (opQ : O₁.Op → ℕ) (sQ : I₁.smp.Samp → ℕ) (gQ : I₁.Tag → ℕ)
    (hopQ : ∀ o, exprNonPureOps (M.opMacro o) ≤ opQ o)
    (hsQ : ∀ s, compNonPureOps (M.sampMacro s) ≤ sQ s)
    (hgQ : ∀ g, compNonPureOps (M.queryMacro g) ≤ gQ g) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compNonPureOps (compilePureComp M c) ≤ srcNonPureC opQ sQ gQ c := by
  intro Γ t c
  induction c with
  | ret e =>
    dsimp only [compilePureComp, compNonPureOps, srcNonPureC]
    exact exprNonPureOps_compilePureExpr_le M opQ hopQ e
  | sample s e =>
    dsimp only [compilePureComp, compWkTop1, compNonPureOps, srcNonPureC]
    rw [compNonPureOps_renameM]
    exact Nat.add_le_add (exprNonPureOps_compilePureExpr_le M opQ hopQ e) (hsQ s)
  | query g e =>
    dsimp only [compilePureComp, compWkTop1, compNonPureOps, srcNonPureC]
    rw [compNonPureOps_renameM]
    exact Nat.add_le_add (exprNonPureOps_compilePureExpr_le M opQ hopQ e) (hgQ g)
  | bind c k ihc ihk =>
    dsimp only [compilePureComp, compNonPureOps, srcNonPureC]
    exact Nat.add_le_add ihc ihk
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    dsimp only [compilePureComp, compNonPureOps, srcNonPureC]
    have hb := exprNonPureOps_compilePureExpr_le M opQ hopQ b
    omega
  | iter K e b ihb | findM K e b ihb | anyM K e b ihb | mapM K e b ihb =>
    dsimp only [compilePureComp, compNonPureOps, srcNonPureC]
    exact Nat.add_le_add (exprNonPureOps_compilePureExpr_le M opQ hopQ e)
      (Nat.mul_le_mul_left K ihb)
  | consumeFirstM K l p mk ihp =>
    dsimp only [compilePureComp, compNonPureOps, srcNonPureC]
    exact Nat.add_le_add
      (Nat.add_le_add (exprNonPureOps_compilePureExpr_le M opQ hopQ l) (Nat.mul_le_mul_left K ihp))
      (Nat.mul_le_mul_left K (exprNonPureOps_compilePureExpr_le M opQ hopQ mk))
  | foldM K l z f ihf =>
    dsimp only [compilePureComp, compNonPureOps, srcNonPureC]
    exact Nat.add_le_add
      (Nat.add_le_add (exprNonPureOps_compilePureExpr_le M opQ hopQ l)
        (exprNonPureOps_compilePureExpr_le M opQ hopQ z))
      (Nat.mul_le_mul_left K ihf)

/-- Static `cost` bounds (`≤ 2 ^ 28`) for `dynFsLSaltRed` (`R_dyn`). -/
private theorem dynFsLSaltRed_cost_le {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    R_dyn.init.cost ≤ 2 ^ 28 ∧ R_dyn.handle.cost ≤ 2 ^ 28 ∧ R_dyn.finish.cost ≤ 2 ^ 28 := by
  intro hw0 I_R R_dyn
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT SaltPrfG
  let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
  let R_dyn0 := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L (reSampR f R_ext))
  change R_dyn.init.cost ≤ 2 ^ 28 ∧ R_dyn.handle.cost ≤ 2 ^ 28 ∧ R_dyn.finish.cost ≤ 2 ^ 28
  rw [show R_dyn = R_dyn0 from dynFsLSaltRed_eq_Rdyn0 hw0 hℓ C encT]
  let id0 : IdentityKey := ⟨dummyKey⟩
  have hHcost1 := lSaltRed_hcost (Pt := Pt) (ℓ := ℓ) C encT (idsOf id0 id0) 1 0
  rw [fsCostedRedsInst_lSaltRed_eq hℓ C encT (idsOf id0 id0) 1] at hHcost1
  have hBud1 : ratchetFsAdapterBudgetN 1 0 ≤ 40000000 := by decide
  have hTot1 := hHcost1.trans hBud1
  dsimp only [liftRed, CostedReduction.totalCost] at hTot1
  have hI_le : (liftC (saltPrfTargetIface ℓ Pt) Emb tbl (noStbl _)
      (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0)).init).cost ≤ 40000000 := by
    dsimp +zetaDelta only [Emb, tbl, id0] at hTot1 ⊢; omega
  have hH_le : (liftC (saltPrfTargetIface ℓ Pt) Emb tbl (noStbl _)
      (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0)).handle).cost ≤ 40000000 := by
    dsimp +zetaDelta only [Emb, tbl, id0] at hTot1 ⊢; omega
  have hF_le : (liftC (saltPrfTargetIface ℓ Pt) Emb tbl (noStbl _)
      (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0)).finish).cost ≤ 40000000 := by
    dsimp +zetaDelta only [Emb, tbl, id0] at hTot1 ⊢; omega
  have hStatCostI : (liftC I_R Emb tbl (noStbl _)
      (instDynComp L id0 id0 (reSampC f R_ext.init))).cost ≤ 40000000 := by
    rw [← reSampC_instDynComp]
    dsimp +zetaDelta only [I_R, saltPrfTargetIfaceR, f]
    rw [Computational.Proofs.WordRAM.Session.FsReSamp.liftC_reSampC_cost]
    exact (congrArg (fun R => (liftC (saltPrfTargetIface ℓ Pt) Emb tbl (noStbl _) R.init).cost)
      (fsLSaltRedAtomicExt_inst_eq hℓ C encT id0 id0)).trans_le hI_le
  have hStatCostH : (liftC I_R Emb tbl (noStbl _)
      (instDynComp L id0 id0 (reSampC f R_ext.handle))).cost ≤ 40000000 := by
    rw [← reSampC_instDynComp]
    dsimp +zetaDelta only [I_R, saltPrfTargetIfaceR, f]
    rw [Computational.Proofs.WordRAM.Session.FsReSamp.liftC_reSampC_cost]
    exact (congrArg (fun R => (liftC (saltPrfTargetIface ℓ Pt) Emb tbl (noStbl _) R.handle).cost)
      (fsLSaltRedAtomicExt_inst_eq hℓ C encT id0 id0)).trans_le hH_le
  have hStatCostF : (liftC I_R Emb tbl (noStbl _)
      (instDynComp L id0 id0 (reSampC f R_ext.finish))).cost ≤ 40000000 := by
    rw [← reSampC_instDynComp]
    dsimp +zetaDelta only [I_R, saltPrfTargetIfaceR, f]
    rw [Computational.Proofs.WordRAM.Session.FsReSamp.liftC_reSampC_cost]
    exact (congrArg (fun R => (liftC (saltPrfTargetIface ℓ Pt) Emb tbl (noStbl _) R.finish).cost)
      (fsLSaltRedAtomicExt_inst_eq hℓ C encT id0 id0)).trans_le hF_le
  obtain ⟨hNoI, hNoH, hNoF⟩ := noLIdsC_fsLSaltRedAtomicExt (Pt := Pt) (ℓ := ℓ) C encT
  have hMaxI : maxLIdsC (reSampC f R_ext.init) = 0 :=
    maxLIdsC_eq_zero_of_noLIds _ (by rw [noLIdsC_reSampC]; exact hNoI)
  have hMaxH : maxLIdsC (reSampC f R_ext.handle) = 0 :=
    maxLIdsC_eq_zero_of_noLIds _ (by rw [noLIdsC_reSampC]; exact hNoH)
  have hMaxF : maxLIdsC (reSampC f R_ext.finish) = 0 :=
    maxLIdsC_eq_zero_of_noLIds _ (by rw [noLIdsC_reSampC]; exact hNoF)
  have hcI : R_dyn0.init.cost ≤ 2 ^ 28 := by
    dsimp only [R_dyn0, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    rw [cost_inlR]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2,
      Bool.and_self, ↓reduceIte, Comp.cost, Expr.cost]
    rw [fsLiftC_renameM hw0 C encT, Comp.renameM_cost]
    have hc := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0
      (reSampC f R_ext.init)
    have hsc := hStatCostI
    rw [hMaxI, Nat.mul_zero, Nat.add_zero] at hc
    dsimp +zetaDelta only [I_R, Emb, tbl, L, f, id0] at hc hsc ⊢
    omega
  have hcS : R_dyn0.handle.cost ≤ 2 ^ 28 := by
    dsimp only [R_dyn0, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    rw [cost_inlR]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v2, Expr.v3,
      Bool.and_self, ↓reduceIte, Comp.cost, Expr.cost]
    rw [fsLiftC_renameM hw0 C encT, Comp.renameM_cost]
    have hc := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0
      (reSampC f R_ext.handle)
    have hsc := hStatCostH
    rw [hMaxH, Nat.mul_zero, Nat.add_zero] at hc
    dsimp +zetaDelta only [I_R, Emb, tbl, L, f, id0] at hc hsc ⊢
    omega
  have hcF : R_dyn0.finish.cost ≤ 2 ^ 28 := by
    dsimp only [R_dyn0, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    rw [cost_inlR]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v2,
      ↓reduceIte, Comp.cost, Expr.cost]
    rw [fsLiftC_renameM hw0 C encT, Comp.renameM_cost]
    have hc := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0
      (reSampC f R_ext.finish)
    have hsc := hStatCostF
    rw [hMaxF, Nat.mul_zero, Nat.add_zero] at hc
    dsimp +zetaDelta only [I_R, Emb, tbl, L, f, id0] at hc hsc ⊢
    omega
  exact ⟨hcI, hcS, hcF⟩

private theorem eDepth_pos_local {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), 1 ≤ eDepth e := by
  intro _ _ e
  cases e <;> simp only [eDepth] <;> omega

private theorem cDepth_pos_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), 2 ≤ cDepth c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => by
    have := eDepth_pos_local e; dsimp only [cDepth]; omega
  | _, _, .bind c _ => by have := cDepth_pos_local c; dsimp only [cDepth]; omega
  | _, _, .ite _ c _ | _, _, .caseOpt _ c _ | _, _, .caseSum _ c _
  | _, _, .iter _ _ c | _, _, .findM _ _ c | _, _, .anyM _ _ c | _, _, .mapM _ _ c
  | _, _, .consumeFirstM _ _ c _ | _, _, .foldM _ _ _ c => by
    have := cDepth_pos_local c; dsimp only [cDepth]; omega

private theorem eDepth_le_exprNodes {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), eDepth e ≤ exprNodes e := by
  intro _ _ e
  induction e <;> simp only [eDepth, exprNodes] <;> omega

private theorem cDepth_reSampC_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), cDepth (reSampC f c) = cDepth c := by
  intro _ _ c
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | _ => simp only [reSampC, cDepth, *]

private theorem cDepth_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (hpost : ∀ o (ho : (tbl o).isSome = true) Γ, eDepth (((tbl o).get ho).postE Γ) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      cDepth (liftE I Emb tbl (noStbl I) e) ≤ 8 * eDepth e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    dsimp only [liftE, cDepth, eDepth]; omega
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
    have ha := eDepth_pos_local a
    dsimp only [liftE, guardQ]; split_ifs <;> (dsimp only [cDepth, eDepth]; omega)
  | letE a b iha ihb =>
    have ha := eDepth_pos_local a; have hb := eDepth_pos_local b
    dsimp only [liftE, guardQ]; split_ifs <;> (dsimp only [cDepth, eDepth]; omega)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
    have ha := eDepth_pos_local a; have hb := eDepth_pos_local b
    dsimp only [liftE, guardQ, Comp.wk1]
    split_ifs
    · dsimp only [cDepth, eDepth]; omega
    · dsimp only [cDepth, eDepth]; rw [cDepth_renameM]; omega
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb =>
    have hc := eDepth_pos_local c; have ha := eDepth_pos_local a; have hb := eDepth_pos_local b
    dsimp only [liftE, guardQ, Comp.wk1]
    split_ifs
    · dsimp only [cDepth, eDepth]; omega
    · dsimp only [cDepth, eDepth]; rw [cDepth_renameM, cDepth_renameM]; omega
  | tset c a b ihc iha ihb =>
    have hc := eDepth_pos_local c; have ha := eDepth_pos_local a; have hb := eDepth_pos_local b
    dsimp only [liftE, guardQ, Comp.wk1, Comp.wk2]
    split_ifs
    · dsimp only [cDepth, eDepth]; omega
    · dsimp only [cDepth, eDepth]; rw [cDepth_renameM, cDepth_renameM]; omega
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
    have ha := eDepth_pos_local a; have hb := eDepth_pos_local b
    dsimp only [liftE, guardQ]
    split_ifs
    · dsimp only [cDepth, eDepth]; omega
    · dsimp only [cDepth, eDepth]; rw [cDepth_renameM]; omega
  | foldrB _ a b c iha ihb ihc =>
    have ha := eDepth_pos_local a; have hb := eDepth_pos_local b; have hc := eDepth_pos_local c
    dsimp only [liftE, guardQ, Comp.wk2]
    split_ifs
    · dsimp only [cDepth, eDepth]; omega
    · dsimp only [cDepth, eDepth]; rw [cDepth_renameM, cDepth_renameM]; omega
  | @op Γ_op o a iha =>
    have ha := eDepth_pos_local a
    dsimp only [liftE]
    split
    · case isTrue ho =>
      have hp : eDepth (Γ := (withOpQ I Emb tbl (noStbl I)).cod (.inl ⟨o, ho⟩) :: O.dom o :: Γ_op)
          (((tbl o).get ho).postE Γ_op) ≤ 4 := hpost o ho Γ_op
      dsimp only [cDepth, eDepth]; omega
    · case isFalse ho =>
      dsimp only [guardQ]
      split_ifs <;> (dsimp only [cDepth, eDepth]; omega)

private theorem cDepth_liftC_le {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (hpost : ∀ o (ho : (tbl o).isSome = true) Γ, eDepth (((tbl o).get ho).postE Γ) ≤ 4) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      cDepth (liftC I Emb tbl (noStbl I) c) ≤ 8 * cDepth c := by
  intro Γ t c
  induction c with
  | ret e =>
    have he := cDepth_liftE_le I Emb tbl hpost e
    dsimp only [liftC, cDepth]; omega
  | bind c k ihc ihk =>
    dsimp only [liftC, cDepth]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := cDepth_liftE_le I Emb tbl hpost b
    have hc := cDepth_pos_local c; have hd := cDepth_pos_local d
    dsimp only [liftC, Comp.wk1]
    split_ifs
    · dsimp only [cDepth]; omega
    · dsimp only [cDepth, eDepth]; rw [cDepth_renameM, cDepth_renameM]; omega
  | sample s e =>
    have he := cDepth_liftE_le I Emb tbl hpost e
    have hep := eDepth_pos_local e
    have hnone : (noStbl (T' := T') I s).isSome = false := rfl
    dsimp only [liftC]
    simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, cDepth]; dsimp only [withOpQ]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth]; omega
  | query g e =>
    have he := cDepth_liftE_le I Emb tbl hpost e
    have hep := eDepth_pos_local e
    dsimp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, cDepth]; dsimp only [withOpQ, Sum.elim]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, cDepth, eDepth]; omega
  | iter _ e body ih | findM _ e body ih | anyM _ e body ih | mapM _ e body ih =>
    have he := cDepth_liftE_le I Emb tbl hpost e
    have hb := cDepth_pos_local body
    dsimp only [liftC]
    split_ifs
    · dsimp only [cDepth]; omega
    · dsimp only [cDepth, eDepth]; rw [cDepth_renameM]; omega
  | consumeFirstM K l p mk ih =>
    have hl := cDepth_liftE_le I Emb tbl hpost l
    have hmk := cDepth_liftE_le I Emb tbl hpost mk
    have hlp := eDepth_pos_local l; have hmkp := eDepth_pos_local mk
    have hpp := cDepth_pos_local p
    dsimp only [liftC]
    split_ifs
    · dsimp only [cDepth]; omega
    · dsimp only [cDepth, eDepth]; rw [cDepth_renameM, cDepth_renameM]; omega
  | foldM K l z f ih =>
    have hl := cDepth_liftE_le I Emb tbl hpost l
    have hz := cDepth_liftE_le I Emb tbl hpost z
    have hlp := eDepth_pos_local l; have hzp := eDepth_pos_local z
    have hfp := cDepth_pos_local f
    dsimp only [liftC, Comp.wk1]
    split_ifs
    · dsimp only [cDepth]; omega
    · dsimp only [cDepth, eDepth]; rw [cDepth_renameM, cDepth_renameM]; omega

private def srcEDepth {S : Sig} {O : Ops S} (opD : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 1
  | _, _, .op o a => max (srcEDepth opD a) (opD o) + 1
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => srcEDepth opD a + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b => max (srcEDepth opD a) (srcEDepth opD b) + 1
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    max (srcEDepth opD c) (max (srcEDepth opD a) (srcEDepth opD b)) + 1
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
    srcEDepth opD a + srcEDepth opD b + 1
  | _, _, .foldrB _ a b c => srcEDepth opD a + srcEDepth opD b + srcEDepth opD c + 1

private def srcCDepth {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface S T}
    (opD : O.Op → ℕ) (sD : I.smp.Samp → ℕ) (qD : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => srcEDepth opD e + 1
  | _, _, .sample s e => max (srcEDepth opD e + 1) (sD s) + 1
  | _, _, .query g e => max (srcEDepth opD e + 1) (qD g) + 1
  | _, _, .bind c k => max (srcCDepth opD sD qD c) (srcCDepth opD sD qD k) + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    max (srcEDepth opD b) (max (srcCDepth opD sD qD c) (srcCDepth opD sD qD d)) + 1
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    max (srcEDepth opD e) (srcCDepth opD sD qD b) + 1
  | _, _, .consumeFirstM _ l p m =>
    max (srcEDepth opD l) (max (srcCDepth opD sD qD p) (srcEDepth opD m)) + 1
  | _, _, .foldM _ l z f =>
    max (srcEDepth opD l) (max (srcEDepth opD z) (srcCDepth opD sD qD f)) + 1

private theorem eDepth_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opD : O₁.Op → ℕ)
    (hopD : ∀ o, eDepth (M.opMacro o) ≤ opD o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      eDepth (compilePureExpr M e) ≤ srcEDepth opD e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
    dsimp only [compilePureExpr, eDepth, srcEDepth]; exact le_rfl
  | op o a iha =>
    have ho := hopD o
    dsimp only [compilePureExpr, Expr.wkTop1, eDepth, srcEDepth]
    rw [eDepth_renameM]; omega
  | _ => dsimp only [compilePureExpr, eDepth, srcEDepth]; omega

private theorem cDepth_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opD : O₁.Op → ℕ)
    (sD : I₁.smp.Samp → ℕ) (qD : I₁.Tag → ℕ)
    (hopD : ∀ o, eDepth (M.opMacro o) ≤ opD o)
    (hsD : ∀ s, cDepth (M.sampMacro s) ≤ sD s)
    (hqD : ∀ g, cDepth (M.queryMacro g) ≤ qD g) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      cDepth (compilePureComp M c) ≤ srcCDepth opD sD qD c := by
  intro Γ t c
  induction c with
  | ret e =>
    have he := eDepth_compilePureExpr_le M opD hopD e
    dsimp only [compilePureComp, cDepth, srcCDepth]; omega
  | sample s e =>
    have he := eDepth_compilePureExpr_le M opD hopD e
    have hs := hsD s
    dsimp only [compilePureComp, compWkTop1, cDepth, srcCDepth]
    rw [cDepth_renameM]; omega
  | query g e =>
    have he := eDepth_compilePureExpr_le M opD hopD e
    have hq := hqD g
    dsimp only [compilePureComp, compWkTop1, cDepth, srcCDepth]
    rw [cDepth_renameM]; omega
  | bind c k ihc ihk =>
    dsimp only [compilePureComp, cDepth, srcCDepth]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
    have hb := eDepth_compilePureExpr_le M opD hopD b
    dsimp only [compilePureComp, cDepth, srcCDepth]; omega
  | iter _ e b ihb | findM _ e b ihb | anyM _ e b ihb | mapM _ e b ihb =>
    have he := eDepth_compilePureExpr_le M opD hopD e
    dsimp only [compilePureComp, cDepth, srcCDepth]; omega
  | consumeFirstM _ l p m ihp =>
    have hl := eDepth_compilePureExpr_le M opD hopD l
    have hm := eDepth_compilePureExpr_le M opD hopD m
    dsimp only [compilePureComp, cDepth, srcCDepth]; omega
  | foldM _ l z f ihf =>
    have hl := eDepth_compilePureExpr_le M opD hopD l
    have hz := eDepth_compilePureExpr_le M opD hopD z
    dsimp only [compilePureComp, cDepth, srcCDepth]; omega

/-- Static `LayoutOK` bounds for `dynFsLSaltRed` (`R_dyn`). -/
private theorem dynFsLSaltRed_layoutOK {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (_hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (_hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let _I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.init) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
    LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.finish) := by
  intro hw0 _hI I_R _ _ I_pad E EC R_dyn
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT SaltPrfG
  let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
  let R_dyn0 := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L (reSampR f R_ext))
  rw [show R_dyn = R_dyn0 from dynFsLSaltRed_eq_Rdyn0 hw0 hℓ C encT]
  let id0 : IdentityKey := ⟨dummyKey⟩
  have hExtR : Computational.Proofs.WordRAM.Compile.CodeSizeReq.ExtR 7 E :=
    fsEMF_extR7 hWin.1 C encT
  have hpostD : ∀ o (ho : (tbl o).isSome = true) Γ, eDepth (((tbl o).get ho).postE Γ) ≤ 4 :=
    fun o ho Γ => (eDepth_le_exprNodes _).trans
      (fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) SaltPrfG) o ho Γ)
  have hopD : ∀ o, eDepth ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).opMacro o) ≤ 40 := by
    rintro (o₁ | (o₂ | o₃))
    · cases o₁ <;>
        (dsimp only [saltWireOps, ReductionDsl.Ops.sum, Sum.elim,
          lSaltMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
          aeadKEncExpr, aeadKDecExpr, saltOfSlotAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqPlainExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
          eqSaltExpr, lHeaderExpr, signalEncodeSerOnlyExpr, pkLitExpr, idKeyLitExpr,
          Expr.wkTop1, exprWkTop1, Expr.renameM, liftRen,
          opSym, opPure, opPtEncPk, eDepth];
         decide)
    · cases o₂ <;>
        (dsimp only [saltWireOps, ReductionDsl.Ops.sum, Sum.elim,
          lSaltMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
          Computational.Proofs.ReductionDsl.FsAtomicOps.aeadREncExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.aeadRDecExpr,
          aeadKEncExpr, aeadKDecExpr, saltOfSlotAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqPlainExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
          eqSaltExpr, lHeaderExpr, signalEncodeSerOnlyExpr, pkLitExpr, idKeyLitExpr,
          Expr.wkTop1, exprWkTop1, Expr.renameM, liftRen,
          opSym, opPure, opPtEncPk, eDepth];
         decide)
    · cases o₃ <;>
        (dsimp only [saltWireOps, ReductionDsl.Ops.sum, Sum.elim,
          lSaltMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
          Computational.Proofs.ReductionDsl.FsAtomicOps.lIdsExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.fitPlainExpr,
          lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr, pkLitExpr, idKeyLitExpr,
          Expr.wkTop1, exprWkTop1, Expr.renameM, liftRen,
          opSym, opPure, opPtEncPk, eDepth];
         decide)
  have hsD : ∀ s, cDepth ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).sampMacro s) ≤ 40 := by
    rintro ((e | ⟨⟩) | (_ | _ | e))
    · exact nomatch e
    · dsimp only [lSaltMacroBundle, sampleIdealComp, sampleU64Comp, lHeaderExpr,
        signalEncodeSerOnlyExpr, saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr,
        exprWkTop1, Expr.wkTop1, Expr.renameM, liftRen,
        opSym, opPure, opPtEncPk, cDepth, eDepth]
      decide
    · dsimp only [lSaltMacroBundle, cDepth, eDepth]; decide
    · dsimp only [lSaltMacroBundle, cDepth, eDepth]; decide
    · exact nomatch e
  have hqD : ∀ g, cDepth ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).queryMacro g) ≤ 10 := by
    rintro ⟨⟩; dsimp only [lSaltMacroBundle, cDepth, eDepth]; decide
  have hDepthI : cDepth R_dyn0.init ≤ 2500 := by
    dsimp only [R_dyn0, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    rw [cDepth_inlR]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2,
      Bool.and_self, ↓reduceIte, cDepth, eDepth]
    rw [fsLiftC_renameM hw0 C encT, cDepth_renameM]
    have hd := cDepth_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0
      (reSampC f R_ext.init)
    have hs : cDepth (liftC I_R Emb tbl (noStbl _)
        (instDynComp L id0 id0 (reSampC f R_ext.init))) ≤ 500 := by
      refine (cDepth_liftC_le I_R Emb tbl hpostD _).trans ?_
      rw [← reSampC_instDynComp]
      dsimp +zetaDelta only [I_R, saltPrfTargetIfaceR, f]
      rw [cDepth_reSampC_eq,
        show cDepth (instDynComp L id0 id0 R_ext.init) =
          cDepth (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0)).init from
          congrArg (fun R => cDepth R.init) (fsLSaltRedAtomicExt_inst_eq hℓ C encT id0 id0)]
      dsimp only [fsLSaltRedAtomic, compilePureRed]
      have hc := cDepth_compilePureComp_le (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
        (fun _ => 40) (fun _ => 40) (fun _ => 10) hopD hsD hqD
        (lSaltRedProg C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1).init
      have hsrc : srcCDepth (fun _ => 40) (fun _ => 40) (fun _ => 10)
          (lSaltRedProg C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1).init ≤ 60 := by
        dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC,
          CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC, Expr.v0, srcCDepth, srcEDepth]
        decide
      exact Nat.mul_le_mul_left 8 (hc.trans hsrc) |>.trans (by decide)
    dsimp only [I_R, Emb, tbl, L, f] at hd hs ⊢
    omega
  have hDepthH : cDepth R_dyn0.handle ≤ 2500 := by
    dsimp only [R_dyn0, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    rw [cDepth_inlR]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v2, Expr.v3,
      Bool.and_self, ↓reduceIte, cDepth, eDepth]
    rw [fsLiftC_renameM hw0 C encT, cDepth_renameM]
    have hd := cDepth_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0
      (reSampC f R_ext.handle)
    have hs : cDepth (liftC I_R Emb tbl (noStbl _)
        (instDynComp L id0 id0 (reSampC f R_ext.handle))) ≤ 500 := by
      refine (cDepth_liftC_le I_R Emb tbl hpostD _).trans ?_
      rw [← reSampC_instDynComp]
      dsimp +zetaDelta only [I_R, saltPrfTargetIfaceR, f]
      rw [cDepth_reSampC_eq,
        show cDepth (instDynComp L id0 id0 R_ext.handle) =
          cDepth (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0)).handle from
          congrArg (fun R => cDepth R.handle) (fsLSaltRedAtomicExt_inst_eq hℓ C encT id0 id0)]
      dsimp only [fsLSaltRedAtomic, compilePureRed, castHandle]
      let cHdlSrc : Comp _ _
          [saltRedStTy (Pt := Pt) ℓ, (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q] _ :=
        Comp.caseSum (.var (.succ .zero))
          (lSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1)
          (lSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1)
      have hc := cDepth_compilePureComp_le (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
        (fun _ => 40) (fun _ => 40) (fun _ => 10) hopD hsD hqD cHdlSrc
      have hsrc : srcCDepth (fun _ => 40) (fun _ => 40) (fun _ => 10) cHdlSrc ≤ 60 := by
        dsimp only [cHdlSrc, lSaltEncC, lSaltDecC,
          CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
          CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
          saltOfE,
          CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
          CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
          orE, eqChalSomeE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqCE,
          eqSaltE,
          CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, srcCDepth, srcEDepth]
        decide
      exact Nat.mul_le_mul_left 8 (hc.trans hsrc) |>.trans (by decide)
    dsimp only [I_R, Emb, tbl, L, f] at hd hs ⊢
    omega
  have hDepthF : cDepth R_dyn0.finish ≤ 2500 := by
    dsimp only [R_dyn0, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    rw [cDepth_inlR]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v2,
      ↓reduceIte, cDepth, eDepth]
    rw [fsLiftC_renameM hw0 C encT, cDepth_renameM]
    have hd := cDepth_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0
      (reSampC f R_ext.finish)
    have hs : cDepth (liftC I_R Emb tbl (noStbl _)
        (instDynComp L id0 id0 (reSampC f R_ext.finish))) ≤ 500 := by
      refine (cDepth_liftC_le I_R Emb tbl hpostD _).trans ?_
      rw [← reSampC_instDynComp]
      dsimp +zetaDelta only [I_R, saltPrfTargetIfaceR, f]
      rw [cDepth_reSampC_eq,
        show cDepth (instDynComp L id0 id0 R_ext.finish) =
          cDepth (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0)).finish from
          congrArg (fun R => cDepth R.finish) (fsLSaltRedAtomicExt_inst_eq hℓ C encT id0 id0)]
      dsimp only [fsLSaltRedAtomic, compilePureRed]
      have hc := cDepth_compilePureComp_le (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
        (fun _ => 40) (fun _ => 40) (fun _ => 10) hopD hsD hqD
        (lSaltRedProg C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1).finish
      have hsrc : srcCDepth (fun _ => 40) (fun _ => 40) (fun _ => 10)
          (lSaltRedProg C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1).finish ≤ 60 := by
        dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqBoolE, Expr.v0, Expr.v1, srcCDepth, srcEDepth]
        decide
      exact Nat.mul_le_mul_left 8 (hc.trans hsrc) |>.trans (by decide)
    dsimp only [I_R, Emb, tbl, L, f] at hd hs ⊢
    omega
  have hsc5 : ∀ s, (fsAdvSampCode ℓ Pt C encT SaltPrfG (J := saltPrfTargetIfaceR ℓ Pt w hw0) w hw0).rS s ≤ 5 := by
    intro s
    have h := (fsAdvSampCode_R ℓ Pt C encT SaltPrfG (J := saltPrfTargetIfaceR ℓ Pt w hw0) hw0
      (by decide : 3 ≤ 5) rfl).req_le s
    omega
  have hqc5 : ∀ g, (saltPrfQC ℓ Pt C encT w hw0 n_red).rQ g ≤ 5 := by
    rintro ((_ | ⟨_, hs⟩ | _) | _)
    · dsimp only [saltPrfQC]; decide
    · exact nomatch hs
    · dsimp only [saltPrfQC]; decide
    · dsimp only [saltPrfQC]; decide
  have mkLay : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'),
      cDepth cm ≤ 2500 → LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC cm) := by
    intro Γ' t' cm hd
    have hr := compReq_asm_le_cDepth E hExtR
      (fsAdvSampCode ℓ Pt C encT SaltPrfG (J := saltPrfTargetIfaceR ℓ Pt w hw0) w hw0)
      (saltPrfQC ℓ Pt C encT w hw0 n_red) hsc5 hqc5 cm
    have hr' : compReq E EC cm ≤ 7 * cDepth cm := hr
    dsimp only [LayoutOK, fsFB, fsHB, fsDst]
    exact ⟨by omega, by omega, by omega⟩
  exact ⟨mkLay _ hDepthI, mkLay _ hDepthH, mkLay _ hDepthF⟩

/-- Opaque 1-stage `CostedReduction` shell after `reSampR`, with `.σ := saltStAT ℓ Pt` syntactic at
reducible transparency. -/
@[reducible] private def mkSaltReSampRed {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw0 : 0 < w)
    {O : Ops (atomicSig ℓ Pt)}
    (rI : Comp O (saltPrfTargetIfaceR ℓ Pt w hw0)
      [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (rH : Comp O (saltPrfTargetIfaceR ℓ Pt w hw0)
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)))
    (rF : Comp O (saltPrfTargetIfaceR ℓ Pt w hw0)
      [saltStAT ℓ Pt, .bool] .bool) :
    CostedReduction O (saltPrfTargetIfaceR ℓ Pt w hw0)
      (CryptoGames.AEADScheme.otccaSpec
        (ℕ × CryptoGames.SM.Construction.Header Pt ×
          CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
        (Plain ℓ) CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
      (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool :=
  ⟨saltStAT ℓ Pt, rI, rH, rF⟩

/-- Opaque 1-stage `CostedReduction` shell with `.σ := saltStAT ℓ Pt`, preventing `whnf`/`simp`
from ever unfolding `fsLSaltRedAtomicExt` during dynamic-identity transfer. -/
private def mkSaltExtRed {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    (cI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
      [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (cH : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)))
    (cF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
      [saltStAT ℓ Pt, .bool] .bool) :
    CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
      (CryptoGames.AEADScheme.otccaSpec
        (ℕ × CryptoGames.SM.Construction.Header Pt ×
          CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)
        (Plain ℓ) CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
      (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool :=
  ⟨saltStAT ℓ Pt, cI, cH, cF⟩

/-- Static oracle-query counts for `dynFsLSaltRed` (`R_dyn`). -/
private theorem dynFsLSaltRed_queries_le {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
    R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
    R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 16 ∧
    R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 ∧
    R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
    R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
  intro hw0 I_R I_pad R_dyn
  let L := pureOpLiftFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
  let id0 : IdentityKey := ⟨dummyKey⟩
  obtain ⟨cI, cH, cF, hRdynEq, hInitAt0, hHdlAt0, hFinAt0⟩ :
      ∃ cI cH cF,
        R_dyn = fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L (reSampR f (mkSaltExtRed cI cH cF))) ∧
        instDynComp L id0 id0 cI = (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0)).init ∧
        instDynComp L id0 id0 cH = (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0)).handle ∧
        instDynComp L id0 id0 cF = (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf id0 id0)).finish := by
    have hp0 := costedRed_heq_parts (fsLSaltRedAtomicExt_inst_eq hℓ C encT id0 id0)
    exact ⟨(fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT).init,
      (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT).handle,
      (fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT).finish,
      dynFsLSaltRed_eq_Rdyn0 hw0 hℓ C encT,
      eq_of_heq hp0.1, eq_of_heq hp0.2.1, eq_of_heq hp0.2.2⟩
  let R_sh := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L (reSampR f (mkSaltExtRed cI cH cF)))
  change R_dyn.init.queries _ _ ≤ 0 ∧ R_dyn.init.queries _ _ ≤ 0 ∧
    R_dyn.handle.queries _ _ ≤ 16 ∧ R_dyn.handle.queries _ _ ≤ 1 ∧
    R_dyn.finish.queries _ _ ≤ 0 ∧ R_dyn.finish.queries _ _ ≤ 0
  rw [show R_dyn = R_sh from hRdynEq]
  have hPureQ : ∀ p : AtomicPureOp,
      qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true := fun _ => rfl
  let swOpQ : (saltWireOps C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1).Op → ℕ := fun
    | .inl .enc => 4
    | .inl .dec => 5
    | .inl .eqAD => 4
    | .inl _ => 0
    | .inr (.inl .enc) => 5
    | .inr (.inl .dec) => 6
    | .inr (.inl .eqAD) => 4
    | .inr (.inl _) => 0
    | .inr (.inr .hdrOf) => 2
    | .inr (.inr .eqHdr) => 2
    | .inr (.inr _) => 0
  let lSaltSQ : ((Empty ⊕ Unit) ⊕ UniformSamplerTag Empty) → ℕ := fun
    | .inl (.inl e) => nomatch e
    | .inl (.inr ()) => 3
    | .inr .bool | .inr (.index _) => 0
    | .inr (.base e) => nomatch e
  have hopQ : ∀ o, exprNonPureOps
      ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).opMacro o) ≤ swOpQ o := by
    rintro (o₁ | (o₂ | o₃))
    · cases o₁ <;>
        (dsimp only [lSaltMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
          swOpQ, aeadKEncExpr, aeadKDecExpr, saltOfSlotAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqPlainExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
          eqSaltExpr, lHeaderExpr, signalEncodeSerOnlyExpr, pkLitExpr, idKeyLitExpr,
          Expr.wkTop1, exprWkTop1, Expr.renameM, liftRen,
          opSym, opPure, opPtEncPk, exprNonPureOps];
         omega)
    · cases o₂ <;>
        (dsimp only [lSaltMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
          swOpQ, Computational.Proofs.ReductionDsl.FsAtomicOps.aeadREncExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.aeadRDecExpr,
          aeadKEncExpr, aeadKDecExpr, saltOfSlotAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqSlotAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optPtEqExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqLpubExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqPlainExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSaltCtExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
          eqSaltExpr, lHeaderExpr, signalEncodeSerOnlyExpr, pkLitExpr, idKeyLitExpr,
          Expr.wkTop1, exprWkTop1, Expr.renameM, liftRen,
          opSym, opPure, opPtEncPk, exprNonPureOps];
         omega)
    · cases o₃ <;>
        (dsimp only [lSaltMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
          swOpQ, Computational.Proofs.ReductionDsl.FsAtomicOps.lIdsExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.fitPlainExpr,
          lHeaderExpr, Computational.Proofs.ReductionDsl.FsAtomicOps.eqWireSignalHdrExpr,
          Computational.Proofs.ReductionDsl.FsAtomicOps.optBytesEqExpr, pkLitExpr, idKeyLitExpr,
          Expr.wkTop1, exprWkTop1, Expr.renameM, liftRen,
          opSym, opPure, opPtEncPk, exprNonPureOps];
         omega)
  have hsQ : ∀ s, compNonPureOps
      ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).sampMacro s) ≤
      lSaltSQ s := by
    rintro ((e | ⟨⟩) | (_ | _ | e))
    · exact nomatch e
    · dsimp only [lSaltMacroBundle, lSaltSQ, sampleIdealComp, sampleU64Comp, lHeaderExpr,
        signalEncodeSerOnlyExpr, saltOfSlotAdExpr, pkLitExpr, idKeyLitExpr,
        exprWkTop1, Expr.wkTop1, Expr.renameM, liftRen,
        opSym, opPure, opPtEncPk, compNonPureOps, exprNonPureOps]
      simp only [Nat.add_zero, Nat.mul_zero]
      omega
    · dsimp only [lSaltMacroBundle, compNonPureOps, exprNonPureOps, lSaltSQ]; omega
    · dsimp only [lSaltMacroBundle, compNonPureOps, exprNonPureOps, lSaltSQ]; omega
    · exact nomatch e
  have hgQ : ∀ g, compNonPureOps
      ((lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)).queryMacro g) ≤ 0 := by
    rintro ⟨⟩; dsimp only [lSaltMacroBundle, compNonPureOps, exprNonPureOps]; omega
  have hwtP : (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag =>
        (fun g' : I_pad.Tag => match g' with | .inl (.inl _) => 1 | _ => 0) (.inl g)) =
      (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag => match g with | .inl _ => 1 | _ => 0) := by
    funext g; rcases g with _ | _ <;> rfl
  have hwtG : (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag =>
        (fun g' : I_pad.Tag => match g' with | .inl (.inr (.inr _)) => 1 | _ => 0) (.inl g)) =
      (fun g : (withOpQ I_R Emb tbl (noStbl I_R)).Tag =>
        match g with | .inr (.inr _) => 1 | _ => 0) := by
    funext g; rcases g with _ | (_ | _) <;> rfl
  have qCongr {Γ t} (w₁ w₂ : (withOpQ I_R Emb tbl (noStbl I_R)).Tag → ℕ)
      (hw : ∀ g, w₁ g = w₂ g)
      (c : Comp (atomicFsOps ℓ Pt C encT) (withOpQ I_R Emb tbl (noStbl I_R)) Γ t) :
      c.queries w₁ (fun _ => 0) = c.queries w₂ (fun _ => 0) := by
    rw [show w₁ = w₂ from funext hw]
  have hqI1 : R_sh.init.queries
      (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    dsimp only [R_sh, mkSaltExtRed, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    refine (queries_inlR_zero _ _ _ _).trans_le ?_
    rw [hwtP]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2,
      Bool.and_self, ↓reduceIte, Comp.queries, Nat.zero_add, Nat.add_zero]
    rw [fsLiftC_renameM hw0 C encT,
      queries_renameM_zero,
      liftC_elimDynComp_queries_eq L I_R Emb tbl (noStbl _) hPureQ id0 id0]
    dsimp only [tbl]
    refine (qCongr _ _ (by rintro (_ | _) <;> rfl) _).trans_le
      ((liftC_queries_prim_le (C := C) (encT := encT) SaltPrfG I_R Emb
        (instDynComp L id0 id0 (reSampC f cI))).trans ?_)
    rw [← reSampC_instDynComp L f id0 id0 cI, compNonPureOps_reSampC_eq, hInitAt0]
    dsimp only [fsLSaltRedAtomic, compilePureRed]
    refine (compNonPureOps_compilePureComp_le
      (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)) swOpQ lSaltSQ (fun _ => 0)
      hopQ hsQ hgQ _).trans ?_
    dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC, Expr.v0,
      srcNonPureC, srcNonPureE, lSaltSQ]
    omega
  have hqI2 : R_sh.init.queries
      (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    dsimp only [R_sh, mkSaltExtRed, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    refine (queries_inlR_zero _ _ _ _).trans_le ?_
    rw [hwtG]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2,
      Bool.and_self, ↓reduceIte, Comp.queries, Nat.zero_add, Nat.add_zero]
    rw [fsLiftC_renameM hw0 C encT,
      queries_renameM_zero,
      liftC_elimDynComp_queries_eq L I_R Emb tbl (noStbl _) hPureQ id0 id0]
    refine (qCongr _ _ (by rintro (_ | (_ | _)) <;> rfl) _).trans_le
      ((liftC_queries_game_eq I_R Emb tbl
        (instDynComp L id0 id0 (reSampC f cI))).trans_le ?_)
    rw [← reSampC_instDynComp L f id0 id0 cI]
    refine (queries_reSampC (I := saltPrfTargetIface ℓ Pt) f (fun _ => 1) (fun _ => 0) _).trans_le ?_
    rw [hInitAt0]
    dsimp only [fsLSaltRedAtomic, compilePureRed]
    refine (compilePureComp_queries_le (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (by rintro ((e | ⟨⟩) | (_ | _ | e))
          · exact nomatch e
          · dsimp only [lSaltMacroBundle, sampleIdealComp, sampleU64Comp, Comp.queries]; omega
          · dsimp only [lSaltMacroBundle, Comp.queries]; omega
          · dsimp only [lSaltMacroBundle, Comp.queries]; omega
          · exact nomatch e)
      (by rintro ⟨⟩; dsimp only [lSaltMacroBundle, Comp.queries]; omega) _).trans ?_
    dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltInitC,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltBoolC, Comp.queries]
    omega
  have hqS1 : R_sh.handle.queries
      (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 16 := by
    dsimp only [R_sh, mkSaltExtRed, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    refine (queries_inlR_zero _ _ _ _).trans_le ?_
    rw [hwtP]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v2, Expr.v3,
      Bool.and_self, ↓reduceIte, Comp.queries, Nat.zero_add, Nat.add_zero]
    rw [fsLiftC_renameM hw0 C encT,
      queries_renameM_zero,
      liftC_elimDynComp_queries_eq L I_R Emb tbl (noStbl _) hPureQ id0 id0]
    dsimp only [tbl]
    refine (qCongr _ _ (by rintro (_ | _) <;> rfl) _).trans_le
      ((liftC_queries_prim_le (C := C) (encT := encT) SaltPrfG I_R Emb
        (instDynComp L id0 id0 (reSampC f cH))).trans ?_)
    rw [← reSampC_instDynComp L f id0 id0 cH, compNonPureOps_reSampC_eq, hHdlAt0]
    dsimp only [fsLSaltRedAtomic, compilePureRed, castHandle]
    refine (compNonPureOps_compilePureComp_le
      (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)) swOpQ lSaltSQ (fun _ => 0)
      hopQ hsQ hgQ _).trans ?_
    dsimp only [lSaltRedProg, lSaltEncC, lSaltDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
      saltOfE,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
      CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
      orE, eqChalSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqCE,
      eqSaltE,
      CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      srcNonPureC, srcNonPureE, swOpQ, lSaltSQ]
    decide
  have hqS2 : R_sh.handle.queries
      (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 := by
    dsimp only [R_sh, mkSaltExtRed, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    refine (queries_inlR_zero _ _ _ _).trans_le ?_
    rw [hwtG]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v2, Expr.v3,
      Bool.and_self, ↓reduceIte, Comp.queries, Nat.zero_add, Nat.add_zero]
    rw [fsLiftC_renameM hw0 C encT,
      queries_renameM_zero,
      liftC_elimDynComp_queries_eq L I_R Emb tbl (noStbl _) hPureQ id0 id0]
    refine (qCongr _ _ (by rintro (_ | (_ | _)) <;> rfl) _).trans_le
      ((liftC_queries_game_eq I_R Emb tbl
        (instDynComp L id0 id0 (reSampC f cH))).trans_le ?_)
    rw [← reSampC_instDynComp L f id0 id0 cH]
    refine (queries_reSampC (I := saltPrfTargetIface ℓ Pt) f (fun _ => 1) (fun _ => 0) _).trans_le ?_
    rw [hHdlAt0]
    dsimp only [fsLSaltRedAtomic, compilePureRed, castHandle]
    refine (compilePureComp_queries_le (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (by rintro ((e | ⟨⟩) | (_ | _ | e))
          · exact nomatch e
          · dsimp only [lSaltMacroBundle, sampleIdealComp, sampleU64Comp, Comp.queries]; omega
          · dsimp only [lSaltMacroBundle, Comp.queries]; omega
          · dsimp only [lSaltMacroBundle, Comp.queries]; omega
          · exact nomatch e)
      (by rintro ⟨⟩; dsimp only [lSaltMacroBundle, Comp.queries]; omega) _).trans ?_
    dsimp only [lSaltRedProg, lSaltEncC, lSaltDecC,
      CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
      Comp.queries]
    decide
  have hqF1 : R_sh.finish.queries
      (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    dsimp only [R_sh, mkSaltExtRed, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    refine (queries_inlR_zero _ _ _ _).trans_le ?_
    rw [hwtP]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v2,
      ↓reduceIte, Comp.queries, Nat.zero_add]
    rw [fsLiftC_renameM hw0 C encT,
      queries_renameM_zero,
      liftC_elimDynComp_queries_eq L I_R Emb tbl (noStbl _) hPureQ id0 id0]
    dsimp only [tbl]
    refine (qCongr _ _ (by rintro (_ | _) <;> rfl) _).trans_le
      ((liftC_queries_prim_le (C := C) (encT := encT) SaltPrfG I_R Emb
        (instDynComp L id0 id0 (reSampC f cF))).trans ?_)
    rw [← reSampC_instDynComp L f id0 id0 cF, compNonPureOps_reSampC_eq, hFinAt0]
    dsimp only [fsLSaltRedAtomic, compilePureRed]
    refine (compNonPureOps_compilePureComp_le
      (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0)) swOpQ lSaltSQ (fun _ => 0)
      hopQ hsQ hgQ _).trans ?_
    dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC,
      CryptoGames.Ratchet.LibsignalInst.Costed.eqBoolE, Expr.v0, Expr.v1, srcNonPureC, srcNonPureE]
    omega
  have hqF2 : R_sh.finish.queries
      (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    dsimp only [R_sh, mkSaltExtRed, fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed]
    refine (queries_inlR_zero _ _ _ _).trans_le ?_
    rw [hwtG]
    simp only [reSampR, liftC, liftE, guardQ, qFree, Expr.v0, Expr.v2,
      ↓reduceIte, Comp.queries, Nat.zero_add]
    rw [fsLiftC_renameM hw0 C encT,
      queries_renameM_zero,
      liftC_elimDynComp_queries_eq L I_R Emb tbl (noStbl _) hPureQ id0 id0]
    refine (qCongr _ _ (by rintro (_ | (_ | _)) <;> rfl) _).trans_le
      ((liftC_queries_game_eq I_R Emb tbl
        (instDynComp L id0 id0 (reSampC f cF))).trans_le ?_)
    rw [← reSampC_instDynComp L f id0 id0 cF]
    refine (queries_reSampC (I := saltPrfTargetIface ℓ Pt) f (fun _ => 1) (fun _ => 0) _).trans_le ?_
    rw [hFinAt0]
    dsimp only [fsLSaltRedAtomic, compilePureRed]
    refine (compilePureComp_queries_le (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (by rintro ((e | ⟨⟩) | (_ | _ | e))
          · exact nomatch e
          · dsimp only [lSaltMacroBundle, sampleIdealComp, sampleU64Comp, Comp.queries]; omega
          · dsimp only [lSaltMacroBundle, Comp.queries]; omega
          · dsimp only [lSaltMacroBundle, Comp.queries]; omega
          · exact nomatch e)
      (by rintro ⟨⟩; dsimp only [lSaltMacroBundle, Comp.queries]; omega) _).trans ?_
    dsimp only [lSaltRedProg, CryptoGames.Ratchet.LibsignalInst.Costed.lSaltFinishC, Comp.queries]
    omega
  exact ⟨hqI1, hqI2, hqS1, hqS2, hqF1, hqF2⟩

/-- Combined `cost`, `LayoutOK`, and `queries` bounds for `dynFsLSaltRed` (`R_dyn`). -/
private theorem dynFsLSaltRed_cost_lay_queries {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    (R_dyn.init.cost ≤ 2 ^ 28 ∧ R_dyn.handle.cost ≤ 2 ^ 28 ∧ R_dyn.finish.cost ≤ 2 ^ 28) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.finish)) ∧
    (R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 16 ∧
     R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 ∧
     R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0) := by
  intro _ _ _ _ _ _ _ _ _
  exact ⟨dynFsLSaltRed_cost_le (Pt := Pt) hWin hℓ C encT,
    dynFsLSaltRed_layoutOK (n_red := n_red) (qep := qep) (q := q)
      (Pt := Pt) hWin hPtFixed hℓ hWRAM C encT,
    dynFsLSaltRed_queries_le (Pt := Pt) hWin hℓ C encT⟩

/-- Tight dynamic `CompXBSum` bound (`≤ fsSlotActualXS ℓ n_red q`) for `R_dyn0.handle`. -/
private theorem dynFsLSaltRed_handle_compXBSum {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let _I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let L := pureOpLiftFs ℓ Pt C encT
    let f := fsSampFn ℓ Pt w hw0
    let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
    let R_dyn1 := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (elimDynRed L (mkSaltReSampRed hw0 (reSampC f R_ext.init) (reSampC f R_ext.handle) (reSampC f R_ext.finish)))
    let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
      sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
    ∃ XS : Env [R_dyn1.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ,
      CompXBSum A E EC R_dyn1.handle XS ∧
      (∀ (xIn : (IdentityKey × IdentityKey) × Unit) (t : (SlotG Pt ℓ).Domain)
        (s : R_dyn1.σ.denote),
        Q_ok t →
        s.2 = xIn.1 →
        ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) s.1 →
        ChalBound s.1.2 →
        XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q) := by
  intro hw0 _hI I_R _ _ I_pad A E EC L f R_ext R_dyn1 Q_ok
  have hfin : GsuppFiniteAll _ _ := saltPadA_gsuppFinite (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT SaltPrfG
  let padR := Computational.Proofs.ReductionDsl.OpQueryPad.padRestL ℓ Pt SaltPrfG
    (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT SaltPrfG).cov
  let A_unpad : AnsPred (withOpQ I_R Emb tbl (noStbl I_R)) := fun g x y => A (.inl g) x y
  let EC_unpad := Computational.Proofs.WordRAM.Session.ElimDynTransferBase.unpadEC
    (withOpQ I_R Emb tbl (noStbl I_R)) padR EC
  have hfin_unpad : GsuppFiniteAll (withOpQ I_R Emb tbl (noStbl I_R)) A_unpad :=
    Computational.Proofs.WordRAM.Compile.GsuppFiniteA.gsupp_finite_of_ansFinite A_unpad
      (fun g x => by
        have hq := gsupp_wireEval_query_eq A (.inl g)
          (.var .zero : Expr (atomicFsOps ℓ Pt C encT) [_] _) (.cons x .nil)
        exact hq ▸ hfin _)
  have hQok_to_Qin : ∀ t, Q_ok t →
      slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
    fun t ⟨⟨hqf, h60, _⟩, _⟩ => ⟨hqf, slotNatFit60_to_natFieldsFit hWin.1 t h60⟩
  let Γ_core : List (Ty (atomicSig ℓ Pt)) := [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]
  let Γ_encD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT PlainT :: Γ_core
  let Γ_decD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT wireSaltCtT :: Γ_core
  let Γ_mkD : List (Ty (atomicSig ℓ Pt)) := derivedMsgKeysT :: Γ_encD
  let encExt : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
      (.prod slotAdT PlainT :: [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    compilePureComp (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
      (lSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
        (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))
  let decExt : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (saltPrfTargetIface ℓ Pt)
      (.prod slotAdT wireSaltCtT :: [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q])
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    compilePureComp (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
      (lSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
        (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))
  let C_enc : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR
      (liftC I_R Emb tbl (noStbl I_R) (reSampC f (elimDynComp L encExt)))
  let C_dec : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_decD
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    Comp.inlR (withOpQ I_R Emb tbl (noStbl I_R)) padR
      (liftC I_R Emb tbl (noStbl I_R) (reSampC f (elimDynComp L decExt)))
  let saltArgEncD : Expr (atomicFsOps ℓ Pt C encT) Γ_encD BV256 :=
    .letE (.fst (.var .zero)) (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero)))
  let prfQryEncD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD derivedMsgKeysT :=
    saltLiftC hw0 C encT (.bind (.ret saltArgEncD)
      (compWkTop1 (Comp.query (I := saltPrfTargetIface ℓ Pt) () (.var .zero))))
  let idealArgD : Expr (atomicFsOps ℓ Pt C encT) Γ_mkD slotAdT := .fst (.var (.succ .zero))
  let idealRetD : Expr (atomicFsOps ℓ Pt C encT) (wireSaltCtT :: Γ_mkD)
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .pair (.inl (.some (.var .zero)))
      (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
        (.some (.pair (.fst (.var (.succ (.succ .zero)))) (.var .zero))))
  let idealWkC : Comp (atomicFsOps ℓ Pt C encT) I_pad (slotAdT :: Γ_mkD) wireSaltCtT :=
    saltLiftC hw0 C encT (compWkTop1 (Γ := Γ_mkD) (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := saltPrfTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
  let idealBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .bind (.bind (.ret idealArgD) idealWkC) (.ret idealRetD)
  let realExtExpr := (compilePureExpr (lSaltMacroBundleExt (Pt := Pt) ℓ C encT)
    (Γ := .base .msgKey :: .prod (slotAdTy Pt ℓ) (.base .plain) :: saltRedStTy (Pt := Pt) ℓ ::
      [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q])
    (t := .prod (.sum (.opt (lctTy Pt ℓ)) (.opt (.base .plain))) (saltRedStTy (Pt := Pt) ℓ))
    (.pair (.inl (.some (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C clampedProtoSignalCodec
        ℓ encT defaultIdOf 1 (.var .zero) (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))))
      (.pair (.fst (.var (.succ (.succ .zero))))
        (.some (.pair (.fst (.var (.succ .zero)))
          (CryptoGames.Ratchet.LibsignalInst.Costed.encKE C clampedProtoSignalCodec
            ℓ encT defaultIdOf 1 (.var .zero) (.fst (.var (.succ .zero)))
            (.snd (.var (.succ .zero)))))))))
  let realBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    Comp.inlR _ _ (liftE I_R Emb tbl (noStbl _)
      (Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr L realExtExpr))
  have hCencEq : C_enc =
      .ite (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true))
        (.ret (.pair (.inl .none) (.var (.succ .zero))))
        (.bind prfQryEncD (.ite (.fst (.var (.succ (.succ .zero)))) idealBrD realBrD)) := by
    dsimp only [C_enc, encExt, lSaltEncC, CryptoGames.Ratchet.LibsignalInst.Costed.isSomeE,
      CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
      CryptoGames.Ratchet.LibsignalInst.Costed.sampleSaltIdealC,
      lSaltMacroBundleExt, lSaltMacroBundle, compilePureComp, compilePureExpr,
      elimDynComp, Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr]
    simp only [reSampC, liftC, qFree]
    rfl
  obtain ⟨X_wkD, hWkSumD, hWkLeD⟩ := compXBSum_dyn_sampleIdealComp hWin hw0 hLaw hPtFixed
    hℓ hWRAM C encT (qep := qep) (q := q) (Γ := Γ_mkD)
  let P_idD : Env Γ_mkD → Prop := fun ρ' =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')).1 ∧
    ValFitsW w (aEnc ℓ Pt) slotAdT (envHd (envTl ρ')).1
  have hId1D := compXBSum_bind_of_finite hfin (.ret idealArgD _ fun _ => le_refl 0) hWkSumD P_idD
    (fun _ a => SlotAdBound (sessSendMaxSlot ℓ) a ∧ ValFitsW w (aEnc ℓ Pt) slotAdT a)
    (fun _ => 1210000 * ℓ + 2 ^ 30)
    (fun ρ' hp a ha => by
      cases mem_gsupp_pure ha
      dsimp only [Γ_mkD, Γ_encD, Γ_core] at ρ' hp ⊢
      cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hp)
    (fun ρ' _ a ha => hWkLeD (.cons a ρ') ha.1 ha.2)
  have hId2D := compXBSum_bind_of_finite hfin hId1D.1 (.ret idealRetD _ fun _ => le_refl 0) P_idD
    (fun _ _ => True) (fun _ => 0)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_refl 0)
  have hRealSumD : CompXBSum A E EC realBrD (exactX A E EC realBrD) :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin realBrD)
  let X_innerD : Env Γ_mkD → ℕ := fun ρ' =>
    if (Expr.fst (.var (.succ (.succ .zero))) : Expr (atomicFsOps ℓ Pt C encT) Γ_mkD .bool).eval ρ' then
      bindSumBound I_pad A (.bind (.ret idealArgD) idealWkC)
        (bindSumBound I_pad A (.ret idealArgD) (fun _ => 0) X_wkD P_idD
          (fun _ => 1210000 * ℓ + 2 ^ 30))
        (fun _ => 0) P_idD (fun _ => 0) ρ'
    else exactX A E EC realBrD ρ'
  have hInnerSumD : CompXBSum A E EC
      (.ite (.fst (.var (.succ (.succ .zero)))) idealBrD realBrD) X_innerD :=
    .ite _ _ _ _ _ X_innerD hId2D.1 hRealSumD fun ρ' => by
      change 0 + X_innerD ρ' ≤ X_innerD ρ'; rw [Nat.zero_add]
  have hPrfEncSumD : CompXBSum A E EC prfQryEncD (exactX A E EC prfQryEncD) :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin prfQryEncD)
  have hcapPRed : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hWRAM
  have hqSaltArgEncD : qFree (fsTblAdv ℓ Pt C encT SaltPrfG) saltArgEncD = true := by
    rw [qFree_salt_eq_slot]
    dsimp only [saltArgEncD, Expr.wkTop1, qFree]
    rw [qFree_renameM_eq]; rfl
  let P_noneD : Env Γ_encD → Prop := fun ρ =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
    ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd ρ) ∧
    ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) (envHd (envTl ρ)) ∧
    ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q (envHd (envTl (envTl ρ)))
  have hNoneSumD := compXBSum_bind_of_finite hfin hPrfEncSumD hInnerSumD P_noneD
    (fun _ mk => ValFitsW w (aEnc ℓ Pt) derivedMsgKeysT mk)
    (fun _ => 1210000 * ℓ + 2 ^ 30)
    (fun ρ _ mk hmk => by
      dsimp only [prfQryEncD, saltArgEncD] at hmk
      rw [saltLiftC_bind_ret_letE_prfQuery hw0 C encT _ _ hqSaltArgEncD] at hmk
      dsimp only [wireEval] at hmk
      obtain ⟨s0, _, hy⟩ := mem_gsupp_bind hmk
      exact valFitsW_of_fsSaltPadA (ℓ := ℓ) (Pt := Pt) (n := n_red) (C := C) (encT := encT)
        (hw := hw0) hWin.1 hcapPRed (saltChalTag ℓ Pt C encT w hw0) s0 mk
        (gsupp_query_inr_subset _ _ _ hy))
    (fun ρ hp mk hmk => by
      dsimp only [X_innerD]
      cases hb : (Expr.fst (.var (.succ (.succ .zero))) :
          Expr (atomicFsOps ℓ Pt C encT) Γ_mkD .bool).eval (.cons mk ρ)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [Γ_encD, Γ_core] at ρ hp ⊢
        cases ρ with | cons am ρ1 => cases ρ1 with | cons st ρ2 => cases ρ2 with
        | cons qv ρ3 => cases ρ3 with | cons ids ρ4 => cases ρ4 with | nil =>
          have hid : (.cons mk (.cons am (.cons st (.cons qv (.cons ids .nil)))) : Env Γ_mkD) =
              appendEnv (.cons mk (.cons am (.cons st (.cons qv .nil)))) (.cons (ids.1, ids.2) .nil) := rfl
          rw [hid]
          dsimp only [realBrD]
          rw [exactX_inlR_eq]
          have htr := Computational.Proofs.WordRAM.Session.ElimDynTransfer.exactX_liftE_elimDynExpr_le
            emb I_R Emb tbl (noStbl _) hTbl A_unpad hfin_unpad E EC_unpad ids.1 ids.2 realExtExpr
            (.cons mk (.cons am (.cons st (.cons qv .nil))))
          have hinstE : Computational.Proofs.WordRAM.Session.DynIdBase.instDynExpr L ids.1 ids.2
              realExtExpr =
              (Expr.pair
                (.inl (.some (Expr.letE
                  (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
                  (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT (idsOf ids.1 ids.2))))))
                (.pair (.fst (.var (.succ (.succ .zero))))
                  (.some (.pair (.fst (.var (.succ .zero)))
                    (Expr.letE
                      (.pair (.var .zero) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero)))))
                      (Expr.wkTop1 (aeadKEncExpr ℓ Pt C encT (idsOf ids.1 ids.2)))))))) := by
            dsimp only [realExtExpr, lSaltMacroBundleExt]
            exact Eq.trans
              (Computational.Proofs.WordRAM.Session.DynIdsFsSim.instDynExpr_compilePureExpr
                (O₁ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
                (O₁' := Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT (idsOf ids.1 ids.2))
                Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpMap
                (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swDomEq ℓ C encT (idsOf ids.1 ids.2))
                (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swCodEq ℓ C encT (idsOf ids.1 ids.2))
                L ids.1 ids.2
                Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy
                Computational.Proofs.ReductionDsl.FsAtomicBundles.swToDen _ _
                (lSaltMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro
                (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf ids.1 ids.2)).sampMacro
                (lSaltMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro
                (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf ids.1 ids.2)).queryMacro
                (Computational.Proofs.WordRAM.Session.DynIdsFsSim.instDynExpr_swOpMacroExt ℓ C encT ids.1 ids.2)
                _)
              rfl
          have hstat := exactX_static_realBr_le hWin hw0 hLaw hPtFixed hℓ hWRAM C encT
            (idsOf ids.1 ids.2) mk am st qv hmk hp.2.1 hp.2.2.1 hp.2.2.2 hp.1
          dsimp only [saltLiftE] at hstat
          rw [exactX_inlR_eq] at hstat
          have hnoE : noLIdsE realExtExpr = true := by
            dsimp only [realExtExpr]
            refine noLIdsE_compilePureExpr_on _ (swNoIdsP (Pt := Pt) C encT)
              (noLIdsE_swOpMacroExt_noIds (Pt := Pt) (ℓ := ℓ) C encT) _ ?_
            dsimp only [swNoIdsP,
              CryptoGames.Ratchet.LibsignalInst.Costed.encKE,
              Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, ExprOps]
            simp only [and_self]
          have hmaxE : maxLIdsE realExtExpr = 0 := maxLIdsE_eq_zero_of_noLIds realExtExpr hnoE
          rw [hinstE, hmaxE, Nat.mul_zero, Nat.add_zero] at htr
          exact (htr.trans hstat).trans (by omega)
      · simp only [↓reduceIte]
        have hp_id : P_idD (.cons mk ρ) := ⟨hp.1, hp.2.1.1⟩
        rw [hId2D.2 (.cons mk ρ) hp_id, hId1D.2 (.cons mk ρ) hp_id]
        omega)
  let X_encD : Env Γ_encD → ℕ := fun ρ =>
    if (Expr.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) :
        Expr (atomicFsOps ℓ Pt C encT) Γ_encD .bool).eval ρ
    then 0
    else bindSumBound I_pad A prfQryEncD (exactX A E EC prfQryEncD) X_innerD P_noneD
      (fun _ => 1210000 * ℓ + 2 ^ 30) ρ
  have hCencSum : CompXBSum A E EC C_enc X_encD := by
    rw [hCencEq]
    refine .ite _ _ _ _ _ X_encD (.ret _ _ fun _ => le_refl 0) hNoneSumD.1 fun ρ => ?_
    have hex0 : exprExtra E
        (.caseOpt (.snd (.var (.succ .zero))) (.bool false) (.bool true) : Expr _ Γ_encD .bool) ρ = 0 := by
      dsimp only [Γ_encD, Γ_core] at ρ
      cases ρ with | cons _ ρ1 => cases ρ1 with | cons st _ =>
        dsimp only [exprExtra, Expr.eval]; simp only [Env.get_cons_zero, Env.get_cons_succ]
        cases st.2 <;> rfl
    rw [hex0, Nat.zero_add]
  have hCdecSum : CompXBSum A E EC C_dec (exactX A E EC C_dec) :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin C_dec)
  let C_core : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_core
      (.prod (saltReplyAT ℓ Pt) (saltStAT ℓ Pt)) :=
    .caseSum (.var (.succ .zero)) C_enc C_dec
  let X_core : Env Γ_core → ℕ := fun ρ =>
    match (envHd (envTl ρ)) with
    | .inl am => X_encD (.cons am ρ)
    | .inr ac => exactX A E EC C_dec (.cons ac ρ)
  have hCoreSum : CompXBSum A E EC C_core X_core := by
    refine .caseSum (.var (.succ .zero)) C_enc C_dec X_encD (exactX A E EC C_dec) X_core
      hCencSum hCdecSum fun ρ => ?_
    cases ρ with | cons st ρ1 => cases ρ1 with | cons qv _ =>
      dsimp only [X_core, exprExtra, Expr.eval, envHd, envTl]
      simp only [Env.get_cons_zero, Env.get_cons_succ]
      cases qv <;> simp only [Sum.elim_inl, Sum.elim_inr, Nat.zero_add, le_rfl]
  let R_rs0 := mkSaltReSampRed hw0
    (reSampC f R_ext.init)
    (Comp.caseSum (.var (.succ .zero)) (reSampC f encExt) (reSampC f decExt))
    (reSampC f R_ext.finish)
  let R_dyn1' := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L R_rs0)
  have hHdlEq : R_dyn1.handle =
      .bind (.ret (.snd .v0))
        (.bind (.ret .v2)
          (.bind (.ret (.fst .v2))
            (.bind (C_core.renameM ren3)
              (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))) := by
    change R_dyn1'.handle = _
    dsimp only [R_dyn1', R_rs0, mkSaltReSampRed, fsLiftRest1, liftRestRed, liftRed, inlRed,
      elimDynRed, elimDynComp, Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr,
      Computational.Proofs.WordRAM.Session.DynIdBase.wkBotVar,
      liftC, liftE, guardQ, qFree, Comp.inlR, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    simp only [Bool.and_self, ↓reduceIte, Comp.inlR]
    rw [← reSampC_elimDynComp L f encExt, ← reSampC_elimDynComp L f decExt,
      fsLiftC_renameM hw0 C encT, inlR_renameM_symm]
    rfl
  let XS : Env [R_dyn1.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ := fun ρ =>
    X_core (.cons (envHd ρ).1 (.cons (envHd (envTl ρ)) (.cons (envHd ρ).2 .nil)))
  have hXSSum : CompXBSum A E EC R_dyn1.handle XS := by
    rw [hHdlEq]
    have hRenSum := hCoreSum.renameM
      (ren3 (a := saltStAT ℓ Pt) (b := (slotOtccaCodec ℓ Pt).Q) (c := IdsT ℓ Pt)
        (Γ := [R_dyn1.σ, (slotOtccaCodec ℓ Pt).Q]))
    have h4 : CompXBSum A E EC
        (.bind (C_core.renameM ren3) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))
        (fun ρ4 => X_core (envRen ren3 ρ4)) :=
      .bind _ _ _ (fun _ => 0) _ hRenSum (.ret _ _ fun _ => le_refl 0)
        (fun _ => ⟨le_rfl, fun _ _ => by omega⟩)
    have h3 : CompXBSum A E EC
        (.bind (.ret (.fst .v2))
          (.bind (C_core.renameM ren3) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)))))
        (fun ρ3 => X_core (.cons (ρ3.get (.succ (.succ .zero))).1
          (.cons (ρ3.get .zero) (.cons (ρ3.get (.succ .zero)) .nil)))) :=
      .bind _ _ (fun _ => 0) _ _ (.ret _ _ fun _ => le_refl 0) h4
        (fun ρ3 => ⟨Nat.zero_le _, fun x hx => by
          cases mem_gsupp_pure hx
          cases ρ3 with | cons qv r1 => cases r1 with | cons ids r2 => cases r2 with
          | cons s0 _ => exact le_of_eq (Nat.zero_add _)⟩)
    have h2 : CompXBSum A E EC
        (.bind (.ret .v2)
          (.bind (.ret (.fst .v2))
            (.bind (C_core.renameM ren3) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
        (fun ρ2 => X_core (.cons (ρ2.get (.succ .zero)).1
          (.cons (ρ2.get (.succ (.succ .zero))) (.cons (ρ2.get .zero) .nil)))) :=
      .bind _ _ (fun _ => 0) _ _ (.ret _ _ fun _ => le_refl 0) h3
        (fun ρ2 => ⟨Nat.zero_le _, fun x hx => by
          cases mem_gsupp_pure hx
          cases ρ2 with | cons ids r1 => cases r1 with | cons s0 r2 => cases r2 with
          | cons qv _ => exact le_of_eq (Nat.zero_add _)⟩)
    refine .bind _ _ (fun _ => 0) _ XS (.ret _ _ fun _ => le_refl 0) h2
      (fun ρ1 => ⟨Nat.zero_le _, fun x hx => by
        cases mem_gsupp_pure hx
        cases ρ1 with | cons s0 r1 => cases r1 with | cons qv r2 => cases r2 with
        | nil => exact le_of_eq (Nat.zero_add _)⟩)
  have hXS_le0 : ∀ (xIn : (IdentityKey × IdentityKey) × Unit) (t : (SlotG Pt ℓ).Domain)
      (s : (saltStAT ℓ Pt).denote × (IdentityKey × IdentityKey)),
      Q_ok t → s.2 = xIn.1 → ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) s.1 → ChalBound s.1.2 →
      XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q := by
    intro ⟨⟨idA, idB⟩, ⟨⟩⟩ t ⟨st, ids⟩ ht hids hstFit hChal
    dsimp only at hids; subst hids
    have hQin := hQok_to_Qin t ht
    have hqvFit : ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) :=
      valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    rcases t with ⟨a, m⟩ | ⟨a, c⟩
    · have hadB := slotQueryFit_enc_bound a m hQin.1
      let ρ_e : Env Γ_encD :=
        .cons (slotAdV a, m) (.cons st (.cons (.inl (slotAdV a, m)) (.cons (idA, idB) .nil)))
      change X_encD ρ_e ≤ fsSlotActualXS ℓ n_red q
      dsimp only [X_encD, ρ_e]
      cases hch : st.2 with
      | some _ =>
          simp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hch, ↓reduceIte]
          exact Nat.zero_le _
      | none =>
          simp only [Expr.eval, Env.get_cons_zero, Env.get_cons_succ, hch,
            Bool.false_eq_true, ↓reduceIte]
          change bindSumBound I_pad A prfQryEncD (exactX A E EC prfQryEncD) X_innerD P_noneD
            (fun _ => 1210000 * ℓ + 2 ^ 30) ρ_e ≤ fsSlotActualXS ℓ n_red q
          have hp_e : P_noneD ρ_e := ⟨hadB, hqvFit, hstFit, hqvFit⟩
          rw [hNoneSumD.2 ρ_e hp_e]
          have hPrfX : exactX A E EC prfQryEncD ρ_e ≤ 2 ^ 20 := by
            dsimp only [prfQryEncD, saltArgEncD]
            rw [saltLiftC_bind_ret_letE_prfQuery hw0 C encT _ _ hqSaltArgEncD]
            dsimp only [exactX]
            have hex0 : exprExtra E
                (.letE (.fst (.var .zero))
                  (Expr.wkTop1 (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))))
                ρ_e = 0 := rfl
            rw [hex0, Nat.zero_add]
            refine csSup_image_le_of_bdd (hfin _) _ (2 ^ 20) (fun s0 _ => ?_)
            have hq := saltPrfQC_queryX_chal_le (ℓ := ℓ) (Pt := Pt) (n := n_red) hw0 C encT s0
            change 0 + (saltEC ℓ Pt C encT w hw0 n_red).queryX (.inl (.inr (.inr ()))) s0 ≤ 2 ^ 20
            omega
          dsimp only [fsSlotActualXS]
          omega
    · have hpfB :
          SlotAdBound (ℓ := ℓ) (Pt := Pt)
            (Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessQueryMaxFs ℓ n_red + 2 ^ 16)
            (slotAdV (ℓ := ℓ) (Pt := Pt) a) ∧
          WireSaltCtBound (ℓ := ℓ) (Pt := Pt)
            (Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessQueryMaxFs ℓ n_red + 2 ^ 16)
            (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c) := by
        have hpf := ht.1.2.2
        dsimp only [Computational.Proofs.WordRAM.Session.BankedSessionSpecs.slotPairFit] at hpf
        refine ⟨Computational.Proofs.WordRAM.Session.FsSimSlotBase.slotAdBound_of_enc_len
            (ℓ := ℓ) (Pt := Pt) _
            (by rw [Computational.Proofs.WordRAM.Session.FsWireSurj.slotAdOfV_slotAdV]; exact hpf.1),
          ?_⟩
        have hc := encode_wireSaltCtOfV_len (ℓ := ℓ) (Pt := Pt) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
        rw [Computational.Proofs.WordRAM.Session.FsWireSurj.wireSaltCtOfV_wireSaltCtV] at hc
        change 9 * (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c).1.1.length + 1 ≤
          Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessQueryMaxFs ℓ n_red + 2 ^ 16
        omega
      let ac := (slotAdV (ℓ := ℓ) (Pt := Pt) a, wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
      let qv : (slotOtccaCodec ℓ Pt).Q.denote := .inr ac
      change exactX A E EC C_dec (.cons ac (.cons st (.cons qv (.cons (idA, idB) .nil)))) ≤
        fsSlotActualXS ℓ n_red q
      have hid : (.cons ac (.cons st (.cons qv (.cons (idA, idB) .nil))) : Env Γ_decD) =
          appendEnv (.cons ac (.cons st (.cons qv .nil))) (.cons (idA, idB) .nil) := rfl
      rw [hid]
      dsimp only [C_dec]
      rw [exactX_inlR_eq, reSampC_elimDynComp L (I := saltPrfTargetIface ℓ Pt) f decExt]
      have htr := exactX_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl A_unpad hfin_unpad E EC_unpad
        idA idB (reSampC (I := saltPrfTargetIface ℓ Pt) f decExt) (.cons ac (.cons st (.cons qv .nil)))
      have hinstD : instDynComp L idA idB (reSampC (I := saltPrfTargetIface ℓ Pt) f decExt) =
          reSampC (I := saltPrfTargetIface ℓ Pt) f
            (compilePureComp (lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
              (lSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1
                (Γ := [CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ |>.Q]))) := by
        rw [← reSampC_instDynComp]
        refine congrArg (reSampC (I := saltPrfTargetIface ℓ Pt) f) ?_
        dsimp only [decExt, lSaltMacroBundleExt]
        exact Eq.trans
          (Computational.Proofs.WordRAM.Session.DynIdsFsSim.instDynComp_compilePureComp
            (O₁ := Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
            (O₁' := Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpsOf (Pt := Pt) ℓ C encT (idsOf idA idB))
            Computational.Proofs.WordRAM.Session.DynIdsFsSim.swOpMap
            (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swDomEq ℓ C encT (idsOf idA idB))
            (Computational.Proofs.WordRAM.Session.DynIdsFsSim.swCodEq ℓ C encT (idsOf idA idB))
            L idA idB
            Computational.Proofs.ReductionDsl.FsAtomicBundles.swBaseTy
            Computational.Proofs.ReductionDsl.FsAtomicBundles.swToDen _ _ _ _ _ _
            (Computational.Proofs.WordRAM.Session.DynIdsFsSim.instDynExpr_swOpMacroExt ℓ C encT idA idB)
            (fun _ => Computational.Proofs.WordRAM.Session.DynIdBase.instDynComp_liftStaticC _ _ _ _)
            (fun _ => Computational.Proofs.WordRAM.Session.DynIdBase.instDynComp_liftStaticC _ _ _ _)
            _)
          rfl
      let capDec : ℕ :=
        Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessQueryMaxFs ℓ n_red + 2 ^ 16
      have hcapDec : capDec ≤ sessQueryMaxSlot ℓ n_red := by
        dsimp only [capDec, Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessQueryMaxFs,
          sessQueryMaxSlot]
        omega
      have hstat := exactX_static_decLifted_cap_le hWin hw0 hLaw hPtFixed hℓ hWRAM C encT
        (idsOf idA idB) capDec hcapDec ac st qv hqvFit hstFit hqvFit hChal hpfB.1 hpfB.2
      dsimp only [saltLiftC] at hstat
      rw [exactX_inlR_eq] at hstat
      have hnoD : noLIdsC decExt = true := by
        obtain ⟨hsmp, hqry⟩ := noLIdsC_lSaltMacroBundleExt_parts (Pt := Pt) C encT (ℓ := ℓ)
        refine noLIdsC_compilePureComp_on _ (swNoIdsP (Pt := Pt) C encT)
          (noLIdsE_swOpMacroExt_noIds (Pt := Pt) (ℓ := ℓ) C encT) hsmp hqry _ ?_
        dsimp only [swNoIdsP,
          lSaltDecC, orE, eqChalSomeE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqADE,
          CryptoGames.Ratchet.LibsignalInst.Costed.eqCE, eqSaltE, saltOfE,
          CryptoGames.Ratchet.LibsignalInst.Costed.querySaltPrfC,
          CryptoGames.Ratchet.LibsignalInst.Costed.decKE,
          Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, CompOps, ExprOps]
        simp only [and_self]
      have hmaxD : maxLIdsC (reSampC (I := saltPrfTargetIface ℓ Pt) f decExt) = 0 :=
        maxLIdsC_eq_zero_of_noLIds _ (by rw [noLIdsC_reSampC]; exact hnoD)
      rw [hinstD, hmaxD, Nat.mul_zero, Nat.add_zero] at htr
      refine (htr.trans hstat).trans ?_
      dsimp only [fsSlotActualXS, capDec,
        Computational.Proofs.WordRAM.Session.BankedSessionSpecs.sessQueryMaxFs]
      omega
  exact ⟨XS, hXSSum, hXS_le0⟩

private theorem mkSaltReSampRed_eq_reSampR_atomic {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    mkSaltReSampRed hw0
      (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
        (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).init)
      (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
        (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).handle)
      (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
        (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).finish) =
    reSampR (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
      (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf) := rfl

private theorem mkSaltReSampRed_handle_eq {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    (fsLiftRest1 ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw0)
      (mkSaltReSampRed hw0
        (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
          (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).init)
        (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
          (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).handle)
        (reSampC (I := saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0)
          (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf).finish))).handle =
    saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT idOf) := rfl

attribute [local irreducible] lSaltAtomicHandleC

/-- Step postcondition (`slotRTSer.time`, `sessSlotAnsCap`, sigma split) and `DynReach` preservation
over completely opaque `(rI, rH, rF)` and `(sI, sH, sF)` shells (`mkSaltReSampRed`). -/
private theorem dynFsLSaltRed_handle_post_and_reach {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (rI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT))
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (rH : Comp (dynExtOps (atomicFsOps ℓ Pt C encT))
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)))
    (rF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT))
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [saltStAT ℓ Pt, .bool] .bool)
    (sI : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT)
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (sH : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT)
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)))
    (sF : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT)
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [saltStAT ℓ Pt, .bool] .bool)
    (hrH_inst : ∀ idA idB, instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB rH = sH idA idB) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let L := pureOpLiftFs ℓ Pt C encT
    let R_sh := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L (mkSaltReSampRed hw0 rI rH rF))
    let RL0 := fun idA idB => fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (mkSaltReSampRed hw0 (sI idA idB) (sH idA idB) (sF idA idB))
    let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
      sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    ∀ (Reach0 : IdentityKey → IdentityKey → ℕ → (saltStAT ℓ Pt).denote → Prop)
      (_hFS0 : ∀ idA idB rem t (st : (saltStAT ℓ Pt).denote), Q_in t → Reach0 idA idB (rem + 1) st →
        compFitsW w (aEnc ℓ Pt) A (RL0 idA idB).handle
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
      (_hRS0 : ∀ idA idB rem t (st : (saltStAT ℓ Pt).denote),
        rem < fsQ q → Q_in t → Reach0 idA idB (rem + 1) st →
        ∀ (v : (slotOtccaCodec ℓ Pt).R.denote × (saltStAT ℓ Pt).denote),
          v ∈ gsupp I_pad A (wireEval (RL0 idA idB).handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) →
          SlotRespOK ℓ t v.1 ∧
          2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          Reach0 idA idB rem v.2)
      (_hsH_chal : ∀ idA idB t (st : (saltStAT ℓ Pt).denote)
        (v : (slotOtccaCodec ℓ Pt).R.denote × (saltStAT ℓ Pt).denote),
        Q_in t →
        ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) →
        ChalBound st.2 →
        SlotRespOK ℓ t v.1 →
        v ∈ gsupp I_pad A (wireEval (RL0 idA idB).handle
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) →
        ChalBound v.2.2),
      let DynReach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_sh.σ.denote → Prop :=
        fun xIn k s =>
          s.2 = xIn.1 ∧
          ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) s.1 ∧
          ChalBound s.1.2 ∧
          Reach0 xIn.1.1 xIn.1.2 k s.1
      ∀ xIn k t s, k < fsQ q → Q_ok t → DynReach xIn (k + 1) s →
        ∀ v ∈ gsupp I_pad A (wireEval R_sh.handle
            (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          (let outBits := (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1
           outBits.length ≤ sessSlotAnsCap ℓ t ∧
           BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
             BitCodec.encode t ++ outBits) ∧
          DynReach xIn k v.2 := by
  intro hw0 _hI I_R _ _ I_pad A L R_sh RL0 Q_ok Q_in Reach0 hFS0 hRS0 hsH_chal DynReach
  let emb := pureOpEmbFs ℓ Pt C encT
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT SaltPrfG
  have hQok_to_Qin : ∀ t, Q_ok t → Q_in t :=
    fun t ⟨⟨hqf, h60, _⟩, _⟩ => ⟨hqf, slotNatFit60_to_natFieldsFit hWin.1 t h60⟩
  intro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨hids, hstFit, hChal, hRst⟩ v hv
  dsimp only at hids; subst ids
  have hQin := hQok_to_Qin t ht
  have hqvFit : ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) :=
    valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
  let padR := Computational.Proofs.ReductionDsl.OpQueryPad.padRestL ℓ Pt SaltPrfG
    Computational.Proofs.ReductionDsl.OpQueryPad.fsCov
  replace hv : v ∈ gsupp (withOpQ I_R Emb tbl (noStbl I_R)) (fun g x y => A (.inl g) x y)
      (wireEval (liftC I_R Emb tbl (noStbl I_R)
        (elimDynRed L (mkSaltReSampRed hw0 rI rH rF)).handle)
        (.cons (st, idA, idB) (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) :=
    Eq.mp (congrArg (v ∈ ·) (gsupp_inlR_eq (withOpQ I_R Emb tbl (noStbl I_R)) padR A _ _)) hv
  let qv := (slotOtccaCodec ℓ Pt).qenc t
  have hRen3Hdl : ∀ ⦃u⦄ (m : Var [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt] u),
      (.cons st (.cons qv (.cons (idA, idB)
        (.cons (st, idA, idB) (.cons qv .nil)))) :
        Env [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt,
          .prod (saltStAT ℓ Pt) (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q]).get (ren3 m) =
      (.cons st (.cons qv (.cons (idA, idB) .nil)) :
        Env [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]).get m := by
    intro _ m
    rcases m with _ | (_ | (_ | m))
    · rfl
    · rfl
    · rfl
    · exact nomatch m
  dsimp only [mkSaltReSampRed, elimDynRed, liftC, liftE, guardQ, qFree,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hv
  rw [fsLiftC_renameM hw0 C encT] at hv
  simp only [Bool.and_self, ↓reduceIte, wireEval] at hv
  obtain ⟨ids0, hids0, hv1⟩ := mem_gsupp_bind hv
  have hids0_eq : ids0 = (idA, idB) := mem_gsupp_pure hids0; subst ids0
  obtain ⟨qv0, hqv0, hv2⟩ := mem_gsupp_bind hv1
  have hqv0_eq : qv0 = qv := mem_gsupp_pure hqv0; subst qv0
  obtain ⟨st0, hst0, hv3⟩ := mem_gsupp_bind hv2
  have hst0_eq : st0 = st := mem_gsupp_pure hst0; subst st0
  obtain ⟨v0, hv0, hv4⟩ := mem_gsupp_bind hv3
  have hv4_eq : v = (v0.1, (v0.2, (idA, idB))) := mem_gsupp_pure hv4; subst v
  rw [wireEval_renameM_eq
    (ρ₁ := .cons st (.cons qv (.cons (idA, idB) .nil))) _ _ hRen3Hdl] at hv0
  change v0 ∈ gsupp (withOpQ I_R Emb tbl (noStbl I_R)) (fun g x y => A (.inl g) x y)
    (wireEval (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L rH))
      (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))) at hv0
  rw [wireEval_liftC_elimDynComp_eq emb I_R Emb tbl (noStbl _) hTbl idA idB, hrH_inst idA idB] at hv0
  replace hv0 : v0 ∈ gsupp I_pad A
      (wireEval (RL0 idA idB).handle (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) :=
    Eq.mpr (congrArg (v0 ∈ ·) (gsupp_inlR_eq (withOpQ I_R Emb tbl (noStbl I_R)) padR A _ _)) hv0
  obtain ⟨hrok, htime, hR0'⟩ := hRS0 idA idB k t st hk hQin hRst v0 hv0
  have hStatFS := hFS0 idA idB k t st hQin hRst
  have hv0Fit := compFitsW_val w (aEnc ℓ Pt) A (RL0 idA idB).handle
    (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ⟨hstFit, hqvFit, trivial⟩ hStatFS v0 hv0
  have hCh' := hsH_chal idA idB t st v0 hQin hqvFit hChal hrok hv0
  have hPost :
      let outBits := (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v0.1
      outBits.length ≤ sessSlotAnsCap ℓ t ∧
      BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
        BitCodec.encode t ++ outBits := by
    rcases t with ⟨a, m⟩ | ⟨a, c⟩
    · rcases v0 with ⟨o | o, st'⟩
      · dsimp only [SlotRespOK, fsSlotAnsCap] at hrok
        have hbits := slotRTSer_bits_inl w o
        have hdecR : (gameOf (SlotG Pt ℓ)).decR (.inl (a, m))
            ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl o)) = o.map wireSaltCtOfV := by
          rw [hbits]
          exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inl (a, m)))
            (slotG_range_lawful hLaw (.inl (a, m))) default (o.map wireSaltCtOfV)
        have hsig := slotG_sigma_split (Pt := Pt) (ℓ := ℓ) (.inl (a, m)) (o.map wireSaltCtOfV)
        refine ⟨?_, ?_⟩
        · rw [hbits]; dsimp only [sessSlotAnsCap]; omega
        · rw [hdecR, hbits]; exact hsig
      · exact False.elim hrok
    · rcases v0 with ⟨o | o, st'⟩
      · exact False.elim hrok
      · have hbits := slotRTSer_bits_inr w o
        have hdecR : (gameOf (SlotG Pt ℓ)).decR (.inr (a, c))
            ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr o)) = o := by
          rw [hbits]
          exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inr (a, c)))
            (slotG_range_lawful hLaw (.inr (a, c))) default o
        have hsig := slotG_sigma_split (Pt := Pt) (ℓ := ℓ) (.inr (a, c)) o
        have hoLen : (BitCodec.encode o).length ≤ sessSlotAnsCap ℓ (.inr (a, c)) := by
          dsimp only [sessSlotAnsCap]
          cases o with
          | none => rw [encode_option_none_len]; omega
          | some m => rw [encode_option_some_len, encode_vec8_length]; omega
        refine ⟨?_, ?_⟩
        · rw [hbits]; exact hoLen
        · rw [hdecR, hbits]; exact hsig
  exact ⟨htime, hPost, ⟨rfl, hv0Fit.2, hCh', hR0'⟩⟩

private theorem dynFsLSaltRed_fits_and_initReach {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (rI : Comp (dynExtOps (atomicFsOps ℓ Pt C encT))
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (rH : Comp (dynExtOps (atomicFsOps ℓ Pt C encT))
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)))
    (rF : Comp (dynExtOps (atomicFsOps ℓ Pt C encT))
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [saltStAT ℓ Pt, .bool] .bool)
    (sI : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT)
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [.unit] (.prod .unit (saltStAT ℓ Pt)))
    (sH : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT)
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)))
    (sF : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT)
      (saltPrfTargetIfaceR ℓ Pt w (pos_of_ramWordWindow hWin))
      [saltStAT ℓ Pt, .bool] .bool)
    (hrI_eval : rI = .bind (.bind (.ret .unit) (.sample UniformSamplerTag.bool .unit))
      (.ret (.pair .unit (.pair (.var .zero) .none))))
    (hrI_inst : ∀ idA idB, instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB rI = sI idA idB)
    (hrH_inst : ∀ idA idB, instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB rH = sH idA idB)
    (hrF_inst : ∀ idA idB, instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB rF = sF idA idB) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let L := pureOpLiftFs ℓ Pt C encT
    let R_sh := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L (mkSaltReSampRed hw0 rI rH rF))
    let RL0 := fun idA idB => fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (mkSaltReSampRed hw0 (sI idA idB) (sH idA idB) (sF idA idB))
    let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
      sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    ∀ (Reach0 : IdentityKey → IdentityKey → ℕ → (saltStAT ℓ Pt).denote → Prop)
      (_hFI0 : ∀ idA idB, compFitsW w (aEnc ℓ Pt) A (RL0 idA idB).init (.cons () .nil))
      (_hFS0 : ∀ idA idB rem t (st : (saltStAT ℓ Pt).denote), Q_in t → Reach0 idA idB (rem + 1) st →
        compFitsW w (aEnc ℓ Pt) A (RL0 idA idB).handle
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
      (_hFF0 : ∀ idA idB rem (st : (saltStAT ℓ Pt).denote) b, Reach0 idA idB rem st →
        compFitsW w (aEnc ℓ Pt) A (RL0 idA idB).finish (.cons st (.cons b .nil)))
      (_hRI0 : ∀ idA idB (v : Unit × (saltStAT ℓ Pt).denote),
        v ∈ gsupp I_pad A (wireEval (RL0 idA idB).init (.cons () .nil)) →
        Reach0 idA idB (fsQ q) v.2),
      let DynReach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_sh.σ.denote → Prop :=
        fun xIn k s =>
          s.2 = xIn.1 ∧
          ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) s.1 ∧
          ChalBound s.1.2 ∧
          Reach0 xIn.1.1 xIn.1.2 k s.1
      (∀ xIn v, v ∈ gsupp I_pad A (wireEval R_sh.init (.cons xIn .nil)) →
        DynReach xIn (fsQ q) v.2) ∧
      (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
        compFitsW w (aEnc ℓ Pt) A R_sh.init (.cons xIn .nil)) ∧
      (∀ xIn k t s, k < fsQ q → Q_ok t → DynReach xIn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) A R_sh.handle
          (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ xIn k s b, k ≤ fsQ q → DynReach xIn k s →
        compFitsW w (aEnc ℓ Pt) A R_sh.finish (.cons s (.cons b .nil))) := by
  intro hw0 _hI I_R _ _ I_pad A L R_sh RL0 Q_ok Q_in Reach0 hFI0 hFS0 hFF0 hRI0 DynReach
  let emb := pureOpEmbFs ℓ Pt C encT
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) SaltPrfG
  let tbl := fsTblAdv ℓ Pt C encT SaltPrfG
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT SaltPrfG
  have hQok_to_Qin : ∀ t, Q_ok t → Q_in t :=
    fun t ⟨⟨hqf, h60, _⟩, _⟩ => ⟨hqf, slotNatFit60_to_natFieldsFit hWin.1 t h60⟩
  have hIdFit : ∀ ik : IdentityKey, ValFitsW w (aEnc ℓ Pt) ReductionDsl.IdKey ik := fun ik => by
    have hev := Computational.Proofs.ReductionDsl.FsAtomicOps.idKeyLitExpr_eval
      (Pt := Pt) ℓ C encT ik (.nil : Env [])
    dsimp only [idKeyLitExpr, opPure, Expr.eval] at hev
    exact hev ▸ (idKeyLitExpr_ok hWin hℓ hWRAM C encT ik (.nil : Env [])).1.2.1
  let padR := Computational.Proofs.ReductionDsl.OpQueryPad.padRestL ℓ Pt SaltPrfG
    Computational.Proofs.ReductionDsl.OpQueryPad.fsCov
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨⟨idA, idB⟩, ⟨⟩⟩ v hv
    have hRen2Init : ∀ ⦃u⦄ (k : Var [.unit, IdsT ℓ Pt] u),
        (.cons () (.cons (idA, idB) (.cons ((idA, idB), ()) .nil)) :
          Env [.unit, IdsT ℓ Pt, .prod (IdsT ℓ Pt) .unit]).get
          (Computational.Proofs.WordRAM.Session.DynIdBase.ren2 k) =
        (.cons () (.cons (idA, idB) .nil) : Env [.unit, IdsT ℓ Pt]).get k := by
      intro _ k
      rcases k with _ | (_ | k)
      · rfl
      · rfl
      · exact nomatch k
    replace hv : v ∈ gsupp (withOpQ I_R Emb tbl (noStbl I_R)) (fun g x y => A (.inl g) x y)
        (wireEval (liftC I_R Emb tbl (noStbl I_R)
          (elimDynRed L (mkSaltReSampRed hw0 rI rH rF)).init)
          (.cons ((idA, idB), ()) .nil)) :=
      Eq.mp (congrArg (v ∈ ·) (gsupp_inlR_eq (withOpQ I_R Emb tbl (noStbl I_R)) padR A _ _)) hv
    dsimp only [mkSaltReSampRed, elimDynRed, liftC, liftE, guardQ, qFree,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3] at hv
    rw [fsLiftC_renameM hw0 C encT] at hv
    simp only [Bool.and_self, ↓reduceIte, wireEval] at hv
    obtain ⟨ids0, hids0, hv1⟩ := mem_gsupp_bind hv
    have hids0_eq : ids0 = (idA, idB) := mem_gsupp_pure hids0; subst ids0
    obtain ⟨u0, hu0, hv2⟩ := mem_gsupp_bind hv1
    have hu0_eq : u0 = () := mem_gsupp_pure hu0; subst u0
    obtain ⟨v0, hv0, hv3⟩ := mem_gsupp_bind hv2
    have hv3_eq : v = (v0.1, (v0.2, (idA, idB))) := mem_gsupp_pure hv3; subst v
    rw [wireEval_renameM_eq (ρ₁ := .cons () (.cons (idA, idB) .nil)) _ _ hRen2Init] at hv0
    have hv0_ev := hv0
    rw [hrI_eval] at hv0_ev
    dsimp only [elimDynComp, Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr,
      Computational.Proofs.WordRAM.Session.DynIdBase.wkBotVar,
      liftC, liftE, guardQ, qFree, noStbl, wireEval] at hv0_ev
    obtain ⟨b0, _, hb0⟩ := mem_gsupp_bind hv0_ev
    have hv0_eq : v0 = ((), (b0, none)) := mem_gsupp_pure hb0
    change v0 ∈ gsupp (withOpQ I_R Emb tbl (noStbl I_R)) (fun g x y => A (.inl g) x y)
      (wireEval (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L rI))
        (appendEnv (.cons () .nil) (.cons (idA, idB) .nil))) at hv0
    rw [wireEval_liftC_elimDynComp_eq emb I_R Emb tbl (noStbl _) hTbl idA idB, hrI_inst idA idB] at hv0
    have hR0 := hRI0 idA idB v0
      (Eq.mpr (congrArg (v0 ∈ ·) (gsupp_inlR_eq (withOpQ I_R Emb tbl (noStbl I_R)) padR A _ _)) hv0)
    subst v0
    exact ⟨rfl, ⟨trivial, trivial⟩, trivial, hR0⟩
  · intro ⟨⟨idA, idB⟩, ⟨⟩⟩ hxIn
    have hRen2Init : ∀ ⦃u⦄ (k : Var [.unit, IdsT ℓ Pt] u),
        (.cons () (.cons (idA, idB) (.cons ((idA, idB), ()) .nil)) :
          Env [.unit, IdsT ℓ Pt, .prod (IdsT ℓ Pt) .unit]).get
          (Computational.Proofs.WordRAM.Session.DynIdBase.ren2 k) =
        (.cons () (.cons (idA, idB) .nil) : Env [.unit, IdsT ℓ Pt]).get k := by
      intro _ k
      rcases k with _ | (_ | k)
      · rfl
      · rfl
      · exact nomatch k
    refine (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A
      (liftC I_R Emb tbl (noStbl I_R)
        (elimDynRed L (mkSaltReSampRed hw0 rI rH rF)).init)
      (.cons ((idA, idB), ()) .nil)).mpr ?_
    dsimp only [mkSaltReSampRed, elimDynRed, liftC, liftE, guardQ, qFree,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    rw [fsLiftC_renameM hw0 C encT]
    simp only [Bool.and_self, ↓reduceIte, compFitsW]
    refine ⟨trivial, fun ids0 hids0 => ?_⟩
    have hids0_eq : ids0 = (idA, idB) := mem_gsupp_pure hids0; subst ids0
    refine ⟨hxIn.1, trivial, fun u0 hu0 => ?_⟩
    have hu0_eq : u0 = () := mem_gsupp_pure hu0; subst u0
    refine ⟨trivial, ?_, fun v0 hv0 => ⟨⟨trivial, ?_⟩, trivial, trivial, trivial⟩⟩
    · rw [compFitsW_renameM_iff (ρ₁ := .cons () (.cons (idA, idB) .nil)) _ _ _ _ _ hRen2Init]
      apply compFitsW_liftC_elimDynComp emb hWin I_R Emb tbl (noStbl _) hTbl
        (fun g x y => A (.inl g) x y) idA idB rI (.cons () .nil)
      rw [hrI_inst idA idB]
      exact (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A _ _).mp
        (hFI0 idA idB)
    · rw [wireEval_renameM_eq (ρ₁ := .cons () (.cons (idA, idB) .nil)) _ _ hRen2Init] at hv0
      rw [hrI_eval] at hv0
      dsimp only [elimDynComp, Computational.Proofs.WordRAM.Session.DynIdBase.elimDynExpr,
        Computational.Proofs.WordRAM.Session.DynIdBase.wkBotVar,
        liftC, liftE, guardQ, qFree, noStbl, wireEval] at hv0
      obtain ⟨b0, _, hb0⟩ := mem_gsupp_bind hv0
      have hv0_eq : v0 = ((), (b0, none)) := mem_gsupp_pure hb0; subst v0
      exact ⟨trivial, trivial⟩
  · intro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ _ ht ⟨hids, hstFit, _, hRst⟩
    dsimp only at hids; subst ids
    have hQin := hQok_to_Qin t ht
    let qv := (slotOtccaCodec ℓ Pt).qenc t
    have hqvFit : ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q qv :=
      valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    have hRen3Hdl : ∀ ⦃u⦄ (m : Var [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt] u),
        (.cons st (.cons qv (.cons (idA, idB)
          (.cons (st, idA, idB) (.cons qv .nil)))) :
          Env [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt,
            .prod (saltStAT ℓ Pt) (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q]).get (ren3 m) =
        (.cons st (.cons qv (.cons (idA, idB) .nil)) :
          Env [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]).get m := by
      intro _ m
      rcases m with _ | (_ | (_ | m))
      · rfl
      · rfl
      · rfl
      · exact nomatch m
    refine (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A
      (liftC I_R Emb tbl (noStbl I_R)
        (elimDynRed L (mkSaltReSampRed hw0 rI rH rF)).handle)
      (.cons (st, idA, idB) (.cons qv .nil))).mpr ?_
    dsimp only [mkSaltReSampRed, elimDynRed, liftC, liftE, guardQ, qFree,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    rw [fsLiftC_renameM hw0 C encT]
    simp only [Bool.and_self, ↓reduceIte, compFitsW]
    refine ⟨trivial, fun ids0 hids0 => ?_⟩
    have hids0_eq : ids0 = (idA, idB) := mem_gsupp_pure hids0; subst ids0
    refine ⟨⟨hIdFit idA, hIdFit idB⟩, trivial, fun qv0 hqv0 => ?_⟩
    have hqv0_eq : qv0 = qv := mem_gsupp_pure hqv0; subst qv0
    refine ⟨hqvFit, trivial, fun st0 hst0 => ?_⟩
    have hst0_eq : st0 = st := mem_gsupp_pure hst0; subst st0
    have hCoreFits : compFitsW w (aEnc ℓ Pt)
        (fun g x y => A (.inl g) x y)
        (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L rH))
        (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil)) := by
      apply compFitsW_liftC_elimDynComp emb hWin I_R Emb tbl (noStbl _) hTbl
        (fun g x y => A (.inl g) x y) idA idB rH
        (.cons st (.cons qv .nil))
      rw [hrH_inst idA idB]
      exact (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A _ _).mp
        (hFS0 idA idB k t st hQin hRst)
    refine ⟨hstFit, ?_, fun v0 hv0 => ?_⟩
    · rw [compFitsW_renameM_iff
        (ρ₁ := .cons st (.cons qv (.cons (idA, idB) .nil)))
        _ _ _ _ _ hRen3Hdl]
      exact hCoreFits
    · rw [wireEval_renameM_eq
        (ρ₁ := .cons st (.cons qv (.cons (idA, idB) .nil)))
        _ _ hRen3Hdl] at hv0
      have hvFit := compFitsW_val w (aEnc ℓ Pt) (fun g x y => A (.inl g) x y)
        (liftC I_R Emb tbl (noStbl I_R) (elimDynComp L rH))
        (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))
        ⟨hstFit, hqvFit, ⟨hIdFit idA, hIdFit idB⟩, trivial⟩ hCoreFits v0 hv0
      exact ⟨hvFit, trivial, trivial, trivial⟩
  · intro ⟨⟨idA, idB⟩, ⟨⟩⟩ k ⟨st, ids⟩ b _ ⟨hids, hstFit, _, hRst⟩
    dsimp only at hids; subst ids
    have hRen3Fin : ∀ ⦃u⦄ (m : Var [saltStAT ℓ Pt, .bool, IdsT ℓ Pt] u),
        (.cons st (.cons b (.cons (idA, idB)
          (.cons (st, idA, idB) (.cons b .nil)))) :
          Env [saltStAT ℓ Pt, .bool, IdsT ℓ Pt,
            .prod (saltStAT ℓ Pt) (IdsT ℓ Pt), .bool]).get (ren3 m) =
        (.cons st (.cons b (.cons (idA, idB) .nil)) :
          Env [saltStAT ℓ Pt, .bool, IdsT ℓ Pt]).get m := by
      intro _ m
      rcases m with _ | (_ | (_ | m))
      · rfl
      · rfl
      · rfl
      · exact nomatch m
    refine (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A
      (liftC I_R Emb tbl (noStbl I_R)
        (elimDynRed L (mkSaltReSampRed hw0 rI rH rF)).finish)
      (.cons (st, idA, idB) (.cons b .nil))).mpr ?_
    dsimp only [mkSaltReSampRed, elimDynRed, liftC, liftE, guardQ, qFree,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    rw [fsLiftC_renameM hw0 C encT]
    simp only [↓reduceIte, compFitsW]
    refine ⟨trivial, fun ids0 hids0 => ?_⟩
    have hids0_eq : ids0 = (idA, idB) := mem_gsupp_pure hids0; subst ids0
    refine ⟨⟨hIdFit idA, hIdFit idB⟩, trivial, fun b0 hb0 => ?_⟩
    have hb0_eq : b0 = b := mem_gsupp_pure hb0; subst b0
    refine ⟨trivial, trivial, fun st0 hst0 => ?_⟩
    have hst0_eq : st0 = st := mem_gsupp_pure hst0; subst st0
    refine ⟨hstFit, ?_⟩
    rw [compFitsW_renameM_iff (ρ₁ := .cons st (.cons b (.cons (idA, idB) .nil))) _ _ _ _ _
      hRen3Fin]
    apply compFitsW_liftC_elimDynComp emb hWin I_R Emb tbl (noStbl _) hTbl
      (fun g x y => A (.inl g) x y) idA idB rF (.cons st (.cons b .nil))
    rw [hrF_inst idA idB]
    exact (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R)) padR w (aEnc ℓ Pt) A _ _).mp
      (hFF0 idA idB k st b hRst)

/-- Combined dynamic `CompXBSum` + `DynReach` + `compFitsW` + `LayoutOK` + `cost` + `queries`
bundle for `dynFsLSaltRed` (`R_dyn`), ready to plug directly into `dynFsSlot1_phases_closed`. -/
private theorem dynFsLSaltRed_runtime_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
      sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
    (R_dyn.init.cost ≤ 2 ^ 28 ∧ R_dyn.handle.cost ≤ 2 ^ 28 ∧ R_dyn.finish.cost ≤ 2 ^ 28) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.finish)) ∧
    (R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 16 ∧
     R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 ∧
     R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
     R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0) ∧
    ∃ (Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop)
      (XI : Env [dynInTy .unit] → ℕ)
      (XS : Env [R_dyn.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ)
      (XF : Env [R_dyn.σ, .bool] → ℕ),
      CompXBSum A E EC R_dyn.init XI ∧
      (∀ xIn, XI (.cons xIn .nil) ≤ fsSlotActualXI q) ∧
      CompXBSum A E EC R_dyn.handle XS ∧
      (∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s →
        XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q) ∧
      CompXBSum A E EC R_dyn.finish XF ∧
      (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
        XF (.cons s (.cons b .nil)) ≤ fsSlotActualXF) ∧
      (∀ xIn v, v ∈ gsupp I_pad A (wireEval R_dyn.init (.cons xIn .nil)) →
        Reach xIn (fsQ q) v.2) ∧
      (∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s →
        ∀ v ∈ gsupp I_pad A (wireEval R_dyn.handle
            (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          (let outBits := (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits v.1
           outBits.length ≤ sessSlotAnsCap ℓ t ∧
           BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
             BitCodec.encode t ++ outBits) ∧
          Reach xIn k v.2) ∧
      (∀ xIn, ValFitsW w (aEnc ℓ Pt) (dynInTy .unit) xIn →
        compFitsW w (aEnc ℓ Pt) A R_dyn.init (.cons xIn .nil)) ∧
      (∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) A R_dyn.handle
          (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
        compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) := by
  intro hw0 _hI I_R _ _ I_pad A E EC R_dyn Q_ok
  have hCostLayQ := dynFsLSaltRed_cost_lay_queries (n_red := n_red) (qep := qep) (q := q)
    (Pt := Pt) hWin hPtFixed hℓ hWRAM C encT
  refine ⟨hCostLayQ.1, hCostLayQ.2.1, hCostLayQ.2.2, ?_⟩
  have hfin : GsuppFiniteAll _ _ := saltPadA_gsuppFinite (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let L := pureOpLiftFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let R_ext := fsLSaltRedAtomicExt (Pt := Pt) ℓ C encT
  let rI0 : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I_R [.unit] (.prod .unit (saltStAT ℓ Pt)) :=
    reSampC f R_ext.init
  let rH0 : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I_R
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)) :=
    reSampC f R_ext.handle
  let rF0 : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) I_R [saltStAT ℓ Pt, .bool] .bool :=
    reSampC f R_ext.finish
  let sI0 : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT) I_R
      [.unit] (.prod .unit (saltStAT ℓ Pt)) :=
    fun idA idB => reSampC f (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)).init
  let sH0 : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT) I_R
      [saltStAT ℓ Pt, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R (saltStAT ℓ Pt)) :=
    fun idA idB => reSampC f (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)).handle
  let sF0 : IdentityKey → IdentityKey → Comp (atomicFsOps ℓ Pt C encT) I_R
      [saltStAT ℓ Pt, .bool] .bool :=
    fun idA idB => reSampC f (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)).finish
  let R_rs := mkSaltReSampRed hw0 rI0 rH0 rF0
  let R_dyn1 := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R (elimDynRed L R_rs)
  rw [show R_dyn = R_dyn1 from dynFsLSaltRed_eq_Rdyn0 hw0 hℓ C encT]
  have hrI0_eval : rI0 = .bind (.bind (.ret .unit) (.sample UniformSamplerTag.bool .unit))
      (.ret (.pair .unit (.pair (.var .zero) .none))) := rfl
  have hAtParts : ∀ (idA idB : IdentityKey),
      instDynComp L idA idB R_ext.init =
        (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)).init ∧
      instDynComp L idA idB R_ext.handle =
        (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)).handle ∧
      instDynComp L idA idB R_ext.finish =
        (fsLSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB)).finish := by
    intro idA idB
    have hp := costedRed_heq_parts (fsLSaltRedAtomicExt_inst_eq hℓ C encT idA idB)
    exact ⟨eq_of_heq hp.1, eq_of_heq hp.2.1, eq_of_heq hp.2.2⟩
  have hRT_atomic : ∀ (idA idB : IdentityKey),
      let RL0 := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
        (mkSaltReSampRed hw0 (sI0 idA idB) (sH0 idA idB) (sF0 idA idB))
      let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
        slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
      ∃ (Reach0 : ℕ → (saltStAT ℓ Pt).denote → Prop),
        compFitsW w (aEnc ℓ Pt) A RL0.init (.cons () .nil) ∧
        (∀ rem t (st : (saltStAT ℓ Pt).denote), Q_in t → Reach0 (rem + 1) st →
          compFitsW w (aEnc ℓ Pt) A RL0.handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
        (∀ rem (st : (saltStAT ℓ Pt).denote) b, Reach0 rem st →
          compFitsW w (aEnc ℓ Pt) A RL0.finish (.cons st (.cons b .nil))) ∧
        (∀ (v : Unit × (saltStAT ℓ Pt).denote),
          v ∈ gsupp I_pad A (wireEval RL0.init (.cons () .nil)) → Reach0 (fsQ q) v.2) ∧
        (∀ rem t (st : (saltStAT ℓ Pt).denote), rem < fsQ q → Q_in t → Reach0 (rem + 1) st →
          ∀ (v : (slotOtccaCodec ℓ Pt).R.denote × (saltStAT ℓ Pt).denote),
            v ∈ gsupp I_pad A (wireEval RL0.handle
              (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) →
            SlotRespOK ℓ t v.1 ∧
            2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
            Reach0 rem v.2) := by
    intro idA idB
    have hRT := (lSalt_step_runtime (n := n_red) (qep := qep) (q := q)
      hWin hLaw hPtFixed C idA idB encT hℓ hWRAM).2.2
    dsimp only at hRT
    rw [fsCostedRedsInst_lSaltRed_eq hℓ C encT (idsOf idA idB) (fsQ q),
      ← mkSaltReSampRed_eq_reSampR_atomic hw0 C encT (idsOf idA idB)] at hRT
    obtain ⟨Reach0, _, _, _, _, _, _, _, _, _, hFI, hFS, hFF, hRI, hRS⟩ := hRT
    exact ⟨Reach0, hFI, hFS, hFF, hRI, hRS⟩
  have hsH0_chal : ∀ idA idB (t : (SlotG Pt ℓ).Domain) (st : (saltStAT ℓ Pt).denote)
      (v : (slotOtccaCodec ℓ Pt).R.denote × (saltStAT ℓ Pt).denote),
      (slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t) →
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) →
      ChalBound st.2 →
      SlotRespOK ℓ t v.1 →
      v ∈ gsupp I_pad A (wireEval
        (fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
          (mkSaltReSampRed hw0 (sI0 idA idB) (sH0 idA idB) (sF0 idA idB))).handle
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) →
      ChalBound v.2.2 := by
    intro idA idB t st v hQin hqvFit hChal hrok hv0
    have hv0' : v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
        (wireEval (I := saltPadI ℓ Pt C encT w hw0)
          (saltLiftC hw0 C encT (lSaltAtomicHandleC (ℓ := ℓ) (Pt := Pt) C encT (idsOf idA idB)))
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) :=
      Eq.mp (congrArg
        (fun h => v ∈ gsupp (saltPadI ℓ Pt C encT w hw0) (fsSaltPadA ℓ Pt C encT w hw0 n_red)
          (wireEval (I := saltPadI ℓ Pt C encT w hw0) h
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))))
        (mkSaltReSampRed_handle_eq hw0 C encT (idsOf idA idB))) hv0
    rcases t with ⟨a, m⟩ | ⟨a, c⟩
    · rcases v with ⟨o | o, st'⟩
      · dsimp only [SlotRespOK] at hrok
        exact static_lSaltEnc_chalBound hWin hw0 hPtFixed hℓ hWRAM C encT idA idB
          a m st st' o hQin.1 hqvFit hChal hrok hv0'
      · exact False.elim hrok
    · rcases v with ⟨o | o, st'⟩
      · exact False.elim hrok
      · exact static_lSaltDec_chalBound (ℓ := ℓ) (n_red := n_red) hw0 C encT idA idB a c st st' o
          hChal hv0'
  let DynReach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn1.σ.denote → Prop :=
    fun xIn k s =>
      s.2 = xIn.1 ∧
      ValFitsW w (aEnc ℓ Pt) (saltStAT ℓ Pt) s.1 ∧
      ChalBound s.1.2 ∧
      (hRT_atomic xIn.1.1 xIn.1.2).choose k s.1
  let XI : Env [dynInTy .unit] → ℕ := exactX A E EC R_dyn1.init
  let XF : Env [R_dyn1.σ, .bool] → ℕ := exactX A E EC R_dyn1.finish
  have hXISum : CompXBSum A E EC R_dyn1.init XI :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn1.init)
  have hXFSum : CompXBSum A E EC R_dyn1.finish XF :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn1.finish)
  have hXI_le : ∀ xIn, XI (.cons xIn .nil) ≤ fsSlotActualXI q := by
    intro ⟨⟨idA, idB⟩, ⟨⟩⟩
    let cInitConcrete : Comp (atomicFsOps ℓ Pt C encT) I_pad [.prod (IdsT ℓ Pt) .unit]
        (.prod .unit (.prod (saltStAT ℓ Pt) (IdsT ℓ Pt))) :=
      .bind (.ret (.fst (.var .zero)))
        (.bind (.ret (.snd (.var (.succ .zero))))
          (.bind (.bind (.bind (.ret .unit)
                (.sample (I := I_pad) UniformSamplerTag.bool .unit))
              (.ret (.pair .unit (.pair (.var .zero) .none))))
            (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero))
              (.var (.succ (.succ .zero))))))))
    have hInitDynEq : XI (.cons ((idA, idB), ()) .nil) =
        exactX A E EC cInitConcrete
          (.cons ((idA, idB), ()) .nil : Env [.prod (IdsT ℓ Pt) .unit]) := rfl
    rw [hInitDynEq]
    dsimp only [cInitConcrete]
    rw [exactX_bind_ret_eq, exactX_bind_ret_eq]
    have hex1 : exprExtra E (.fst (.var .zero) : Expr _ [.prod (IdsT ℓ Pt) .unit] _)
        (.cons ((idA, idB), ()) .nil) = 0 := rfl
    have hex2 : ∀ ρ : Env [IdsT ℓ Pt, .prod (IdsT ℓ Pt) .unit],
        exprExtra E (.snd (.var (.succ .zero))) ρ = 0 := fun _ => rfl
    rw [hex1, hex2, Nat.zero_add, Nat.zero_add]
    let tagB : I_pad.smp.Samp := UniformSamplerTag.bool
    have hsmp : EC.sampX tagB () = 6 :=
      saltEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n_red) hw0 C encT tagB ()
    refine (exactX_bind_le A hfin E EC _ _ _ 6 0 ?_ (fun _ _ => le_rfl)).trans ?_
    · refine (exactX_bind_le A hfin E EC _ _ _ 6 0 ?_ (fun _ _ => le_rfl)).trans (by omega)
      rw [exactX_bind_ret_eq]
      change 0 + (0 + EC.sampX tagB ()) ≤ 6
      omega
    · dsimp only [fsSlotActualXI]
      omega
  have hXF_le : ∀ xIn k s b, k ≤ fsQ q → DynReach xIn k s → XF (.cons s (.cons b .nil)) ≤ fsSlotActualXF := by
    intro xIn k s b _ _
    let cFinConcrete : Comp (atomicFsOps ℓ Pt C encT) I_pad
        [.prod (saltStAT ℓ Pt) (IdsT ℓ Pt), .bool] .bool :=
      .bind (.ret (.snd (.var .zero)))
        (.bind (.ret (.var (.succ (.succ .zero))))
          (.bind (.ret (.fst (.var (.succ (.succ .zero)))))
            (.ret (.ite (.fst (.var .zero)) (.var (.succ .zero)) (.not (.var (.succ .zero)))))))
    have hFinDynEq : XF (.cons s (.cons b .nil)) =
        exactX A E EC cFinConcrete
          (.cons (s.1, s.2) (.cons b .nil) : Env [.prod (saltStAT ℓ Pt) (IdsT ℓ Pt), .bool]) := rfl
    rw [hFinDynEq]
    dsimp only [cFinConcrete]
    rw [exactX_bind_ret_eq, exactX_bind_ret_eq, exactX_bind_ret_eq]
    dsimp only [exactX, exprExtra, fsSlotActualXF]
    omega
  have hHdlBundle :=
    dynFsLSaltRed_handle_compXBSum (n_red := n_red) (qep := qep) (q := q)
      hWin hLaw hPtFixed hℓ hWRAM C encT
  rcases hHdlBundle with ⟨XS, hXSSum0, hXS_le0⟩
  have hXSSum : CompXBSum A E EC R_dyn1.handle XS := hXSSum0
  have hXS_le : ∀ xIn k t s, k < fsQ q → Q_ok t → DynReach xIn (k + 1) s →
      XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q :=
    fun xIn _ t s _ ht hR =>
      hXS_le0 xIn t s ht hR.1 hR.2.1 hR.2.2.1
  have hrI0_inst : ∀ idA idB, instDynComp L idA idB rI0 = sI0 idA idB :=
    fun idA idB => (reSampC_instDynComp L f idA idB R_ext.init).symm.trans
      (congrArg (reSampC f) (hAtParts idA idB).1)
  have hrH0_inst : ∀ idA idB, instDynComp L idA idB rH0 = sH0 idA idB :=
    fun idA idB => (reSampC_instDynComp L f idA idB R_ext.handle).symm.trans
      (congrArg (reSampC f) (hAtParts idA idB).2.1)
  have hrF0_inst : ∀ idA idB, instDynComp L idA idB rF0 = sF0 idA idB :=
    fun idA idB => (reSampC_instDynComp L f idA idB R_ext.finish).symm.trans
      (congrArg (reSampC f) (hAtParts idA idB).2.2)
  obtain ⟨hInitReach, hFitsI, hFitsS, hFitsF⟩ :=
    dynFsLSaltRed_fits_and_initReach (n_red := n_red) (qep := qep) (q := q)
      hWin hℓ hWRAM C encT rI0 rH0 rF0 sI0 sH0 sF0
      hrI0_eval hrI0_inst hrH0_inst hrF0_inst
      (fun idA idB => (hRT_atomic idA idB).choose)
      (fun idA idB => (hRT_atomic idA idB).choose_spec.1)
      (fun idA idB => (hRT_atomic idA idB).choose_spec.2.1)
      (fun idA idB => (hRT_atomic idA idB).choose_spec.2.2.1)
      (fun idA idB => (hRT_atomic idA idB).choose_spec.2.2.2.1)
  have hRtime := dynFsLSaltRed_handle_post_and_reach (n_red := n_red) (qep := qep) (q := q)
    hWin hLaw hℓ hWRAM C encT rI0 rH0 rF0 sI0 sH0 sF0
    hrH0_inst
    (fun idA idB => (hRT_atomic idA idB).choose)
    (fun idA idB => (hRT_atomic idA idB).choose_spec.2.1)
    (fun idA idB => (hRT_atomic idA idB).choose_spec.2.2.2.2)
    hsH0_chal
  exact ⟨DynReach, XI, XS, XF, hXISum, hXI_le, hXSSum, hXS_le, hXFSum, hXF_le,
    hInitReach, hRtime, hFitsI, hFitsS, hFitsF⟩

end DynLSaltRuntime

end DynLSaltTransfer

/-! ## §3. Unconditional `SessAdv1Spec` Theorems for `D.fs.lSaltRed` -/

section MainSpec

private theorem shortAnsNonemptyAt_saltPrfSum {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + SaltPrfG) (ansBudgetSum bPrim saltPrfAnsBudget) := by
  rintro (pq | gq)
  · obtain ⟨a, ha⟩ := hNEPrim pq
    refine ⟨a, ?_⟩
    show (BitCodec.encode (Sum.inl (⟨pq, a⟩ : Σ q', (sessPrimSpec ℓ Pt).Range q') :
      (Σ q', (sessPrimSpec ℓ Pt).Range q') ⊕ (Σ q', SaltPrfG.Range q'))).length ≤
      (BitCodec.encode (Sum.inl pq : (sessPrimSpec ℓ Pt + SaltPrfG).Domain)).length + bPrim pq
    rw [encode_sum_inl_len, encode_sum_inl_len]
    have ha' : (BitCodec.encode (⟨pq, a⟩ : Σ q', (sessPrimSpec ℓ Pt).Range q')).length ≤
        (BitCodec.encode pq).length + bPrim pq := ha
    omega
  · let a0 : SaltPrfG.Range gq := (((0 : BitVec 256), (0 : BitVec 128)), (0 : BitVec 256))
    refine ⟨a0, ?_⟩
    show (BitCodec.encode (Sum.inr (⟨gq, a0⟩ : Σ q', SaltPrfG.Range q') :
      (Σ q', (sessPrimSpec ℓ Pt).Range q') ⊕ (Σ q', SaltPrfG.Range q'))).length ≤
      (BitCodec.encode (Sum.inr gq : (sessPrimSpec ℓ Pt + SaltPrfG).Domain)).length +
        saltPrfAnsBudget gq
    rw [encode_sum_inr_len, encode_sum_inr_len,
      Computational.Proofs.WordRAM.Session.FsSimBase.saltPrfG_sigma_split gq a0,
      List.length_append]
    have hbud : saltPrfAnsBudget gq = 2 ^ 17 := rfl
    have ha0 : ((OracleRangeCodec.codec (G := SaltPrfG) gq).encode a0).length ≤ 2 ^ 17 := by
      change (BitCodec.encode a0).length ≤ 2 ^ 17
      dsimp only [a0]
      rw [encode_prod_len, encode_prod_len, encode_bitVec_length, encode_bitVec_length]
      decide
    omega

private theorem fsSlot_total_time_le {ℓ w n_red qep q cI cS cF rI rS rF lI lS lF : ℕ}
    {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcI : cI ≤ 2 ^ 28) (hcS : cS ≤ 2 ^ 28) (hcF : cF ≤ 2 ^ 28) :
    let hw0 := pos_of_ramWordWindow hWin
    let cc := dynFsSlotCC ℓ Pt w hw0 n_red q
    let pcI := initPCN cc (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst rI (fsSlotActualXI q) lI
      (dynInTy .unit) .unit
    let pcS := handlePCN cc (fsFB ℓ n_red) fsDst rS (fsSlotActualXS ℓ n_red q) lS
      (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).R
    let pcF := finishPCN cc (fsFB ℓ n_red) fsDst rF (fsSlotActualXF) lF .bool .bool
    let tI := pcI.tPre + (35 * cI + pcI.xMax) + pcI.tSuf + 1
    let tS := pcS.tPre + (35 * cS + pcS.xMax) + pcS.tSuf + 1
    let tF := pcF.tPre + (35 * cF + pcF.xMax) + pcF.tSuf + 1
    tI + fsQ q * tS + tF ≤
      sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red := by
  intro hw0 cc pcI pcS pcF tI tS tF
  have hw192 := hWin.2
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hℓ' : ℓ ≤ 1000000 := by norm_num at hℓ; omega
  dsimp only [tI, tS, tF, pcI, pcS, pcF, initPCN, handlePCN, finishPCN, cc, dynFsSlotCC,
    Computational.Proofs.WordRAM.Session.DynIdsTransducers.dynOneStageGameCodecCode, fsOtherTD,
    fsOtherTS, sessQueryMaxSlot, fsSlotActualXI, fsSlotActualXS, fsSlotActualXF,
    sessPhaseTimeSlot, ratchetFsAdapterBudgetN]
  have hq2 : fsQ q * fsQ q ≤ (q + 3) ^ 2 := by nlinarith
  have hqn : fsQ q * n_red ≤ (fsQ q) * (n_red + 1) := by nlinarith
  have hqell : fsQ q * ℓ ≤ (q + 2) * (ℓ + 1) := by nlinarith
  norm_num at hcI hcS hcF ⊢
  nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]

private theorem hbPrim_to_phaseQ {ℓ : ℕ} {Pt : Type}
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1) :
    ∀ pq, bPrim pq ≤ BankedSessionPhaseQ.sessAllPrimCap ℓ pq.1 := by
  intro pq
  have h := hbPrim pq
  rcases pq with ⟨o, _⟩
  rcases o with o | o | o | _ | _ | o | _ <;> (try cases o) <;> exact h

/-- Direct `GenCanonC` builder over any opaque `Comp` and expected query-domain predicate `Q`
on `(fsAdvSampCode, saltPrfQC)` (with zero `.1` projection so `Q` unifies directly from expected type). -/
private theorem saltPrf_canon_only {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp))
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let I_pad := saltPadI ℓ Pt C encT w hw0
    let e := WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT SaltPrfG I_R hI)
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    ∀ (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ)
      {Q : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop}
      (_hQToLen : ∀ g₀ x₀, Q (.inl (.inr (.inr g₀))) x₀ →
        (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxSaltPrf)
      {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ t} {X : Env Γ → ℕ}
      (_hXSum : CompXBSum A E EC cm X)
      (_hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.CompOps fsOpB cm)
      (_hQLeft : QueriesIn (fun g : I_pad.Tag => g.isLeft = true) cm),
      GenCanonC
        (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim saltPrfAnsBudget ∘ e.toQ))
        Q (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
        w (aEnc ℓ Pt) A 35
        (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm := by
  intro hw0 hI I_R _ _ I_pad e A E EC bPrim Q hQToLen Γ t cm X hXSum hOps hQLeft
  let sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode (saltPadI ℓ Pt C encT w hw0) :=
    fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0
  let qc := saltPrfQC ℓ Pt C encT w hw0 n_red
  let P_short := ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim saltPrfAnsBudget ∘ e.toQ)
  let qBuf := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True)
  have hExprOK : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (ex : Expr (atomicFsOps ℓ Pt C encT) Γ' t'), ExprOps fsOpB ex →
      Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none (aEnc ℓ Pt) 35
        (compileExpr w E ex) (exprLen E ex) (exprReq E ex) (exprExtra E ex) ex := by
    intro Γ' t' ex hex
    rw [← sEnc_eq_aEnc]
    exact (compileExpr_fsEMF97_okT (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (B := 35)
      hWin.1 (by decide : 28 ≤ 35) (by have := hWin.2; omega) ex hex).toGenOK
  have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35 sc := by
    rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT SaltPrfG hWin.1 A rfl
  have hqcCanon := saltPrfQC_canonOn (n := n_red) C encT hw0 hWin.1 hWin.2 hLaw hPtEq hcapP
    P_short Q qBuf
    (fun g x hL hQ => stageQBufOKWhere_of_fsPad (C := C) (encT := encT)
      (n_out := sessQueryMaxSaltPrf) SaltPrfG hI (fun _ => True) g x hL
      (by rcases g with ((_ | ⟨_, hs⟩ | g₀) | _)
          · exact trivial
          · exact nomatch hs
          · exact ⟨trivial, hQToLen g₀ x hQ⟩
          · exact trivial))
  exact asmCompileComp_canonSum_on E sc qc hExprOK hscOK hqcCanon le_rfl hXSum hOps hQLeft

/-- Direct `compQFit` builder over any opaque `Comp` and expected query-domain predicate `Q`
(with zero `.2` projection so `Q` unifies directly from expected type). -/
private theorem saltPrf_qfit_only {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Q : ∀ g : (saltPadI ℓ Pt C encT w hw0).Tag, ((saltPadI ℓ Pt C encT w hw0).dom g).denote → Prop}
    (hQAll : ∀ g : (saltPadI ℓ Pt C encT w hw0).Tag, g.isLeft = true → ∀ x, Q g x)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicFsOps ℓ Pt C encT) (saltPadI ℓ Pt C encT w hw0) Γ t}
    (hQLeft : QueriesIn (fun g : (saltPadI ℓ Pt C encT w hw0).Tag => g.isLeft = true) cm)
    (ρ : Env Γ) :
    compQFit (fsSaltPadA ℓ Pt C encT w hw0 n_red) Q cm ρ := by
  induction cm with
  | ret _ | sample _ _ => trivial
  | query g ex => exact hQAll g hQLeft (ex.eval ρ)
  | bind _ _ ih1 ih2 => exact ⟨ih1 hQLeft.1 ρ, fun x _ => ih2 hQLeft.2 (Env.cons x ρ)⟩
  | ite _ _ _ ih1 ih2 =>
      dsimp only [compQFit]; split_ifs
      · exact ih1 hQLeft.1 ρ
      · exact ih2 hQLeft.2 ρ
  | caseOpt ex _ _ ih1 ih2 =>
      dsimp only [compQFit]
      cases ex.eval ρ with
      | none => exact ih1 hQLeft.1 ρ
      | some x => exact ih2 hQLeft.2 (Env.cons x ρ)
  | caseSum ex _ _ ih1 ih2 =>
      dsimp only [compQFit]
      cases ex.eval ρ with
      | inl x => exact ih1 hQLeft.1 (Env.cons x ρ)
      | inr y => exact ih2 hQLeft.2 (Env.cons y ρ)
  | iter _ _ _ ih => intro _ _ a _; exact ih hQLeft (Env.cons a ρ)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro x _; exact ih hQLeft (Env.cons x ρ)
  | foldM _ _ _ _ ih =>
      dsimp only [compQFit]; intros; exact ih hQLeft _

attribute [local irreducible] dynFsLSaltRedExt

private theorem dynSessionRAMRedsTight_lSaltRed_eq {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt))
    (xSFig8 : ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    let cc := dynFsSlotCC ℓ Pt w hw0 n_red q
    (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w hw0
      n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.lSaltRed =
    compileRedB 35 w E EC R_dyn
      (nativeRC E EC R_dyn cc (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q)) :=
  rfl

private theorem dynFsLSaltRed_static_ok {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hPtLe : ptBitsOf Pt ≤ 512)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    let cc := dynFsSlotCC ℓ Pt w hw0 n_red q
    Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic.SessStaticOK
      (compileRedB 35 w E EC R_dyn
        (nativeRC E EC R_dyn cc (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
          (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))) := by
  intro hw0 _ _ _ _ _ _ _ _
  exact (dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hWRAM hPtLe).2.2.2.2.1

private theorem dynFsLSaltRed_genHT_triple {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp))
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
    let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    ∀ (P : ∀ q' : (wireSpec I_pad).Domain, (wireSpec I_pad).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → A (.inl (.inl o)) x r)
      (_hSalt : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r → A (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) A E EC R_dyn := by
  intro hw0 _ _ _ _ _ _ _ _ _ P hPrim hSalt
  exact dynLSaltRed_genHTSum (n := n_red) (q := q) C encT hw0 hWin.1 hWin.2 hLaw hPtEq hcapP
    P hPrim hSalt

private theorem dynFsLSaltRed_phases_closed_inst {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    let cc := dynFsSlotCC ℓ Pt w hw0 n_red q
    let rcTight := nativeRC E EC R_dyn cc (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
      (fsSlotActualXI q) (fsSlotActualXS ℓ n_red q) fsSlotActualXF
    let tInitTight := rcTight.init.tPre + (35 * R_dyn.init.cost + rcTight.init.xMax) + rcTight.init.tSuf + 1
    let tStepTight := rcTight.step.tPre + (35 * R_dyn.handle.cost + rcTight.step.xMax) + rcTight.step.tSuf + 1
    let tFinTight := rcTight.fin.tPre + (35 * R_dyn.finish.cost + rcTight.fin.xMax) + rcTight.fin.tSuf + 1
    let T_orig := compileRedB 35 w E EC R_dyn
      (nativeRC E EC R_dyn cc (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))
    let Q_init : PhaseQSpec :=
      { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
    let Q_step : PhaseQSpec :=
      { qPrim := 16, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
    let Q_fin : PhaseQSpec :=
      { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }
    let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
      sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
    let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
      outBits.length ≤ sessSlotAnsCap ℓ t ∧
      BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
        BitCodec.encode t ++ outBits
    (R_dyn.init.cost ≤ 2 ^ 28 ∧ R_dyn.handle.cost ≤ 2 ^ 28 ∧ R_dyn.finish.cost ≤ 2 ^ 28) ∧
    ((T_orig.r = numRegs ∧ T_orig.tStepK = [] ∧
      tInitTight ≤ T_orig.tInit ∧ tStepTight ≤ T_orig.tStep ∧ tFinTight ≤ T_orig.tFin) ∧
     ∃ Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T_orig.r → Prop,
       ∀ xIn : (IdentityKey × IdentityKey) × Unit,
         (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w
            T_orig.initP tInitTight Q_init.qTotal (bankSz w)
            (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
            (fun _ snap₀ => Inv xIn (fsQ q) snap₀)
            (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
          RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
            (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
            T_orig.initP tInitTight (ansBudgetSum bPrim saltPrfAnsBudget)
            (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
          StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
            T_orig.initP tInitTight Q_init
            (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn)) ∧
         (∀ k snap, Inv xIn (k + 1) snap →
           ∀ t : (SlotG Pt ℓ).Domain, Q_ok t →
             RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w
               T_orig.handleP tStepTight Q_step.qTotal (bankSz w)
               (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
               (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap')
               snap (BitCodec.encode t) ∧
             RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
               (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
               T_orig.handleP tStepTight (ansBudgetSum bPrim saltPrfAnsBudget)
               snap (BitCodec.encode t) ∧
             StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
               T_orig.handleP tStepTight Q_step snap (BitCodec.encode t)) ∧
         (∀ k snap, Inv xIn k snap →
           ∀ b : Bool,
             RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w
               T_orig.finishP tFinTight Q_fin.qTotal (bankSz w)
               (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
               (fun _ _ => True) snap (BitCodec.encode b) ∧
             RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
               (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
               T_orig.finishP tFinTight (ansBudgetSum bPrim saltPrfAnsBudget)
               snap (BitCodec.encode b) ∧
             StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
               T_orig.finishP tFinTight Q_fin snap (BitCodec.encode b))) := by
  intro hw0 hI I_R _ _ E EC R_dyn cc rcTight tInitTight tStepTight tFinTight T_orig
    Q_init Q_step Q_fin Q_ok PostStep
  let I_pad := fsPadIface ℓ Pt C encT SaltPrfG I_R
  let B_surj := fsPadSurj ℓ Pt C encT SaltPrfG I_R hI
  let e := WireSurjIso.WireIso.ofSurj B_surj
  let A := fsSaltPadA ℓ Pt C encT w hw0 n_red
  let sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode (saltPadI ℓ Pt C encT w hw0) :=
    fsAdvSampCode ℓ Pt C encT SaltPrfG w hw0
  let qc := saltPrfQC ℓ Pt C encT w hw0 n_red
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  let B := Hmax (fsHB ℓ n_red) (fsSlotTightDelta ℓ n_red q (2 ^ 28)) (fsQ q) + fsOtherTS ℓ q
  obtain ⟨hWH, hBank⟩ := fsSlotTight_bank_and_fits (C_max := 2 ^ 28) hWin hℓ hWRAM (by omega)
  obtain ⟨⟨hcI, hcS, hcF⟩, ⟨hLI, hLS, hLF⟩, ⟨hqPI, hqGI, hqPS, hqGS, hqPF, hqGF⟩,
    Reach, XI, XS, XF, hXISum, hXI_le, hXSSum, hXS_le, hXFSum, hXF_le,
    hInitReach, hRtime, hFitsI, hFitsS, hFitsF⟩ :=
    dynFsLSaltRed_runtime_bundle hWin hLaw hPtFixed hℓ hWRAM C encT
  refine ⟨⟨hcI, hcS, hcF⟩, ?_⟩
  obtain ⟨hQSmall, _⟩ := fsLiftRest1_reSampR_small_and_ops (fsSampFn ℓ Pt w hw0) _
    (dynFsLSaltRed_fsPreSmall (Pt := Pt) C encT)
  have hQLeft : QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R_dyn.init ∧
      QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R_dyn.handle ∧
      QueriesIn (fun g : I_pad.Tag => g.isLeft = true) R_dyn.finish := by
    have imp : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
        (cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'),
        QueriesIn (fun g : I_pad.Tag => fsPadSmallTag g = true) cm →
        QueriesIn (fun g : I_pad.Tag => g.isLeft = true) cm := by
      intro Γ' t' cm h
      induction cm with
      | ret _ | sample _ _ => trivial
      | query g _ => exact fsPadSmallTag_isLeft h
      | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          exact ⟨ih1 h.1, ih2 h.2⟩
      | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
      | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h
    exact ⟨imp _ hQSmall.init, imp _ hQSmall.handle, imp _ hQSmall.finish⟩
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hWRAM
  have hPA_out := shortAnsAt_to_fsSaltPadA (ℓ := ℓ) (Pt := Pt) (n := n_red) C encT hw0
    (ansG_out := saltPrfAnsBudget) (hbPrim_to_phaseQ hbPrim)
  have hGenAll := dynFsLSaltRed_genHT_triple (n_red := n_red) (q := q) hWin hLaw hPtEq hcapP C encT
    (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim saltPrfAnsBudget ∘ e.toQ))
    (fun o x r h => hPA_out (.inl (.inl o)) x r rfl h)
    (fun g₀ x r h => hPA_out (.inl (.inr (.inr g₀))) x r rfl h)
  have hROps := dynFsLSaltRedR_ops (Pt := Pt) ℓ C encT hw0
  have hQok : ∀ t, Q_ok t →
      InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
      ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) ∧
      66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n_red := by
    intro t ht
    have hIn : InOK w (fsHB ℓ n_red) (BitCodec.encode t) :=
      inOK_of_len_le_slot hWin hℓ hWRAM (BitCodec.encode t) ht.2
    have hQin : slotQueryFit ℓ n_red t ∧
        natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
      ⟨ht.1.1, slotNatFit60_to_natFieldsFit hWin.1 t ht.1.2.1⟩
    have hv := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    have htd : 66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n_red := by
      have hlen := ht.2
      have hw192 := hWin.2
      dsimp only [sessQueryMaxSlot] at hlen
      dsimp only [fsOtherTD]; omega
    exact ⟨hIn, hv, htd⟩
  have hSaltLen : ∀ (g₀ : I_R.Tag) (x₀ : (I_R.dom g₀).denote),
      (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxSaltPrf := by
    intro g₀ x₀
    cases g₀
    let x0 : BitVec 256 := x₀
    change (BitCodec.encode (ReductionDsl.salt32OfV x0)).length ≤ sessQueryMaxSaltPrf
    rw [encode_salt32OfV, encode_bitVec_length]
    decide
  have castQ : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      {cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'} {f₁ f₂ : I_pad.Tag → ℕ} {k : ℕ},
      cm.queries f₁ (fun _ => 0) ≤ k → (∀ g, f₁ g = f₂ g) → cm.queries f₂ (fun _ => 0) ≤ k := by
    intro _ _ _ f₁ f₂ _ h hf
    have hfeq : f₁ = f₂ := funext hf
    rw [← hfeq]; exact h
  exact dynFsSlot1_phases_closed (ℓ := ℓ) (w := w) (n := n_red) (q := q)
    (C_max := 2 ^ 28) (B := B) SaltPrfG hWin hLaw lawful_saltPrfG_domain hPtFixed C encT
    hI le_rfl hWH hBank
    A E qc R_dyn bPrim saltPrfAnsBudget saltPrfAnsBudget sessQueryMaxSaltPrf
    (fun _ => True) (fun _ => True) PostStep
    (shortAnsNonemptyAt_saltPrfSum hNEPrim)
    (fun _ _ => trivial) (fun _ _ => le_rfl)
    (mul_1536_wtStageExtra_le_saltPrfQC_XQ (n := n_red) C encT hWin.1 hw0
      (hbPrim_to_phaseQ hbPrim))
    ⟨hQSmall.init, hQSmall.handle, hQSmall.finish⟩ hQLeft hcI hcS hcF sc hLI hLS hLF
    (Reach := Reach) (Q_ok := Q_ok) hQok
    XI hXISum hXI_le XS hXSSum hXS_le XF hXFSum hXF_le
    (hGenAll.init hXISum) (hGenAll.handle hXSSum) (hGenAll.finish hXFSum)
    (saltPrf_canon_only hWin hLaw hPtEq hcapP C encT bPrim
      (fun g₀ x₀ _ => hSaltLen g₀ x₀) hXISum hROps.1 hQLeft.1)
    (saltPrf_canon_only hWin hLaw hPtEq hcapP C encT bPrim
      (fun g₀ x₀ _ => hSaltLen g₀ x₀) hXSSum hROps.2.1 hQLeft.2.1)
    (saltPrf_canon_only hWin hLaw hPtEq hcapP C encT bPrim
      (fun g₀ x₀ _ => hSaltLen g₀ x₀) hXFSum hROps.2.2 hQLeft.2.2)
    (fun g x y h hsa => hPA_out g x y h.1 hsa)
    hRtime hInitReach hFitsI hFitsS hFitsF
    (fun xIn => saltPrf_qfit_only (n_red := n_red) hw0 C encT
      (by rintro ((_ | ⟨_, hs⟩ | g₀) | _) hL x
          · exact ⟨rfl, trivial⟩
          · exact nomatch hs
          · exact ⟨rfl, trivial, hSaltLen g₀ x⟩
          · exact Bool.noConfusion hL)
      hQLeft.1 (.cons xIn .nil))
    (fun _ _ t s _ _ _ => saltPrf_qfit_only (n_red := n_red) hw0 C encT
      (by rintro ((_ | ⟨_, hs⟩ | g₀) | _) hL x
          · exact ⟨rfl, trivial⟩
          · exact nomatch hs
          · exact ⟨rfl, trivial, hSaltLen g₀ x⟩
          · exact Bool.noConfusion hL)
      hQLeft.2.1 (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
    (fun _ _ s b _ _ => saltPrf_qfit_only (n_red := n_red) hw0 C encT
      (by rintro ((_ | ⟨_, hs⟩ | g₀) | _) hL x
          · exact ⟨rfl, trivial⟩
          · exact nomatch hs
          · exact ⟨rfl, trivial, hSaltLen g₀ x⟩
          · exact Bool.noConfusion hL)
      hQLeft.2.2 (.cons s (.cons b .nil)))
    Q_init Q_step Q_fin
    ⟨rfl, Or.inl le_rfl,
      castQ hqPI (by rintro ((_ | _ | _) | _) <;> rfl),
      castQ hqGI (by rintro ((_ | _ | _) | _) <;> rfl)⟩
    ⟨rfl, Or.inl le_rfl,
      castQ hqPS (by rintro ((_ | _ | _) | _) <;> rfl),
      castQ hqGS (by rintro ((_ | _ | _) | _) <;> rfl)⟩
    ⟨rfl, Or.inl le_rfl,
      castQ hqPF (by rintro ((_ | _ | _) | _) <;> rfl),
      castQ hqGF (by rintro ((_ | _ | _) | _) <;> rfl)⟩

/-- Generic `SessAdv1Spec` assembler over an **opaque** `T_orig : OracleRAMTransducer`,
so `compileRedB` / `saltE` / `saltEC` are never unfolded during phase-spec wiring. -/
private theorem sessAdv1Spec_of_slot1_phases_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    (hℓ : ℓ < 10 ^ 6)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (T_orig : OracleRAMTransducer)
    (hStat : Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic.SessStaticOK T_orig)
    (tInitTight tStepTight tFinTight : ℕ)
    (hr : T_orig.r = numRegs) (htStepK : T_orig.tStepK = [])
    (htI : tInitTight ≤ T_orig.tInit) (htS0 : tStepTight ≤ T_orig.tStep)
    (htF : tFinTight ≤ T_orig.tFin)
    (hTimeSum : tInitTight + fsQ q * tStepTight + tFinTight ≤
      sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
    (Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T_orig.r → Prop)
    (hPhAll :
      let Q_init : PhaseQSpec :=
        { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
      let Q_step : PhaseQSpec :=
        { qPrim := 16, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
      let Q_fin : PhaseQSpec :=
        { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }
      let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
        sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
      let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
        outBits.length ≤ sessSlotAnsCap ℓ t ∧
        BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
          BitCodec.encode t ++ outBits
      ∀ xIn : (IdentityKey × IdentityKey) × Unit,
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w
           T_orig.initP tInitTight Q_init.qTotal (bankSz w)
           (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
           (fun _ snap₀ => Inv xIn (fsQ q) snap₀)
           (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
           (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
           T_orig.initP tInitTight (ansBudgetSum bPrim saltPrfAnsBudget)
           (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
           T_orig.initP tInitTight Q_init
           (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn)) ∧
        (∀ k snap, Inv xIn (k + 1) snap →
          ∀ t : (SlotG Pt ℓ).Domain, Q_ok t →
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w
              T_orig.handleP tStepTight Q_step.qTotal (bankSz w)
              (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap')
              snap (BitCodec.encode t) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
              (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
              T_orig.handleP tStepTight (ansBudgetSum bPrim saltPrfAnsBudget)
              snap (BitCodec.encode t) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
              T_orig.handleP tStepTight Q_step snap (BitCodec.encode t)) ∧
        (∀ k snap, Inv xIn k snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w
              T_orig.finishP tFinTight Q_fin.qTotal (bankSz w)
              (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap (BitCodec.encode b) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
              (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
              T_orig.finishP tFinTight (ansBudgetSum bPrim saltPrfAnsBudget)
              snap (BitCodec.encode b) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
              T_orig.finishP tFinTight Q_fin snap (BitCodec.encode b))) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) SaltPrfG
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      saltPrfAnsBudget sessQueryMaxSaltPrf
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl T_orig (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True) bPrim := by
  rcases T_orig with ⟨r0, initP, handleP, finishP, tInit, tStep, tFin, tStepK⟩
  dsimp only at hr htStepK htI htS0 htF hStat Inv hPhAll ⊢
  subst hr; subst htStepK
  let Q_init : PhaseQSpec :=
    { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
  let Q_step : PhaseQSpec :=
    { qPrim := 16, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
  let Q_fin : PhaseQSpec :=
    { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }
  have htS : ∀ gq : (SlotG Pt ℓ).Domain, sessSlotQPred ℓ n_red gq →
      (BitCodec.encode gq).length ≤ sessQueryMaxSlot ℓ n_red →
      tStepTight ≤ stepFuel w tStep [] (gameOf (SlotG Pt ℓ)) gq := by
    intro _ _ _; dsimp only [stepFuel]; exact htS0
  have hQBufEq :
      stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True) =
      stageQBufOKWhere (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True) := by
    funext rawLen bs
    rcases bs with _ | ⟨b, _⟩
    · rfl
    · cases b <;> rfl
  have hQPrimSum : Q_init.qPrim + fsQ q * Q_step.qPrim + Q_fin.qPrim ≤
      ratchetFsAdapterBudgetN (fsQ q) (qep + 1) := by
    change 0 + fsQ q * 16 + 0 ≤ ratchetFsAdapterBudgetN (fsQ q) (qep + 1)
    unfold ratchetFsAdapterBudgetN; omega
  have hQGameSum : Q_init.qGame + fsQ q * Q_step.qGame + Q_fin.qGame ≤ fsQ q := by
    change 0 + fsQ q * 1 + 0 ≤ fsQ q; omega
  have castQBuf : ∀ {p : MainSecurity.RAMProgram numRegs} {t : ℕ} {snap : RAMSnapshot numRegs}
      {bs : List Bool},
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
        p t (ansBudgetSum bPrim saltPrfAnsBudget) snap bs →
      RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
        (stageQBufOKWhere (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
        p t (ansBudgetSum bPrim saltPrfAnsBudget) snap bs :=
    fun h => hQBufEq ▸ h
  have hPhasesSpec :
      ∀ x : (IdentityKey × IdentityKey) × Unit, (BitCodec.encode x).length ≤ 4096 →
        (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w initP tInitTight
           Q_init.qTotal (bankSz w) (ansBudgetSum bPrim saltPrfAnsBudget)
           (fun s => ∀ a ∈ s, a < bankSz w)
           (fun aBits snap₀ =>
             BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv x (fsQ q) snap₀)
           (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
         RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
           (stageQBufOKWhere (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
           initP tInitTight (ansBudgetSum bPrim saltPrfAnsBudget)
           (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
           initP tInitTight Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv x (fuel + 1) snap →
          ∀ gq : (SlotG Pt ℓ).Domain, sessSlotQPred ℓ n_red gq →
            (BitCodec.encode gq).length ≤ sessQueryMaxSlot ℓ n_red →
              RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w handleP
                tStepTight Q_step.qTotal (bankSz w) (ansBudgetSum bPrim saltPrfAnsBudget)
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessSlotAnsCap ℓ gq ∧
                  BitCodec.encode (⟨gq, (gameOf (SlotG Pt ℓ)).decR gq outBits⟩ :
                      Σ q', (SlotG Pt ℓ).Range q') =
                    BitCodec.encode gq ++ outBits ∧
                  True ∧ Inv x fuel snap')
                snap (BitCodec.encode gq) ∧
              RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
                (stageQBufOKWhere (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
                handleP tStepTight (ansBudgetSum bPrim saltPrfAnsBudget)
                snap (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim
                saltPrfAnsBudget handleP tStepTight Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv x fuel snap →
          ∀ b : Bool,
            RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w finishP
              tFinTight Q_fin.qTotal (bankSz w) (ansBudgetSum bPrim saltPrfAnsBudget)
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
              finishP tFinTight (ansBudgetSum bPrim saltPrfAnsBudget) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim
              saltPrfAnsBudget finishP tFinTight Q_fin snap [b]) := by
    intro x _
    obtain ⟨hPI, hPS, hPF⟩ := hPhAll x
    refine ⟨⟨?_, castQBuf hPI.2.1, hPI.2.2⟩, ?_, ?_⟩
    · exact Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
        (sessPrimSpec ℓ Pt + SaltPrfG)
        (fun _ _ h => ⟨List.eq_nil_of_length_eq_zero (encode_unit_length _), h⟩) hPI.1
    · intro fuel snap hInv gq hqP hgqLen
      obtain ⟨hS1, hS2, hS3⟩ := hPS fuel snap hInv gq ⟨hqP, hgqLen⟩
      refine ⟨?_, castQBuf hS2, hS3⟩
      exact Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
        (sessPrimSpec ℓ Pt + SaltPrfG)
        (fun _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, trivial, h3⟩) hS1
    · intro fuel snap hInv b
      obtain ⟨hF1, hF2, hF3⟩ := hPF fuel snap hInv b
      exact ⟨hF1, castQBuf hF2, hF3⟩
  refine
    { hr_lo := by change 6 ≤ numRegs; decide
      hr_hi := by change numRegs ≤ 256; decide
      hProgBits := hStat.1
      hProgLen := hStat.2
      hQOutSem := sessAdv1Spec_hQOutSem_of_qGame_le
        (ansG_in := sessSlotAnsCap ℓ) (ansPredIn := fun _ _ => True)
        (R := ⟨numRegs, initP, handleP, finishP, tInit, tStep, tFin, []⟩) (Inv := Inv)
        htI htS htF hQGameSum
        (fun x hx => by
          obtain ⟨hPI, hPS, hPF⟩ := hPhasesSpec x hx
          exact ⟨⟨Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
              (sessPrimSpec ℓ Pt + SaltPrfG) (fun _ _ h => h.2) hPI.1, hPI.2.2⟩,
            fun fuel snap hInv gq hqP hgq =>
              ⟨(hPS fuel snap hInv gq hqP hgq).1, (hPS fuel snap hInv gq hqP hgq).2.2⟩,
            fun fuel snap hInv b =>
              ⟨(hPF fuel snap hInv b).1, (hPF fuel snap hInv b).2.2⟩⟩)
      hPhases := ⟨tInitTight, tStepTight, tFinTight, Q_init, Q_step, Q_fin, Inv,
        htI, htS, htF, hTimeSum, hQPrimSum,
        by show 0 ≤ 4; decide,
        by show 1 ≤ 2; decide,
        by show 0 ≤ 4; decide,
        le_rfl, le_rfl, le_rfl,
        fsSlot_wPrimExtra_sum_le (n_red := n_red) (qep := qep) (q := q) hℓ,
        hPhasesSpec⟩ }

/-- **Unconditional `SessAdv1Spec` at custom `bPrim` for `#22` Slice `s2` `D.fs.lSaltRed`**
(zero `Fits w (qep + 1)` binder). -/
theorem dynFsLSaltRed_sessAdv1Spec_at {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) SaltPrfG
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      saltPrfAnsBudget sessQueryMaxSaltPrf
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.lSaltRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      bPrim := by
  have _ := hnMin; have _ := hq32
  obtain ⟨T_orig, tI, tS, tF, Inv, hTeq, hStat, hr, htStepK, htI, htS0, htF, hTime, hPhAll⟩ :
      ∃ (T_orig : OracleRAMTransducer) (tI tS tF : ℕ)
        (Inv : ((IdentityKey × IdentityKey) × Unit) → ℕ → RAMSnapshot T_orig.r → Prop),
        (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.lSaltRed = T_orig ∧
        Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic.SessStaticOK T_orig ∧
        T_orig.r = numRegs ∧ T_orig.tStepK = [] ∧
        tI ≤ T_orig.tInit ∧ tS ≤ T_orig.tStep ∧ tF ≤ T_orig.tFin ∧
        tI + fsQ q * tS + tF ≤
          sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red ∧
        (let Q_init : PhaseQSpec :=
           { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
         let Q_step : PhaseQSpec :=
           { qPrim := 16, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
         let Q_fin : PhaseQSpec :=
           { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }
         let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
           sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
         let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
           outBits.length ≤ sessSlotAnsCap ℓ t ∧
           BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
             BitCodec.encode t ++ outBits
         ∀ xIn : (IdentityKey × IdentityKey) × Unit,
           (RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w
              T_orig.initP tI Q_init.qTotal (bankSz w)
              (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ snap₀ => Inv xIn (fsQ q) snap₀)
              (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
            RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
              (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
              T_orig.initP tI (ansBudgetSum bPrim saltPrfAnsBudget)
              (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
              T_orig.initP tI Q_init
              (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn)) ∧
           (∀ k snap, Inv xIn (k + 1) snap →
             ∀ t : (SlotG Pt ℓ).Domain, Q_ok t →
               RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w
                 T_orig.handleP tS Q_step.qTotal (bankSz w)
                 (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
                 (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap')
                 snap (BitCodec.encode t) ∧
               RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
                 (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
                 T_orig.handleP tS (ansBudgetSum bPrim saltPrfAnsBudget)
                 snap (BitCodec.encode t) ∧
               StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
                 T_orig.handleP tS Q_step snap (BitCodec.encode t)) ∧
           (∀ k snap, Inv xIn k snap →
             ∀ b : Bool,
               RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SaltPrfG) w
                 T_orig.finishP tF Q_fin.qTotal (bankSz w)
                 (ansBudgetSum bPrim saltPrfAnsBudget) (fun s => ∀ a ∈ s, a < bankSz w)
                 (fun _ _ => True) snap (BitCodec.encode b) ∧
               RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SaltPrfG) w
                 (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) SaltPrfG sessQueryMaxSaltPrf (fun _ => True))
                 T_orig.finishP tF (ansBudgetSum bPrim saltPrfAnsBudget)
                 snap (BitCodec.encode b) ∧
               StagePhaseQBound (sessPrimSpec ℓ Pt) SaltPrfG w bPrim saltPrfAnsBudget
                 T_orig.finishP tF Q_fin snap (BitCodec.encode b))) := by
    obtain ⟨hPtLe, _⟩ := ptBitsOf_spec hPtFixed
    have hStat0 := dynFsLSaltRed_static_ok (n_red := n_red) (qep := qep) (q := q)
      hWin hPtLe hℓ hWRAM C encT
    have hEq0 := dynSessionRAMRedsTight_lSaltRed_eq (n_red := n_red) (qep := qep) (q := q)
      hWin C K Dh encPt encT decT lam hop2PrgParams hop2PrfParams xSFig8
    obtain ⟨⟨hcI, hcS, hcF⟩, ⟨hr, htStepK, htI, htS0, htF⟩, Inv, hPhAll⟩ :=
      dynFsLSaltRed_phases_closed_inst (qep := qep) hWin hLaw hPtFixed hℓ hWRAM C encT hbPrim hNEPrim
    let hw0 := pos_of_ramWordWindow hWin
    let hI := saltPrfWireSurjR ℓ Pt w hw0
    let I_R := saltPrfTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT SaltPrfG I_R hI
    let _ := padPairCodec ℓ Pt C encT SaltPrfG I_R hI
    let E := saltE ℓ Pt C encT w
    let EC := saltEC ℓ Pt C encT w hw0 n_red
    let R_dyn := fsLiftRest1 ℓ Pt C encT SaltPrfG I_R
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsLSaltRed (Pt := Pt) ℓ C encT))
    have hTime0 := fsSlot_total_time_le
      (cI := R_dyn.init.cost) (cS := R_dyn.handle.cost) (cF := R_dyn.finish.cost)
      (rI := compReq E EC R_dyn.init) (rS := compReq E EC R_dyn.handle)
      (rF := compReq E EC R_dyn.finish)
      (lI := compLen E EC R_dyn.init) (lS := compLen E EC R_dyn.handle)
      (lF := compLen E EC R_dyn.finish)
      (qep := qep) (q := q) (n_red := n_red) (Pt := Pt) hWin hℓ hcI hcS hcF
    exact ⟨_, _, _, _, Inv, hEq0, hStat0, hr, htStepK, htI, htS0, htF, hTime0, hPhAll⟩
  rw [hTeq]
  exact sessAdv1Spec_of_slot1_phases_closed hℓ primImpl T_orig hStat tI tS tF
    hr htStepK htI htS0 htF hTime Inv hPhAll

/-- **Unconditional `SessAdv1Spec` at `bPrim := sessAllPrimCap` for `#22` Slice `s2` `D.fs.lSaltRed`**
(matching `SessionRedsPhaseSpecs.lSaltRed` verbatim with zero `Fits w (qep + 1)` binder). -/
theorem dynFsLSaltRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hnMin : sessionWireMin ≤ n_red) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
      dynHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) :=
      dynHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q)
    (xSFig8 : ℕ := dynFig8XS ℓ n_red q) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) SaltPrfG
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      saltPrfAnsBudget sessQueryMaxSaltPrf
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
        n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.lSaltRed
      (sessSlotQPred ℓ n_red) (fun _ => True) (fun _ _ => True)
      (fun pq => sessAllPrimCap ℓ pq.1) := by
  obtain ⟨k, hk, hkeq⟩ := hPtFixed
  exact dynFsLSaltRed_sessAdv1Spec_at hWin hLaw ⟨k, hk, hkeq⟩ hnMin hℓ hq32 hWRAM
    C K Dh encPt encT decT lam primImpl (fun _ => le_rfl)
    (shortAnsNonemptyAt_sessAllPrimCap fun p => (hkeq p).le.trans hk)
    hop2PrgParams hop2PrfParams xSFig8

end MainSpec

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1LSalt
