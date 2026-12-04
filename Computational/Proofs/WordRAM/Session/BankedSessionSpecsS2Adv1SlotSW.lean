/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.NativePhaseReloc  -- proof-setup: allow-public-import ShortAnsNonemptyAt appears in exported slotSaltRed and slotWireRed theorems
public import Computational.Proofs.WordRAM.Session.BankedSessionSpecs  -- proof-setup: allow-public-import SessAdv1Spec, sessAllPrimCap, sessPhaseTimeSlot, sessQueryMaxSlot, sessSlotAnsCap, sessSlotQPred appear in exported theorems
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynHop2CoinParamsTight, dynHop2PtPrfParamsTight appear in exported theorems
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in exported theorems
public import Computational.Specifications.LibsignalCli.CliBudgets
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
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
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse
import Computational.Proofs.WordRAM.Compile.InlineWordOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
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
import Computational.Proofs.WordRAM.Session.FsPhaseCodec
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.FsSimLWireBase
import Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps
import Computational.Proofs.WordRAM.Session.FsSimSlotBase
import Computational.Proofs.WordRAM.Session.FsSimSlotOps
import Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst
import Computational.Proofs.WordRAM.Session.FsSimSlotStep
import Computational.Proofs.WordRAM.Session.FsSimSlotWireInst
import Computational.Proofs.WordRAM.Session.FsSliceInst
import Computational.Proofs.WordRAM.Session.FsWireSurj
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.SessionTouchedClose
import Computational.Proofs.WordRAM.Session.SessionTouchedLWire
import Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase
import Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.WireSurjIso
import Mathlib.Data.Nat.Log

/-!
# Unconditional `#22` Slice `s2` `slotSaltRed` & `slotWireRed` Banked Phase Specs (`BankedSessionSpecsS2Adv1SlotSW`)

**Not trusted.** Discharges the `SessionRedsPhaseSpecs.{slotSaltRed, slotWireRed}` fields
(`BankedSessionSpecs.lean:1298-1324`) for `(dynSessionRAMRedsTight …).fs.{slotSaltRed, slotWireRed}`
across all `m < 2 * (fsQ q + maxForwardJumps + 2)` with zero open obligations and zero
`Fits w (qep + 1)` hypothesis:

1. **`dynFsSlotSaltRed_sessAdv1Spec_at` & `dynFsSlotSaltRed_sessAdv1Spec`**: proves `SessAdv1Spec`
   on `SlotG Pt ℓ → SlotG Pt ℓ` at `sessPhaseTimeSlot` and `ratchetFsAdapterBudgetN (fsQ q) (qep + 1)`.
2. **`dynFsSlotWireRed_sessAdv1Spec_at` & `dynFsSlotWireRed_sessAdv1Spec`**: proves `SessAdv1Spec`
   on `SlotG Pt ℓ → SlotG Pt ℓ` at `sessPhaseTimeSlot` and `ratchetFsAdapterBudgetN (fsQ q) (qep + 1)`.
3. **Closed `0`-hypothesis Regime A (`w = 64, ℓ = 999999, n = 2 ^ 20, qep = 105, q = 100`) &
   wide-word Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130, qep = 2 ^ 30 + 5, q = 2 ^ 30`, zero
   `ramWireMax`) witnesses** at both `BitVec 256` and ground `X25519Pt` (`realPEParams`, `x25519Dh`)
   for both `slotSaltRed` and `slotWireRed`.

LEAVES: `#22` (`TCH-2` Session `s2` `slotSaltRed` & `slotWireRed`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.AEAD.Costed (lctTy saltWireOps saltWireSig slotAdTy slotOtccaIface)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 dummyKey)
open CryptoGames.Ratchet.LibsignalInst.Costed (decKE decRE emptySaltSlotStE encKE encRE eqADE eqCE
  eqChalSomeE eqSaltE isSlotChalSaltE isSomeE leE orE ostTy otImplDecC otImplEncC querySlotDecC
  querySlotEncC saltOfE saltSlotStTy sampleSlotIdealC sampleSlotMsgKeyC sampleSlotSeedC slotKeyOfC
  slotRedDecC slotRedEncC slotRedHandleC slotSaltDecC slotSaltEncC slotSaltInitC slotSaltRedProg
  slotWireRedProg)
open CryptoVerification.E2E (Bytes idsOf ratchetFsAdapterBudgetN)
open CryptoVerification.E2E.Abstract (instBitCodecX25519PtAbstract instInhabitedX25519PtAbstract
  sessionWireMin)
open CryptoVerification.E2E.RAM (PtPrfG SessPrimArgs SlotG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (realPEParams)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRAMTransducer OracleRangeCodec RAMMacros
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum stepFuel)
open MainSecurity.RAMBound (nativeWire)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort AtomicSymOp B BV128 BV256 Comp
  CostedReduction Env Expr IdKey Iface OTCCATag Ops PlainT Sig Ty U64 UniformSamplerTag Var
  atomicFsOps atomicPureOps atomicSig bits derivedMsgKeysT extractPtPrfBaseIface liftRen slotAdOfV
  slotAdT slotAdV slotOtccaCodec slotOtccaTargetIface toLEBytes wireSaltCtOfV wireSaltCtT
  wireSaltCtV wireSignalHdrT)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1SlotSW

open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_unit_length
  lawfulBitCodec_bitVec)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (bits_le_qR_add_15 compCostBoundUB
  compCostBound_le_UB exprCostBoundUB slotRedHandleC_cost_le slotSaltDecC_cost_le
  slotSaltEncC_cost_le slotSwQC slotSwQueryMacro_cost_le slotSwSC slotSwSampMacro_cost_le swOpCU
  swOpMacro_cost_le)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsSlotSaltRedAtomic
  fsSlotWireRedAtomic slotSwMacroBundle swBaseTy swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle castHandle compCostBound
  compWkTop1 compilePureComp compilePureComp_cost_le compilePureExpr compilePureRed exprCostBound
  mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqPlainExpr eqSaltExpr
  eqSlotAdExpr eqWireSaltCtExpr eqWireSignalHdrExpr exprWkTop1 fitPlainExpr idKeyLitExpr
  lHeaderExpr lIdsExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr pkLitExpr
  saltOfSlotAdExpr sampleIdealComp sampleMsgKeyComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_queries OpQTbl RestQ TEmbed
  guardQ inlRed liftC liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_option_none_len
  encode_option_some_len encode_sum_inl_len encode_sum_inr_len shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Compile.CanonQueries (GenCanonC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (compReq_le_nodes exprReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueriesIn.mono)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (compileExpr exprExtra exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (encode_bytes_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  numRegs opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (queriesIn_inlR queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC queries_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_bitCodecPt lawful_publicKey
  lawful_slotG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainStages (PhaseQSpec StagePhaseQBound
  stageQBufOKWhere)
open Computational.Proofs.WordRAM.Link.BankedChainStep (PassAInMode)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (slotOtccaCod_adm)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecs (SessAdv1Spec
  sessAdv1Spec_hQOutSem_of_qGame_le sessAllPrimCap sessPhaseTimeSlot sessQueryMaxFs
  sessQueryMaxSlot sessSlotAnsCap sessSlotAnsCap_pos sessSlotQPred
  shortAnsNonemptyAt_sessAllPrimCap)
open Computational.Proofs.WordRAM.Session.AutoSessBankedS2Core (compXBSum_of_compXB noLIdsE_liftStaticE
  noLIdsC_liftStaticC noLIdsE_renameM noLIdsC_renameM wkBotVar_cons_eq_liftRen
  elimDynExpr_liftStaticE elimDynComp_liftStaticC noLIdsC_reSampC
  liftBotRen liftBotRen_botVar liftBotRen_wkBotVar liftBotRen_succ liftBotRen_liftRen
  liftBotRen_liftRen_eq elimDynExpr_renameM elimDynComp_renameM
  exprNodes_elimDyn_compilePureExpr_le tightENP_elimDyn_of_exprNoOp
  tightEN_elimDyn_compilePureExpr_le tightCN_elimDyn_compilePureComp_le
  swOpBExt swOpNExt swOpMacroExt_tightEN_le swOpMacroExt_exprNodes_le
  bits_div_256_of_fits_local bytesLen32_op_ok_local bytesTake32_op_ok_local
  bv256Lit0_op_ok_local slotLiftE_signalEncodeSerOnlyExpr_ok_local)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Base (dynFsSlotSaltRed_fsPreSmall
  dynFsSlotWireRed_fsPreSmall fsLiftRest1_reSampR_small_and_ops fsPadSmallTag fsPadSmallTag_isLeft)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1Canon (asmCompileComp_canonSum_on
  shortAnsAt_to_fsSlotPadA slotOtccaQC_canonOn stageQBufOKWhereLocal stageQBufOKWhere_of_fsPad)
open Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1PhaseCore (
  dynFsSlot1_phases_closed fsSlotActualXF fsSlotActualXI fsSlotActualXS fsSlotTightDelta
  fsSlotTight_bank_and_fits fsSlot_wPrimExtra_sum_le mul_1536_wtStageExtra_le_slotOtccaQC_XQ)
open Computational.Proofs.WordRAM.Session.DynFsCompiledRedsStatic (dynFsCompiledReds_static)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv botVar defaultIdKey
  defaultIdOf dynExtOps dynIdKeyE dynInTy dynPartyIdKeyE elimDynComp elimDynExpr elimDynRed
  instDynComp instDynExpr instDynRed liftC_elimDynComp_queries_eq liftStaticC liftStaticE noLIdsC
  noLIdsE pureOpLiftFs ren2 ren3 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (aeadKDecExprExt aeadKEncExprExt
  aeadRDecExprExt aeadREncExprExt dynFsSlotSaltRed dynFsSlotSaltRedExt dynFsSlotSaltRedExt_inst_fs
  dynFsSlotSaltRedR_ops dynFsSlotWireRed dynFsSlotWireRedExt dynFsSlotWireRedExt_inst_fs
  dynFsSlotWireRedR_ops fsSlotSaltRedAtomicExt fsSlotWireRedAtomicExt liftStaticRed
  slotSwMacroBundleExt swOpMacroExt swOpsOf)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8XS dynFsCompileCodeInst
  dynFsCompiledReds dynFsSlotCC dynOneStageGameCodecCode)
open Computational.Proofs.WordRAM.Session.DynSessionRAMRedsTightStatic (SessStaticOK)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2CoinParamsTight
  dynHop2PtPrfParamsTight dynSessionRAMRedsTight)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_inlR_iff
  compFitsW_renameM_iff compNodes_inlR compNodes_renameM compQFit_inlR_iff compQFit_renameM_iff
  cost_inlR exactX_inlR_eq exactX_renameM_eq gsupp_inlR_eq reSampC_elimDynComp reSampC_instDynComp
  reSampC_renameM reSampR_elimDynRed wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (compNodes_liftC_elimDynComp_le
  compQFit_liftC_elimDynComp_iff cost_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds
  pureOpEmbFs wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest1 fsPadIface fsPadSurj fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsDst fsFB fsHB fsOtherTD fsOtherTS
  fsOtherXMax fsPrimAnsCap fsSlotAnsCap slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (fsAdvSampCode fsAdvSampCode_R fsAdvSampCode_ok35
  fsEMF0 fsOpB)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum compXBSum_sampleIdealBlocksC envRen
  sampleIdealBlocksC sampleIdealBlocksC_gsupp_len)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (slotRTSer slotRTSer_bits_inl
  slotRTSer_bits_inr)
open Computational.Proofs.WordRAM.Session.FsReSamp (fsSampFn liftC_reSampC_cost slotOtccaTargetIfaceR
  slotOtccaWireSurjR)
open Computational.Proofs.WordRAM.Session.FsSim1Inst (encode_vec8_length inOK_of_len_le_slot
  nativeWire_decodeOut slotG_range_lawful)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (bindSumBound compXBSum_bind_of_finite)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsSlotPadA padDomCodec padPairCodec
  redQueriesIn_liftRestRed_isLeft slotG_sigma_split)
open Computational.Proofs.WordRAM.Session.FsSimSlotAeadOps (slotLiftE_aeadKDecExpr_ok
  slotLiftE_aeadKEncExpr_ok slotLiftE_aeadRDecExpr_ok slotLiftE_lHeaderExpr_ok
  slotLiftE_signalMsgEncode)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (ChalBound SlotAdBound SlotRespOK
  WireSaltCtBound encode_wireSaltCtOfV_len exactX_le_dynX_slot fits_bytes_of_len fits_of_lt_2p64
  fits_opFitsK_of_headroom fsEMF_extR7 fsTbl_postE_nodes layoutOK_of_compReq_le
  sessOK_caseSum_max sessOK_ite_max slotAdBound_of_enc_len slotE slotEC slotEC_extRC7
  slotEC_sampX_eq slotE_opX_le slotLiftC slotLiftE slotPadA_gsuppFinite slotPadI
  slotQueryFit_enc_bound slotRTSer_time_le slotSiteD valFitsW_bv128 valFitsW_bv256 valFitsW_idKey
  valFitsW_slotQenc valFitsW_u64)
open Computational.Proofs.WordRAM.Session.FsSimSlotOps (fsTbl_postE_renameM idKeyLitExpr_ok
  liftC_renameM qFree_idKeyLitExpr qFree_pkLitExpr qFree_renameM qFree_saltOfSlotAdExpr
  sessOK_wkTop1 slotLiftC_renameM slotLiftE_letE_eq slotLiftE_pair slotLiftE_renameM
  slotLiftE_ret_of_qFree wkTop1Ren)
open Computational.Proofs.WordRAM.Session.FsSimSlotSaltInst (atomicFsOps_cost_pos
  compNodes_liftC_le_tightCN exprNoOp exprNodes_renameM' fsTblAdv_postLe slotSwQB
  slotSwQueryMacro_tightCN_le slotSwSB slotSwSampMacro_tightCN_le srcExprN srcTightCN srcTightEN
  swOpB swOpMacro_exprNodes_le swOpMacro_tightEN_le swOpN tightCN tightCN_compilePureComp_le
  tightCN_reSampC tightCN_renameM tightEN tightENP tightENP_fst_le tightENP_renameM)
open Computational.Proofs.WordRAM.Session.FsSimSlotStep (OstSlotOK SaltSlotOK SlotSaltReach
  SlotWireReach chalBound_some_of_enc compile_eqSaltE_ok compile_isSlotChalSaltE_ok
  enc_opt_len_le_of_wireSaltCtBound env_get_succ env_get_zero qFree_compile_eqChalSomeE
  qFree_compile_eqSaltE qFree_compile_isSlotChalSaltE qFree_compile_saltOfE saltSlotOK_mono
  saltSlotStAT sessOK_of_cm_eq sessOK_of_eq sessOK_of_opq sessOK_to_opq slotCompileC slotCompileE
  slotCompileE_bool slotCompileE_fst slotCompileE_ite slotCompileE_not slotCompileE_snd
  slotCompileE_var slotLiftCOpq slotLiftC_bind_eq
  slotLiftC_caseOpt_qFree slotLiftC_caseSum_qFree slotLiftC_compWkTop1 slotLiftC_ite_qFree
  slotLiftC_ite_sessOK slotLiftC_otImplEncC_ok slotLiftC_querySlotDecC_ok slotLiftC_querySlotEncC_ok
  slotLiftC_ret_eq slotLiftC_slotKeyOfC_ok slotLiftC_slotRedEncC_ok
  slotLiftC_slotSaltEncC_false_ok slotLiftC_slotSaltInitC_ok slotLiftE_compile_eqChalSomeE_ok
  slotLiftE_or_sessOK slotLiftE_wkTop1)
open Computational.Proofs.WordRAM.Session.FsSimSlotWireInst (slotWire_step_runtime)
open Computational.Proofs.WordRAM.Session.FsSliceInst (fits_fsPrimAnsCap fits_fsSlotAnsCap)
open Computational.Proofs.WordRAM.Session.FsWireSurj (slotAdOfV_slotAdV wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessSendMaxSlot slotQueryFit)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessionTouchedClose (compileExpr_fsEMF97_okT)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWire (RedGenOK1HTSum dynSlotWireRed_genHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedLWireBase (compileComp_fsEMF97_okHTSum)
open Computational.Proofs.WordRAM.Session.SessionTouchedSliceFs (slotOtccaEC_extOKCHaltOn)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_leafPremises_regimeA
  e0_leafPremises_regimeB)
open Computational.Proofs.WordRAM.Session.SpkExtCode (finishPCN handlePCN initPCN nativeRC)

/-! ## §1. Structural Helpers: `noLIdsC` (`maxLIdsC = 0`), `NoGameTag`, & `dynSlotSaltRed_genHTSum` -/

section StructuralHelpers

private theorem compQFit_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (U₀ : I.Tag → Prop) (hUQ : ∀ g x, U₀ g → Q g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      QueriesIn U₀ c → ∀ ρ : Env Γ, compQFit A Q c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g a, hc, ρ => hUQ g (a.eval ρ) hc
  | _, _, .bind c k, hc, ρ =>
      ⟨compQFit_of_queriesIn A Q U₀ hUQ c hc.1 ρ,
        fun x _ => compQFit_of_queriesIn A Q U₀ hUQ k hc.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, hc, ρ => by
      dsimp only [compQFit]; split_ifs
      · exact compQFit_of_queriesIn A Q U₀ hUQ c hc.1 ρ
      · exact compQFit_of_queriesIn A Q U₀ hUQ d hc.2 ρ
  | _, _, .caseOpt e n s, hc, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | none => exact compQFit_of_queriesIn A Q U₀ hUQ n hc.1 ρ
      | some x => exact compQFit_of_queriesIn A Q U₀ hUQ s hc.2 (.cons x ρ)
  | _, _, .caseSum e l r, hc, ρ => by
      dsimp only [compQFit]
      cases e.eval ρ with
      | inl x => exact compQFit_of_queriesIn A Q U₀ hUQ l hc.1 (.cons x ρ)
      | inr y => exact compQFit_of_queriesIn A Q U₀ hUQ r hc.2 (.cons y ρ)
  | _, _, .iter _ _ body, hb, ρ =>
      fun _ _ a _ => compQFit_of_queriesIn A Q U₀ hUQ body hb (.cons a ρ)
  | _, _, .findM _ _ p, hp, ρ | _, _, .anyM _ _ p, hp, ρ
  | _, _, .mapM _ _ p, hp, ρ | _, _, .consumeFirstM _ _ p _, hp, ρ =>
      fun x _ => compQFit_of_queriesIn A Q U₀ hUQ p hp (.cons x ρ)
  | _, _, .foldM _ _ _ f, hf, ρ =>
      fun _ _ x _ acc _ => compQFit_of_queriesIn A Q U₀ hUQ f hf (.cons x (.cons acc ρ))

private theorem sessAllPrimCap_eq_alt (ℓ : ℕ) (o : SessionPrim.SessOp) :
    sessAllPrimCap ℓ o =
      Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ o := by
  rcases o with symOp | grpOp | spqrOp | _ | _ | curveOp | _
  · cases symOp <;> rfl
  · cases grpOp <;> rfl
  · cases spqrOp <;> rfl
  · rfl
  · rfl
  · cases curveOp <;> rfl
  · rfl

private theorem costedRed_parts_eq {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : ReductionDsl.GameCodec S G}
    {rIn aIn aOut out : Ty S}
    {R₁ R₂ : CostedReduction O I G Cd rIn aIn aOut out}
    {cI₁ : Comp O I [rIn] (.prod aIn R₁.σ)} {cI₂ : Comp O I [rIn] (.prod aIn R₁.σ)}
    {cH₁ : Comp O I [R₁.σ, Cd.Q] (.prod Cd.R R₁.σ)}
    {cH₂ : Comp O I [R₁.σ, Cd.Q] (.prod Cd.R R₁.σ)}
    {cF₁ : Comp O I [R₁.σ, aOut] out} {cF₂ : Comp O I [R₁.σ, aOut] out}
    (h : R₁ = R₂)
    (hi1 : R₁.init = cI₁ := by rfl) (hi2 : R₂.init ≍ cI₂ := by rfl)
    (hh1 : R₁.handle = cH₁ := by rfl) (hh2 : R₂.handle ≍ cH₂ := by rfl)
    (hf1 : R₁.finish = cF₁ := by rfl) (hf2 : R₂.finish ≍ cF₂ := by rfl) :
    cI₁ = cI₂ ∧ cH₁ = cH₂ ∧ cF₁ = cF₂ := by
  subst h; subst hi1; subst hh1; subst hf1
  exact ⟨eq_of_heq hi2, eq_of_heq hh2, eq_of_heq hf2⟩

private theorem fsTblAdv_pure_none (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] (C : Crypto)
    (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW) (p : ReductionDsl.AtomicPureOp) :
    (fsTblAdv ℓ Pt C encT W ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false :=
  rfl

private theorem band_eq_true {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private def noIdsOfOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] {C : Crypto}
    {encT : Pt → PublicKey} :
    (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op → Bool
  | .inr (.inr .idsOf) => false
  | _ => true

private theorem noLIdsE_aeadKEncExprExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (aeadKEncExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [aeadKEncExprExt, dynPartyIdKeyE, DynIdBase.dynIdKeyE]
  simp only [noLIdsE, noLIdsE_liftStaticE, Bool.and_self]

private theorem noLIdsE_aeadKDecExprExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    noLIdsE (aeadKDecExprExt (Pt := Pt) ℓ C encT) = true := by
  dsimp only [aeadKDecExprExt, dynPartyIdKeyE, DynIdBase.dynIdKeyE]
  simp only [noLIdsE, noLIdsE_liftStaticE, Bool.and_self]

private theorem noLIdsE_swOpMacroExt {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey)
    (o : (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf).Op) (ho : noIdsOfOp o = true) :
    noLIdsE (swOpMacroExt (Pt := Pt) ℓ C encT o) = true := by
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · exact noLIdsE_aeadKEncExprExt C encT
  · exact noLIdsE_aeadKDecExprExt C encT
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · dsimp only [swOpMacroExt, aeadREncExprExt, noLIdsE]
    refine band_eq_true (noLIdsE_liftStaticE _) (band_eq_true rfl ?_)
    exact (noLIdsE_renameM _ _).trans (noLIdsE_aeadKEncExprExt C encT)
  · dsimp only [swOpMacroExt, aeadRDecExprExt, noLIdsE]
    refine band_eq_true ?_ rfl
    refine band_eq_true (noLIdsE_liftStaticE _) ?_
    refine band_eq_true (noLIdsE_liftStaticE _) (band_eq_true rfl ?_)
    exact (noLIdsE_renameM _ _).trans (noLIdsE_aeadKDecExprExt C encT)
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact Bool.noConfusion ho
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _
  · exact noLIdsE_liftStaticE _

private theorem noLIdsE_compilePureExpr_slotSw {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
      (e : Expr (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) Γ t),
      ExprOps (fun o => noIdsOfOp o = true) e →
      noLIdsE (compilePureExpr (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) e) = true := by
  intro Γ t e he
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha => exact iha he
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb =>
      simp only [compilePureExpr, noLIdsE, iha he.1, ihb he.2, Bool.and_self]
  | ite c a b ihc iha ihb | caseOpt c a b ihc iha ihb | caseSum c a b ihc iha ihb
  | tset c a b ihc iha ihb =>
      simp only [compilePureExpr, noLIdsE, ihc he.1, iha he.2.1, ihb he.2.2, Bool.and_self]
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
      simp only [compilePureExpr, noLIdsE, ihl he.1, ihp he.2, Bool.and_self]
  | foldrB _ l z f ihl ihz ihf =>
      simp only [compilePureExpr, noLIdsE, ihl he.1, ihz he.2.1, ihf he.2.2, Bool.and_self]
  | op o a iha =>
      change (noLIdsE (compilePureExpr (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) a) &&
        noLIdsE (Expr.wkTop1 ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).opMacro o))) = true
      refine band_eq_true (iha he.2) ?_
      dsimp only [slotSwMacroBundleExt, Expr.wkTop1]
      exact (noLIdsE_renameM _ _).trans (noLIdsE_swOpMacroExt C encT o he.1)

private theorem noLIdsC_compilePureComp_slotSw {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) :
    ∀ {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
      (c : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) _ Γ t),
      CompOps (fun o => noIdsOfOp o = true) c →
      noLIdsC (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c) = true := by
  intro Γ t c hc
  induction c with
  | ret e => exact noLIdsE_compilePureExpr_slotSw C encT e hc
  | sample s e =>
      change (noLIdsE (compilePureExpr (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) e) &&
        noLIdsC (compWkTop1 ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s))) = true
      refine band_eq_true (noLIdsE_compilePureExpr_slotSw C encT e hc) ?_
      dsimp only [slotSwMacroBundleExt, compWkTop1]
      exact (noLIdsC_renameM _ _).trans (noLIdsC_liftStaticC _)
  | query g e =>
      change (noLIdsE (compilePureExpr (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) e) &&
        noLIdsC (compWkTop1 ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g))) = true
      refine band_eq_true (noLIdsE_compilePureExpr_slotSw C encT e hc) ?_
      dsimp only [slotSwMacroBundleExt, compWkTop1]
      exact (noLIdsC_renameM _ _).trans (noLIdsC_liftStaticC _)
  | bind c k ihc ihk =>
      simp only [compilePureComp, noLIdsC, ihc hc.1, ihk hc.2, Bool.and_self]
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      simp only [compilePureComp, noLIdsC, noLIdsE_compilePureExpr_slotSw C encT b hc.1,
        ihc hc.2.1, ihd hc.2.2, Bool.and_self]
  | iter _ e body ihb | findM _ e body ihb | anyM _ e body ihb | mapM _ e body ihb =>
      simp only [compilePureComp, noLIdsC, noLIdsE_compilePureExpr_slotSw C encT e hc.1,
        ihb hc.2, Bool.and_self]
  | consumeFirstM _ l p mk ihp =>
      simp only [compilePureComp, noLIdsC, noLIdsE_compilePureExpr_slotSw C encT l hc.1,
        ihp hc.2.1, noLIdsE_compilePureExpr_slotSw C encT mk hc.2.2, Bool.and_self]
  | foldM _ l z f ihf =>
      simp only [compilePureComp, noLIdsC,
        noLIdsE_compilePureExpr_slotSw C encT l hc.1,
        noLIdsE_compilePureExpr_slotSw C encT z hc.2.1, ihf hc.2.2, Bool.and_self]

private theorem maxLIdsC_reSampC_slotSw_eq_zero {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (c : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) _ Γ t)
    (hc : CompOps (fun o => noIdsOfOp o = true) c) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) = 0 := by
  apply maxLIdsC_eq_zero_of_noLIds
  rw [noLIdsC_reSampC]
  exact noLIdsC_compilePureComp_slotSw C encT c hc

private def swNoIdsE {S : Sig} {O : Ops S} (p : O.Op → Bool) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => p o && swNoIdsE p a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
    swNoIdsE p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => swNoIdsE p a && swNoIdsE p b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => swNoIdsE p c && swNoIdsE p a && swNoIdsE p b

private def swNoIdsC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => swNoIdsE p e
  | _, _, .bind c k => swNoIdsC p c && swNoIdsC p k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    swNoIdsE p b && swNoIdsC p c && swNoIdsC p d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
    swNoIdsE p e && swNoIdsC p body
  | _, _, .consumeFirstM _ l c mk => swNoIdsE p l && swNoIdsC p c && swNoIdsE p mk
  | _, _, .foldM _ l z f => swNoIdsE p l && swNoIdsE p z && swNoIdsC p f

private theorem swNoIdsE_sound {S : Sig} {O : Ops S} (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      swNoIdsE p e = true → ExprOps (fun o => p o = true) e := by
  intro Γ t e h
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op _ _ ih =>
      simp only [swNoIdsE, Bool.and_eq_true] at h
      exact ⟨h.1, ih h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2
  | mapB _ _ _ ih1 ih2 =>
      simp only [swNoIdsE, Bool.and_eq_true] at h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 | foldrB _ _ _ _ ih1 ih2 ih3 =>
      simp only [swNoIdsE, Bool.and_eq_true] at h
      exact ⟨ih1 h.1.1, ih2 h.1.2, ih3 h.2⟩

private theorem swNoIdsC_sound {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (p : O.Op → Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      swNoIdsC p c = true → CompOps (fun o => p o = true) c := by
  intro Γ t c h
  induction c with
  | ret e | sample _ e | query _ e => exact swNoIdsE_sound p e h
  | bind _ _ ih1 ih2 =>
      simp only [swNoIdsC, Bool.and_eq_true] at h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      simp only [swNoIdsC, Bool.and_eq_true] at h
      exact ⟨swNoIdsE_sound p b h.1.1, ih1 h.1.2, ih2 h.2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      simp only [swNoIdsC, Bool.and_eq_true] at h
      exact ⟨swNoIdsE_sound p e h.1, ih h.2⟩
  | consumeFirstM _ l _ mk ih =>
      simp only [swNoIdsC, Bool.and_eq_true] at h
      exact ⟨swNoIdsE_sound p l h.1.1, ih h.1.2, swNoIdsE_sound p mk h.2⟩
  | foldM _ l z _ ih =>
      simp only [swNoIdsC, Bool.and_eq_true] at h
      exact ⟨swNoIdsE_sound p l h.1.1, swNoIdsE_sound p z h.1.2, ih h.2⟩

private theorem maxLIdsC_reSampC_slotSw_b {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (c : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf) _ Γ t)
    (hc : swNoIdsC noIdsOfOp c = true := by rfl) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) = 0 :=
  maxLIdsC_reSampC_slotSw_eq_zero hw0 C encT c (swNoIdsC_sound noIdsOfOp c hc)

/-- Tag predicate on `slotPadI` excluding `.inr` and `.inl (.inr (.inr _))` (`OTCCATag` game queries). -/
private def NoGameTag (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (w : ℕ) (hw0 : 0 < w) :
    (slotPadI ℓ Pt C encT w hw0).Tag → Prop :=
  fun g => g.isLeft = true ∧
    match g with
    | .inl (.inr (.inr _)) => False
    | _ => True

private theorem exprOps_true_local {S : Sig} {O : Ops S} {P : O.Op → Prop}
    (hP : ∀ o, P o) : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), ExprOps P e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ ih => exact ⟨hP o, ih⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 | tget _ _ ih1 ih2
  | letE _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | foldrB _ _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 => exact ⟨ih1, ih2, ih3⟩

private theorem compOps_true_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O.Op → Prop} (hP : ∀ o, P o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), CompOps P c := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e => exact exprOps_true_local hP e
  | bind _ _ ih1 ih2 => exact ⟨ih1, ih2⟩
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      exact ⟨exprOps_true_local hP b, ih1, ih2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      exact ⟨exprOps_true_local hP e, ih⟩
  | consumeFirstM _ l _ mk ih =>
      exact ⟨exprOps_true_local hP l, ih, exprOps_true_local hP mk⟩
  | foldM _ l z _ ih =>
      exact ⟨exprOps_true_local hP l, exprOps_true_local hP z, ih⟩

private theorem queriesIn_noGame_slotLiftC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : QueriesIn (fun _ => False) c) :
    QueriesIn (NoGameTag ℓ Pt C encT w hw0) (slotLiftC hw0 C encT c) := by
  dsimp only [slotLiftC, slotOtccaTargetIfaceR]
  refine (queriesIn_inlR _ _ _).mpr ?_
  have hr : QueriesIn (I := reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw0))
      (fun _ => False) (reSampC (fsSampFn ℓ Pt w hw0) c) :=
    (queriesIn_reSampC (I := slotOtccaTargetIface ℓ Pt)
      (fsSampFn ℓ Pt w hw0) (fun _ => False) c).mpr hc
  exact queriesIn_liftC (fun _ hs => Bool.noConfusion hs) _
    (compOps_true_local (fun _ _ => ⟨rfl, trivial⟩) _)
    (QueriesIn.mono (fun _ (h : False) => h.elim) _ hr)

private theorem comp_queries_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      (c.renameM ξ).queries wt ws = c.queries wt ws := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

private theorem guardQ_queries_eq_zero {S : Sig} {O : Ops S} {ι' ι₀ : Type}
    {T' : OracleSpec ι'} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (tbl : OpQTbl O T') (wt : I'.Tag → ℕ) (ws : I'.smp.Samp → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t)
    (hc : c.queries wt ws = 0) :
    (guardQ tbl e c).queries wt ws = 0 := by
  dsimp only [guardQ]
  split_ifs
  · rfl
  · exact hc

private theorem guardQ_queries_le {S : Sig} {O : Ops S} {ι' ι₀ : Type}
    {T' : OracleSpec ι'} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (tbl : OpQTbl O T') (wt : I'.Tag → ℕ) (ws : I'.smp.Samp → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t) (k : ℕ)
    (hc : c.queries wt ws ≤ k) :
    (guardQ tbl e c).queries wt ws ≤ k := by
  dsimp only [guardQ]
  split_ifs
  · exact Nat.zero_le _
  · exact hc

private theorem liftE_queries_inr_eq_zero {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (wt : (withOpQ I Emb tbl (noStbl (T' := T') I)).Tag → ℕ)
    (hw : ∀ o h, wt (.inl ⟨o, h⟩) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      (liftE I Emb tbl (noStbl (T' := T') I) e).queries wt (fun _ => 0) = 0 := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      dsimp only [liftE]
      split_ifs with h
      · simp only [Comp.queries, iha, hw o h]
      · exact guardQ_queries_eq_zero tbl wt _ _ _ (by simp only [Comp.queries, iha])
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      exact guardQ_queries_eq_zero tbl wt _ _ _ (by simp only [Comp.queries, ih])
  | letE _ _ ih1 ih2 =>
      exact guardQ_queries_eq_zero tbl wt _ _ _ (by simp only [Comp.queries, ih1, ih2])
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 =>
      exact guardQ_queries_eq_zero tbl wt _ _ _
        (by simp only [Comp.queries, Comp.wk1, comp_queries_renameM, ih1, ih2])
  | ite _ _ _ ih1 ih2 ih3 =>
      exact guardQ_queries_eq_zero tbl wt _ _ _
        (by simp only [Comp.queries, Comp.wk1, comp_queries_renameM, ih1, ih2, ih3]; omega)
  | caseOpt _ _ _ ih1 ih2 ih3 =>
      exact guardQ_queries_eq_zero tbl wt _ _ _
        (by simp only [Comp.queries, Comp.wk1, comp_queries_renameM, ih1, ih2, ih3]; omega)
  | caseSum _ _ _ ih1 ih2 ih3 =>
      exact guardQ_queries_eq_zero tbl wt _ _ _
        (by simp only [Comp.queries, comp_queries_renameM, ih1, ih2, ih3]; omega)
  | tset _ _ _ ih1 ih2 ih3 =>
      exact guardQ_queries_eq_zero tbl wt _ _ _
        (by simp only [Comp.queries, Comp.wk1, Comp.wk2, comp_queries_renameM, ih1, ih2, ih3])
  | findB _ _ _ ih1 ih2 | anyB _ _ _ ih1 ih2 | mapB _ _ _ ih1 ih2 =>
      exact guardQ_queries_eq_zero tbl wt _ _ _
        (by simp only [Comp.queries, comp_queries_renameM, ih1, ih2, Nat.mul_zero])
  | foldrB _ _ _ _ ih1 ih2 ih3 =>
      exact guardQ_queries_eq_zero tbl wt _ _ _
        (by simp only [Comp.queries, comp_queries_renameM, ih1, ih2, ih3, Nat.mul_zero])

private theorem liftC_noStbl_queries_inr_inr_eq {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (wt : (withOpQ I Emb tbl (noStbl (T' := T') I)).Tag → ℕ)
    (hw : ∀ o h, wt (.inl ⟨o, h⟩) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      (liftC I Emb tbl (noStbl (T' := T') I) c).queries wt (fun _ => 0) =
        c.queries (fun g => wt (.inr (.inr g))) (fun _ => 0) := by
  intro Γ t c
  induction c with
  | ret e => exact liftE_queries_inr_eq_zero I Emb tbl wt hw e
  | bind _ _ ihc ihk => simp only [liftC, Comp.queries, ihc, ihk]
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd =>
      dsimp only [liftC]
      by_cases hq : qFree tbl b = true
      · simp only [hq, ↓reduceIte, Comp.queries, ihc, ihd]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1, comp_queries_renameM,
          liftE_queries_inr_eq_zero I Emb tbl wt hw b, ihc, ihd]; omega
  | caseSum b _ _ ihc ihd =>
      dsimp only [liftC]
      by_cases hq : qFree tbl b = true
      · simp only [hq, ↓reduceIte, Comp.queries, ihc, ihd]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, comp_queries_renameM,
          liftE_queries_inr_eq_zero I Emb tbl wt hw b, ihc, ihd]; omega
  | sample s e =>
      have hs : ¬((noStbl I (T' := T') s).isSome = true) := Bool.noConfusion
      dsimp only [liftC]
      rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.queries]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries,
          liftE_queries_inr_eq_zero I Emb tbl wt hw e]
  | query _ e =>
      dsimp only [liftC]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.queries]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries,
          liftE_queries_inr_eq_zero I Emb tbl wt hw e]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      dsimp only [liftC]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.queries, ih]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, comp_queries_renameM,
          liftE_queries_inr_eq_zero I Emb tbl wt hw e, ih]; omega
  | consumeFirstM _ l _ mk ihp =>
      dsimp only [liftC]
      by_cases hq : (qFree tbl l && qFree tbl mk) = true
      · simp only [hq, ↓reduceIte, Comp.queries, ihp]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, comp_queries_renameM,
          liftE_queries_inr_eq_zero I Emb tbl wt hw, ihp, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
  | foldM _ l z _ ihf =>
      dsimp only [liftC]
      by_cases hq : (qFree tbl l && qFree tbl z) = true
      · simp only [hq, ↓reduceIte, Comp.queries, ihf]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1, comp_queries_renameM,
          liftE_queries_inr_eq_zero I Emb tbl wt hw, ihf]; omega

/-- Additive (`max`-free!) op-weight sum on `Expr`, avoiding `2^k` `omega` branch splits. -/
private def exprOpCount {S : Sig} {O : Ops S} (opW : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => exprOpCount opW a + opW o
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpCount opW a
  | _, _, .letE a b | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b | _, _, .take a b
  | _, _, .appendL _ a b | _, _, .tget a b => exprOpCount opW a + exprOpCount opW b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    exprOpCount opW c + exprOpCount opW a + exprOpCount opW b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    exprOpCount opW l + K * exprOpCount opW p
  | _, _, .foldrB K l z f =>
    exprOpCount opW l + exprOpCount opW z + K * exprOpCount opW f

/-- Additive (`max`-free!) op-weight sum on `Comp`, avoiding `2^k` `omega` branch splits. -/
private def compOpCount {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opW : O.Op → ℕ) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpCount opW e
  | _, _, .bind c k => compOpCount opW c + compOpCount opW k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    exprOpCount opW b + compOpCount opW c + compOpCount opW d
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body | _, _, .mapM n e body =>
    exprOpCount opW e + n * compOpCount opW body
  | _, _, .consumeFirstM K l p mk =>
    exprOpCount opW l + K * exprOpCount opW mk + K * compOpCount opW p
  | _, _, .foldM K l z f =>
    exprOpCount opW l + exprOpCount opW z + K * compOpCount opW f

private theorem exprOpCount_renameM {S : Sig} {O : Ops S} (opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      exprOpCount opW (e.renameM ξ) = exprOpCount opW e := by
  intro Γ Δ t ξ e
  induction e generalizing Δ <;> simp only [Expr.renameM, exprOpCount, *]

private theorem compOpCount_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opW : O.Op → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compOpCount opW (c.renameM ξ) = compOpCount opW c := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, compOpCount, exprOpCount_renameM, *]

private theorem compOpCount_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opW : O.Op → ℕ) (f : SampFn I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compOpCount opW (reSampC f c) = compOpCount opW c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by
      simp only [reSampC, compOpCount, compOpCount_reSampC opW f c, compOpCount_reSampC opW f k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [reSampC, compOpCount, compOpCount_reSampC opW f c, compOpCount_reSampC opW f d]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [reSampC, compOpCount, compOpCount_reSampC opW f b]

private theorem liftE_queries_inl_le {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (opW : O.Op → ℕ)
    (wt : (withOpQ I Emb tbl (noStbl (T' := T') I)).Tag → ℕ)
    (hw : ∀ o (h : (tbl o).isSome = true), wt (.inl ⟨o, h⟩) ≤ opW o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      (liftE I Emb tbl (noStbl (T' := T') I) e).queries wt (fun _ => 0) ≤ exprOpCount opW e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact Nat.zero_le _
  | op o _ iha =>
      dsimp only [liftE, exprOpCount]
      split_ifs with h
      · have hwt := hw o h
        simp only [Comp.queries]; omega
      · exact guardQ_queries_le tbl wt _ _ _ _ (by simp only [Comp.queries]; omega)
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      dsimp only [liftE, exprOpCount]
      exact guardQ_queries_le tbl wt _ _ _ _ (by simp only [Comp.queries]; omega)
  | letE _ _ ih1 ih2 =>
      dsimp only [liftE, exprOpCount]
      exact guardQ_queries_le tbl wt _ _ _ _ (by simp only [Comp.queries]; omega)
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 =>
      dsimp only [liftE, exprOpCount]
      exact guardQ_queries_le tbl wt _ _ _ _
        (by simp only [Comp.queries, Comp.wk1, comp_queries_renameM]; omega)
  | ite _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftE, exprOpCount]
      exact guardQ_queries_le tbl wt _ _ _ _
        (by simp only [Comp.queries, Comp.wk1, comp_queries_renameM]; omega)
  | caseOpt _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftE, exprOpCount]
      exact guardQ_queries_le tbl wt _ _ _ _
        (by simp only [Comp.queries, Comp.wk1, comp_queries_renameM]; omega)
  | caseSum _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftE, exprOpCount]
      exact guardQ_queries_le tbl wt _ _ _ _
        (by simp only [Comp.queries, comp_queries_renameM]; omega)
  | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftE, exprOpCount]
      exact guardQ_queries_le tbl wt _ _ _ _
        (by simp only [Comp.queries, Comp.wk1, Comp.wk2, comp_queries_renameM]; omega)
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
      exact guardQ_queries_le tbl wt _ _ _ _
        (by simp only [Comp.queries, comp_queries_renameM]
            exact Nat.add_le_add ih1 (Nat.mul_le_mul_left K ih2))
  | foldrB K _ _ _ ih1 ih2 ih3 =>
      dsimp only [liftE, exprOpCount]
      exact guardQ_queries_le tbl wt _ _ _ _
        (by simp only [Comp.queries, comp_queries_renameM, Nat.mul_zero, Nat.zero_add]
            have h3 := Nat.mul_le_mul_left K ih3
            omega)

private theorem liftC_noStbl_queries_inl_le {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (opW : O.Op → ℕ)
    (wt : (withOpQ I Emb tbl (noStbl (T' := T') I)).Tag → ℕ)
    (hw : ∀ o (h : (tbl o).isSome = true), wt (.inl ⟨o, h⟩) ≤ opW o)
    (hg : ∀ g, wt (.inr (.inr g)) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      (liftC I Emb tbl (noStbl (T' := T') I) c).queries wt (fun _ => 0) ≤ compOpCount opW c := by
  intro Γ t c
  induction c with
  | ret e => exact liftE_queries_inl_le I Emb tbl opW wt hw e
  | bind _ _ ihc ihk =>
      dsimp only [liftC, compOpCount]; simp only [Comp.queries]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd =>
      have hb := liftE_queries_inl_le I Emb tbl opW wt hw b
      dsimp only [liftC, compOpCount]
      by_cases hq : qFree tbl b = true
      · simp only [hq, ↓reduceIte, Comp.queries]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1, comp_queries_renameM]
        omega
  | caseSum b _ _ ihc ihd =>
      have hb := liftE_queries_inl_le I Emb tbl opW wt hw b
      dsimp only [liftC, compOpCount]
      by_cases hq : qFree tbl b = true
      · simp only [hq, ↓reduceIte, Comp.queries]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, comp_queries_renameM]; omega
  | sample s e =>
      have he := liftE_queries_inl_le I Emb tbl opW wt hw e
      have hs : ¬((noStbl I (T' := T') s).isSome = true) := Bool.noConfusion
      dsimp only [liftC, compOpCount]
      rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.queries]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries]; omega
  | query g e =>
      have he := liftE_queries_inl_le I Emb tbl opW wt hw e
      dsimp only [liftC, compOpCount]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.queries, hg g]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, hg g]; omega
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
      have he := liftE_queries_inl_le I Emb tbl opW wt hw e
      dsimp only [liftC, compOpCount]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.queries]
        exact le_trans (Nat.mul_le_mul_left n ih) (Nat.le_add_left _ _)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, comp_queries_renameM]
        exact Nat.add_le_add he (Nat.mul_le_mul_left n ih)
  | consumeFirstM K l _ mk ihp =>
      have hl := liftE_queries_inl_le I Emb tbl opW wt hw l
      have hmk := liftE_queries_inl_le I Emb tbl opW wt hw mk
      dsimp only [liftC, compOpCount]
      by_cases hq : (qFree tbl l && qFree tbl mk) = true
      · simp only [hq, ↓reduceIte, Comp.queries]
        exact le_trans (Nat.mul_le_mul_left K ihp) (Nat.le_add_left _ _)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, comp_queries_renameM,
          Nat.add_zero, Nat.zero_add]
        have h1 := Nat.mul_le_mul_left K hmk
        have h2 := Nat.mul_le_mul_left K ihp
        omega
  | foldM K l z _ ihf =>
      have hl := liftE_queries_inl_le I Emb tbl opW wt hw l
      have hz := liftE_queries_inl_le I Emb tbl opW wt hw z
      dsimp only [liftC, compOpCount]
      by_cases hq : (qFree tbl l && qFree tbl z) = true
      · simp only [hq, ↓reduceIte, Comp.queries]
        exact le_trans (Nat.mul_le_mul_left K ihf) (Nat.le_add_left _ _)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1, comp_queries_renameM]
        have h1 := Nat.mul_le_mul_left K ihf
        omega

private def srcCompOpB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opQ : O.Op → ℕ) (sQ : I.smp.Samp → ℕ) (qQ : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprOpCount opQ e
  | _, _, .sample s e => exprOpCount opQ e + sQ s
  | _, _, .query g e => exprOpCount opQ e + qQ g
  | _, _, .bind c k => srcCompOpB opQ sQ qQ c + srcCompOpB opQ sQ qQ k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    exprOpCount opQ b + srcCompOpB opQ sQ qQ c + srcCompOpB opQ sQ qQ d
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body | _, _, .mapM n e body =>
    exprOpCount opQ e + n * srcCompOpB opQ sQ qQ body
  | _, _, .consumeFirstM K l p mk =>
    exprOpCount opQ l + K * exprOpCount opQ mk + K * srcCompOpB opQ sQ qQ p
  | _, _, .foldM K l z f =>
    exprOpCount opQ l + exprOpCount opQ z + K * srcCompOpB opQ sQ qQ f

private theorem exprOpCount_compilePureExpr_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW : O₂.Op → ℕ) (opQ : O₁.Op → ℕ)
    (hop : ∀ o, exprOpCount opW (M.opMacro o) ≤ opQ o) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t),
      exprOpCount opW (compilePureExpr M e) ≤ exprOpCount opQ e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact le_rfl
  | op o _ iha =>
      dsimp only [compilePureExpr, exprOpCount, Expr.wkTop1]
      rw [exprOpCount_renameM]
      exact Nat.add_le_add iha (hop o)
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | letE _ _ ih1 ih2 | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2
  | and _ _ ih1 ih2 | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2
  | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
      dsimp only [compilePureExpr, exprOpCount]; omega
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3
  | tset _ _ _ ih1 ih2 ih3 =>
      dsimp only [compilePureExpr, exprOpCount]; omega
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
      dsimp only [compilePureExpr, exprOpCount]
      exact Nat.add_le_add ih1 (Nat.mul_le_mul_left K ih2)
  | foldrB K _ _ _ ih1 ih2 ih3 =>
      dsimp only [compilePureExpr, exprOpCount]
      exact Nat.add_le_add (Nat.add_le_add ih1 ih2) (Nat.mul_le_mul_left K ih3)

private theorem compOpCount_compilePureComp_le {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) (opW : O₂.Op → ℕ)
    (opQ : O₁.Op → ℕ) (sQ : I₁.smp.Samp → ℕ) (qQ : I₁.Tag → ℕ)
    (hop : ∀ o, exprOpCount opW (M.opMacro o) ≤ opQ o)
    (hsmp : ∀ s, compOpCount opW (M.sampMacro s) ≤ sQ s)
    (hqry : ∀ g, compOpCount opW (M.queryMacro g) ≤ qQ g) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      compOpCount opW (compilePureComp M c) ≤ srcCompOpB opQ sQ qQ c := by
  intro Γ t c
  induction c with
  | ret e => exact exprOpCount_compilePureExpr_le M opW opQ hop e
  | sample s e =>
      dsimp only [compilePureComp, compOpCount, srcCompOpB, compWkTop1]
      rw [compOpCount_renameM]
      exact Nat.add_le_add (exprOpCount_compilePureExpr_le M opW opQ hop e) (hsmp s)
  | query g e =>
      dsimp only [compilePureComp, compOpCount, srcCompOpB, compWkTop1]
      rw [compOpCount_renameM]
      exact Nat.add_le_add (exprOpCount_compilePureExpr_le M opW opQ hop e) (hqry g)
  | bind _ _ ihc ihk =>
      dsimp only [compilePureComp, compOpCount, srcCompOpB]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have hb := exprOpCount_compilePureExpr_le M opW opQ hop b
      dsimp only [compilePureComp, compOpCount, srcCompOpB]; omega
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
      have he := exprOpCount_compilePureExpr_le M opW opQ hop e
      dsimp only [compilePureComp, compOpCount, srcCompOpB]
      exact Nat.add_le_add he (Nat.mul_le_mul_left n ih)
  | consumeFirstM K l _ mk ihp =>
      have hl := exprOpCount_compilePureExpr_le M opW opQ hop l
      have hmk := exprOpCount_compilePureExpr_le M opW opQ hop mk
      dsimp only [compilePureComp, compOpCount, srcCompOpB]
      exact Nat.add_le_add (Nat.add_le_add hl (Nat.mul_le_mul_left K hmk))
        (Nat.mul_le_mul_left K ihp)
  | foldM K l z _ ihf =>
      have hl := exprOpCount_compilePureExpr_le M opW opQ hop l
      have hz := exprOpCount_compilePureExpr_le M opW opQ hop z
      dsimp only [compilePureComp, compOpCount, srcCompOpB]
      exact Nat.add_le_add (Nat.add_le_add hl hz) (Nat.mul_le_mul_left K ihf)

private def srcGameQ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret _ | _, _, .sample _ _ => 0
  | _, _, .query _ _ => 1
  | _, _, .bind c k => srcGameQ c + srcGameQ k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => max (srcGameQ c) (srcGameQ d)
  | _, _, .iter n _ body | _, _, .findM n _ body | _, _, .anyM n _ body | _, _, .mapM n _ body
  | _, _, .consumeFirstM n _ body _ | _, _, .foldM n _ _ body => n * srcGameQ body

private theorem compilePureComp_queries_le_srcGameQ {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (hsmp : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0)
    (hqry : ∀ g, (M.queryMacro g).queries (fun _ => 1) (fun _ => 0) ≤ 1) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      (compilePureComp M c).queries (fun _ => 1) (fun _ => 0) ≤ srcGameQ c := by
  intro Γ t c
  induction c with
  | ret _ => exact le_rfl
  | sample s _ =>
      dsimp only [compilePureComp, srcGameQ, compWkTop1, Comp.queries]
      rw [comp_queries_renameM, hsmp s]
  | query g _ =>
      dsimp only [compilePureComp, srcGameQ, compWkTop1, Comp.queries]
      rw [comp_queries_renameM, Nat.zero_add]
      exact hqry g
  | bind _ _ ihc ihk =>
      dsimp only [compilePureComp, srcGameQ, Comp.queries]; omega
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      dsimp only [compilePureComp, srcGameQ, Comp.queries]; omega
  | iter n _ _ ih | findM n _ _ ih | anyM n _ _ ih | mapM n _ _ ih
  | consumeFirstM n _ _ _ ih | foldM n _ _ _ ih =>
      dsimp only [compilePureComp, srcGameQ, Comp.queries]
      exact Nat.mul_le_mul_left n ih

private def nonPureFsOpW (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :
    (atomicFsOps ℓ Pt C encT).Op → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem fsTblAdv_le_nonPureFsOpW (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) {ιW : Type} (W : OracleSpec ιW)
    (o : (atomicFsOps ℓ Pt C encT).Op) (h : (fsTblAdv ℓ Pt C encT W o).isSome = true) :
    1 ≤ nonPureFsOpW ℓ Pt C encT o := by
  cases o with
  | inl _ => exact Bool.noConfusion h
  | inr _ => exact le_rfl

private def swOpQB :
    (CryptoGames.OTCCA.Costed.OtccaOp ⊕
      (CryptoGames.OTCCA.Costed.OtccaOp ⊕ CryptoGames.AEAD.Costed.WireOp)) → ℕ
  | .inl .enc | .inl .dec | .inr (.inl .enc) | .inr (.inl .dec) => 4
  | .inl .eqAD | .inr (.inl .eqAD) => 2
  | .inr (.inr .hdrOf) => 1
  | _ => 0

private def slotSwSampQB : (Unit ⊕ UniformSamplerTag Bool) → ℕ
  | .inl () => 2
  | .inr _ => 0

private theorem swOpMacro_exprOpCount_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ o, exprOpCount (nonPureFsOpW ℓ Pt C encT) (swOpMacro (Pt := Pt) C ℓ encT idOf o) ≤ swOpQB o := by
  have haK_e : exprOpCount (nonPureFsOpW ℓ Pt C encT) (aeadKEncExpr ℓ Pt C encT idOf) ≤ 3 := by
    simp only [aeadKEncExpr, pkLitExpr, idKeyLitExpr, saltOfSlotAdExpr,
      opSym, opPure, opPtEncPk, exprOpCount, nonPureFsOpW]; omega
  have haK_d : exprOpCount (nonPureFsOpW ℓ Pt C encT) (aeadKDecExpr ℓ Pt C encT idOf) ≤ 3 := by
    simp only [aeadKDecExpr, eqWireSignalHdrExpr, lHeaderExpr, pkLitExpr, idKeyLitExpr,
      optBytesEqExpr, opSym, opPure, opPtEncPk, exprOpCount_renameM, exprOpCount, nonPureFsOpW]
    omega
  have haR_e : exprOpCount (nonPureFsOpW ℓ Pt C encT) (aeadREncExpr ℓ Pt C encT idOf) ≤ 4 := by
    simp only [aeadREncExpr, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      exprOpCount_renameM, exprOpCount, nonPureFsOpW]; omega
  have haR_d : exprOpCount (nonPureFsOpW ℓ Pt C encT) (aeadRDecExpr ℓ Pt C encT idOf) ≤ 4 := by
    simp only [aeadRDecExpr, saltOfSlotAdExpr, exprWkTop1, opSym, opPure,
      exprOpCount_renameM, exprOpCount, nonPureFsOpW]; omega
  intro o
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  · dsimp only [swOpMacro, swOpQB]; exact haK_e.trans (by decide)
  · dsimp only [swOpMacro, swOpQB]; exact haK_d.trans (by decide)
  · dsimp only [swOpMacro, swOpQB, saltOfSlotAdExpr, exprOpCount]; exact le_rfl
  · dsimp only [swOpMacro, swOpQB]
    simp only [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr,
      opPure, opPtEncPk, exprOpCount_renameM, exprOpCount, nonPureFsOpW]; omega
  · dsimp only [swOpMacro, swOpQB, eqPlainExpr, opPure, exprOpCount, nonPureFsOpW]; exact le_rfl
  · dsimp only [swOpMacro, swOpQB, eqWireSaltCtExpr, opPure, exprOpCount, nonPureFsOpW]; exact le_rfl
  · dsimp only [swOpMacro, swOpQB, eqSaltExpr, opPure, exprOpCount, nonPureFsOpW]; exact le_rfl
  · exact haR_e
  · exact haR_d
  · dsimp only [swOpMacro, swOpQB, saltOfSlotAdExpr, exprOpCount]; exact le_rfl
  · dsimp only [swOpMacro, swOpQB]
    simp only [eqSlotAdExpr, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr,
      opPure, opPtEncPk, exprOpCount_renameM, exprOpCount, nonPureFsOpW]; omega
  · dsimp only [swOpMacro, swOpQB, eqPlainExpr, opPure, exprOpCount, nonPureFsOpW]; exact le_rfl
  · dsimp only [swOpMacro, swOpQB, eqWireSaltCtExpr, opPure, exprOpCount, nonPureFsOpW]; exact le_rfl
  · dsimp only [swOpMacro, swOpQB, eqSaltExpr, opPure, exprOpCount, nonPureFsOpW]; exact le_rfl
  · dsimp only [swOpMacro, swOpQB, lIdsExpr, opPure, exprOpCount, nonPureFsOpW]; omega
  · dsimp only [swOpMacro, swOpQB, lHeaderExpr, pkLitExpr, opPtEncPk, opPure, exprOpCount,
      nonPureFsOpW]; omega
  · dsimp only [swOpMacro, swOpQB]
    simp only [eqWireSignalHdrExpr, optBytesEqExpr, opPure, exprOpCount_renameM, exprOpCount,
      nonPureFsOpW]; omega
  · dsimp only [swOpMacro, swOpQB, fitPlainExpr, opPure, exprOpCount, nonPureFsOpW]; exact le_rfl

private theorem slotSwSampMacro_compOpCount_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ s : (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp,
      compOpCount (nonPureFsOpW ℓ Pt C encT)
        ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) ≤ slotSwSampQB s
  | .inl () => by
      dsimp only [slotSwMacroBundle, slotSwSampQB, sampleIdealComp, sampleIdealBlocksC,
        sampleU64Comp, exprWkTop1, Expr.wkTop1]
      simp only [compOpCount, exprOpCount, Expr.renameM, lHeaderExpr, saltOfSlotAdExpr, pkLitExpr,
        signalEncodeSerOnlyExpr, idKeyLitExpr, opPure, opPtEncPk, opSym, nonPureFsOpW,
        Nat.add_zero, Nat.mul_zero]
      omega
  | .inr .bool | .inr (.index _) | .inr (.base true) | .inr (.base false) => le_rfl

private theorem slotSwSampMacro_queries_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ s : (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp,
      ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).queries
        (fun _ => 1) (fun _ => 0) = 0
  | .inl () => by
      dsimp only [slotSwMacroBundle, sampleIdealComp, sampleU64Comp, Comp.queries]
      simp only [Nat.mul_zero, Nat.add_zero]
  | .inr .bool | .inr (.index _) | .inr (.base true) | .inr (.base false) => rfl

private theorem slotSwQueryMacro_compOpCount_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (g : (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).Tag) :
    compOpCount (nonPureFsOpW ℓ Pt C encT)
      ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g) ≤ 0 := by
  cases g <;> rfl

private theorem slotSwQueryMacro_queries_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (g : (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).Tag) :
    ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g).queries
      (fun _ => 1) (fun _ => 0) ≤ 1 := by
  cases g <;> exact le_rfl

private theorem inlR_renameM_local {S₀ : Sig} {O : Ops S₀} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    (I' : Iface S₀ T₁) (Rt : RestQ S₀ T₁) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t),
      Comp.inlR I' Rt (c.renameM ξ) = (Comp.inlR I' Rt c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 ξ) (ih2 (liftRen ξ))
  | ite b _ _ ih1 ih2 => exact congrArg₂ (Comp.ite (b.renameM ξ)) (ih1 ξ) (ih2 ξ)
  | caseOpt e _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt (e.renameM ξ)) (ih1 ξ) (ih2 (liftRen ξ))
  | caseSum e _ _ ih1 ih2 =>
      exact congrArg₂ (Comp.caseSum (e.renameM ξ)) (ih1 (liftRen ξ)) (ih2 (liftRen ξ))
  | iter n e _ ih => exact congrArg (Comp.iter n (e.renameM ξ)) (ih (liftRen ξ))
  | findM K l _ ih => exact congrArg (Comp.findM K (l.renameM ξ)) (ih (liftRen ξ))
  | anyM K l _ ih => exact congrArg (Comp.anyM K (l.renameM ξ)) (ih (liftRen ξ))
  | mapM K l _ ih => exact congrArg (Comp.mapM K (l.renameM ξ)) (ih (liftRen ξ))
  | consumeFirstM K l _ mk ih =>
      exact congrArg (fun p' => Comp.consumeFirstM K (l.renameM ξ) p' (mk.renameM (liftRen ξ)))
        (ih (liftRen ξ))
  | foldM K l z _ ih =>
      exact congrArg (Comp.foldM K (l.renameM ξ) (z.renameM ξ)) (ih (liftRen (liftRen ξ)))

private theorem valFitsW_idsT_local {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] (hw64 : 64 ≤ w)
    (ids : IdentityKey × IdentityKey) : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) ids :=
  ⟨valFitsW_idKey hw64 ids.1, valFitsW_idKey hw64 ids.2⟩

private theorem exactX_bind_ret_zero_le {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O)
    (EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I)
    {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ t) (k : Comp O I (t :: Γ) u) (ρ : Env Γ)
    (he : exprExtra E e ρ = 0) :
    exactX A E EC (.bind (.ret e) k) ρ ≤ exactX A E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX, wireEval]
  rw [he, Nat.zero_add]
  apply Computational.Proofs.WordRAM.Session.ElimDynTransferBase.nat_sSup_le
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_gsupp_pure hx]

private def dynInitWrap {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp (atomicFsOps ℓ Pt C encT) I [.unit, IdsT ℓ Pt] (.prod .unit σ₀)) :
    Comp (atomicFsOps ℓ Pt C encT) I [dynInTy .unit] (.prod .unit (.prod σ₀ (IdsT ℓ Pt))) :=
  .bind (.ret (.fst .v0))
    (.bind (.ret (.snd .v1))
      (.bind (cI.renameM ren2)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))

private def dynHandleWrap {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp (atomicFsOps ℓ Pt C encT) I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀)) :
    Comp (atomicFsOps ℓ Pt C encT) I [.prod σ₀ (IdsT ℓ Pt), Q]
      (.prod R (.prod σ₀ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0))
    (.bind (.ret .v2)
      (.bind (.ret (.fst .v2))
        (.bind (cH.renameM ren3)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))

private def dynFinishWrap {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp (atomicFsOps ℓ Pt C encT) I [σ₀, aOut, IdsT ℓ Pt] out) :
    Comp (atomicFsOps ℓ Pt C encT) I [.prod σ₀ (IdsT ℓ Pt), aOut] out :=
  .bind (.ret (.snd .v0))
    (.bind (.ret .v2)
      (.bind (.ret (.fst .v2))
        (cF.renameM ren3)))

private theorem fsLiftRest1_elimDynRed_init {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (R0 : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R0))).init =
    dynInitWrap (Comp.inlR _ _ (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) R0.init)))) := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed, reSampR, dynInitWrap, liftC,
    liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2]
  simp only [Bool.and_self, ↓reduceIte, Comp.inlR]
  rw [liftC_renameM _ _ _ _ fsTbl_postE_renameM, inlR_renameM_local]

private theorem fsLiftRest1_elimDynRed_handle {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (R0 : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R0))).handle =
    dynHandleWrap (Comp.inlR _ _ (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) R0.handle)))) := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed, reSampR, dynHandleWrap, liftC,
    liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [Bool.and_self, ↓reduceIte, Comp.inlR]
  rw [liftC_renameM _ _ _ _ fsTbl_postE_renameM, inlR_renameM_local]

private theorem fsLiftRest1_elimDynRed_finish {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (R0 : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R0))).finish =
    dynFinishWrap (Comp.inlR _ _ (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) R0.finish)))) := by
  dsimp only [fsLiftRest1, liftRestRed, liftRed, inlRed, elimDynRed, reSampR, dynFinishWrap, liftC,
    liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2]
  simp only [↓reduceIte, Comp.inlR]
  rw [liftC_renameM _ _ _ _ fsTbl_postE_renameM, inlR_renameM_local]

private theorem cost_dynInitWrap_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp (atomicFsOps ℓ Pt C encT) I [.unit, IdsT ℓ Pt] (.prod .unit σ₀)) :
    (dynInitWrap cI).cost ≤ cI.cost + 20 := by
  dsimp only [dynInitWrap, Expr.v0, Expr.v1, Expr.v2, Comp.cost, Expr.cost]
  rw [Comp.renameM_cost]; omega

private theorem cost_dynHandleWrap_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp (atomicFsOps ℓ Pt C encT) I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀)) :
    (dynHandleWrap cH).cost ≤ cH.cost + 20 := by
  dsimp only [dynHandleWrap, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Comp.cost, Expr.cost]
  rw [Comp.renameM_cost]; omega

private theorem cost_dynFinishWrap_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp (atomicFsOps ℓ Pt C encT) I [σ₀, aOut, IdsT ℓ Pt] out) :
    (dynFinishWrap cF).cost ≤ cF.cost + 20 := by
  dsimp only [dynFinishWrap, Expr.v0, Expr.v1, Expr.v2, Comp.cost, Expr.cost]
  rw [Comp.renameM_cost]; omega

private theorem compNodes_dynInitWrap_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp (atomicFsOps ℓ Pt C encT) I [.unit, IdsT ℓ Pt] (.prod .unit σ₀)) :
    compNodes (dynInitWrap cI) ≤ compNodes cI + 30 := by
  dsimp only [dynInitWrap, Expr.v0, Expr.v1, Expr.v2, compNodes, exprNodes]
  rw [compNodes_renameM]; omega

private theorem compNodes_dynHandleWrap_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp (atomicFsOps ℓ Pt C encT) I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀)) :
    compNodes (dynHandleWrap cH) ≤ compNodes cH + 30 := by
  dsimp only [dynHandleWrap, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compNodes, exprNodes]
  rw [compNodes_renameM]; omega

private theorem compNodes_dynFinishWrap_le {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp (atomicFsOps ℓ Pt C encT) I [σ₀, aOut, IdsT ℓ Pt] out) :
    compNodes (dynFinishWrap cF) ≤ compNodes cF + 30 := by
  dsimp only [dynFinishWrap, Expr.v0, Expr.v1, Expr.v2, compNodes, exprNodes]
  rw [compNodes_renameM]; omega

private theorem queries_dynInitWrap {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {σ₀ : Ty (atomicSig ℓ Pt)}
    (wt : I.Tag → ℕ)
    (cI : Comp (atomicFsOps ℓ Pt C encT) I [.unit, IdsT ℓ Pt] (.prod .unit σ₀)) :
    (dynInitWrap cI).queries wt (fun _ => 0) = cI.queries wt (fun _ => 0) := by
  dsimp only [dynInitWrap, Comp.queries]
  rw [comp_queries_renameM]; omega

private theorem queries_dynHandleWrap {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (wt : I.Tag → ℕ)
    (cH : Comp (atomicFsOps ℓ Pt C encT) I [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀)) :
    (dynHandleWrap cH).queries wt (fun _ => 0) = cH.queries wt (fun _ => 0) := by
  dsimp only [dynHandleWrap, Comp.queries]
  rw [comp_queries_renameM]; omega

private theorem queries_dynFinishWrap {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {σ₀ aOut out : Ty (atomicSig ℓ Pt)} (wt : I.Tag → ℕ)
    (cF : Comp (atomicFsOps ℓ Pt C encT) I [σ₀, aOut, IdsT ℓ Pt] out) :
    (dynFinishWrap cF).queries wt (fun _ => 0) = cF.queries wt (fun _ => 0) := by
  dsimp only [dynFinishWrap, Comp.queries]
  rw [comp_queries_renameM]; omega

private theorem liftC_reSampC_inst_cost {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c₁ = c₂) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c₁))).cost =
    (liftC (slotOtccaTargetIface ℓ Pt) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _) c₂).cost := by
  dsimp only [slotOtccaTargetIfaceR]
  rw [← reSampC_instDynComp, hc]
  exact liftC_reSampC_cost (I := slotOtccaTargetIface ℓ Pt) (f := fsSampFn ℓ Pt w hw0)
    (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) c₂

private theorem liftC_reSampC_inst_cost_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c₁ = c₂) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c₁))).cost ≤
    20 * c₂.cost + 20 := by
  rw [liftC_reSampC_inst_cost hw0 C encT idA idB c₁ c₂ hc]
  exact (Computational.Proofs.ReductionDsl.OpQuery.liftC_cost_le'
    (I := slotOtccaTargetIface ℓ Pt) (E := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
    (tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (stbl := noStbl _)
    (atomicFsOps_cost_pos C encT) (fsTblAdv_postLe C encT (SlotG Pt ℓ)) c₂).2.trans
    (Nat.le_add_right _ 20)

private theorem queries_fsLiftRest1_elimDynRed_init {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (wt : (slotPadI ℓ Pt C encT w hw0).Tag → ℕ)
    (R0 : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R0))).init.queries
      wt (fun _ => 0) =
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) R0.init))).queries
      (fun g => wt (.inl g)) (fun _ => 0) :=
  ((congrArg (fun c : Comp _ (slotPadI ℓ Pt C encT w hw0) [dynInTy .unit] _ =>
      c.queries wt (fun _ => 0))
    (fsLiftRest1_elimDynRed_init hw0 C encT R0)).trans
    (queries_dynInitWrap (I := slotPadI ℓ Pt C encT w hw0) wt _)).trans
    (Comp.inlR_queries _ _ _)

private theorem queries_fsLiftRest1_elimDynRed_handle {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (wt : (slotPadI ℓ Pt C encT w hw0).Tag → ℕ)
    (R0 : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R0))).handle.queries
      wt (fun _ => 0) =
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) R0.handle))).queries
      (fun g => wt (.inl g)) (fun _ => 0) :=
  ((congrArg (fun c : Comp _ (slotPadI ℓ Pt C encT w hw0)
        [.prod R0.σ (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q] _ =>
      c.queries wt (fun _ => 0))
    (fsLiftRest1_elimDynRed_handle hw0 C encT R0)).trans
    (queries_dynHandleWrap (I := slotPadI ℓ Pt C encT w hw0) wt _)).trans
    (Comp.inlR_queries _ _ _)

private theorem queries_fsLiftRest1_elimDynRed_finish {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (wt : (slotPadI ℓ Pt C encT w hw0).Tag → ℕ)
    (R0 : CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool) :
    (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R0))).finish.queries
      wt (fun _ => 0) =
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) R0.finish))).queries
      (fun g => wt (.inl g)) (fun _ => 0) :=
  ((congrArg (fun c : Comp _ (slotPadI ℓ Pt C encT w hw0)
        [.prod R0.σ (IdsT ℓ Pt), .bool] _ =>
      c.queries wt (fun _ => 0))
    (fsLiftRest1_elimDynRed_finish hw0 C encT R0)).trans
    (queries_dynFinishWrap (I := slotPadI ℓ Pt C encT w hw0) wt _)).trans
    (Comp.inlR_queries _ _ _)

private theorem rDyn_queries_core_inl_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (id0 : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (wt : (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)).Tag → ℕ)
    (hwt_inl : ∀ x, wt (.inl x) = 1) (hwt_inr : ∀ g, wt (.inr (.inr g)) = 0)
    (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c₁ = c₂) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c₁))).queries
      wt (fun _ => 0) ≤
    compOpCount (nonPureFsOpW ℓ Pt C encT) c₂ := by
  have hTblPure : ∀ p : AtomicPureOp,
      qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        ((pureOpLiftFs ℓ Pt C encT).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true :=
    fun _ => rfl
  have hwPrim : ∀ o (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome = true),
      wt (.inl ⟨o, h⟩) ≤ nonPureFsOpW ℓ Pt C encT o := by
    intro o h; rw [hwt_inl]
    exact fsTblAdv_le_nonPureFsOpW ℓ Pt C encT (SlotG Pt ℓ) o h
  rw [liftC_elimDynComp_queries_eq (pureOpLiftFs ℓ Pt C encT) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (noStbl _) hTblPure id0 id0 _ _ (reSampC (fsSampFn ℓ Pt w hw0) c₁)]
  dsimp only [slotOtccaTargetIfaceR] at wt hwt_inl hwt_inr hwPrim ⊢
  rw [← reSampC_instDynComp, hc]
  exact (liftC_noStbl_queries_inl_le _
    (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
    (nonPureFsOpW ℓ Pt C encT) wt hwPrim hwt_inr _).trans_eq
    (compOpCount_reSampC _ _ _)

private theorem rDyn_queries_core_game_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (id0 : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (wt : (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)).Tag → ℕ)
    (hwt_inl : ∀ x, wt (.inl x) = 0) (hwt_game : ∀ g, wt (.inr (.inr g)) = 1)
    (c₁ : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (c₂ : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hc : instDynComp (pureOpLiftFs ℓ Pt C encT) id0 id0 c₁ = c₂) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c₁))).queries
      wt (fun _ => 0) =
    c₂.queries (fun _ => 1) (fun _ => 0) := by
  have hTblPure : ∀ p : AtomicPureOp,
      qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        ((pureOpLiftFs ℓ Pt C encT).mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true :=
    fun _ => rfl
  rw [liftC_elimDynComp_queries_eq (pureOpLiftFs ℓ Pt C encT) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (noStbl _) hTblPure id0 id0 _ _ (reSampC (fsSampFn ℓ Pt w hw0) c₁)]
  dsimp only [slotOtccaTargetIfaceR] at wt hwt_inl hwt_game ⊢
  rw [← reSampC_instDynComp, hc,
    liftC_noStbl_queries_inr_inr_eq _
      (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) wt (fun o h => hwt_inl ⟨o, h⟩)]
  have hfg : (fun g => wt (.inr (.inr g))) = (fun _ => 1) := funext hwt_game
  rw [hfg]
  exact queries_reSampC (f := fsSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c₂

private theorem exactX_dynInitWrap_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [.unit, IdsT ℓ Pt] (.prod .unit σ₀))
    (idA idB : IdentityKey) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red) (dynInitWrap cI) (.cons ((idA, idB), ()) .nil) ≤
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red) cI (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) := by
  dsimp only [dynInitWrap]
  refine (exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
    ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans ?_)
  dsimp only [exactX]
  rw [exactX_renameM_eq _ _ _ _ _ (ρ₁ := appendEnv (.cons () .nil) (.cons (idA, idB) .nil))
    (fun _ k => by
      cases k with
      | zero => rfl
      | succ k => cases k with | zero => rfl | succ a => exact nomatch a)]
  refine (Nat.add_le_add_left (m := 0) ?_ _).trans (Nat.add_zero _).le
  apply Computational.Proofs.WordRAM.Session.ElimDynTransferBase.nat_sSup_le
  rintro _ ⟨_, _, rfl⟩
  exact le_rfl

private theorem exactX_dynHandleWrap_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (st : σ₀.denote) (qv : Q.denote) (idA idB : IdentityKey) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red) (dynHandleWrap cH) (.cons (st, (idA, idB)) (.cons qv .nil)) ≤
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red) cH
      (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil)) := by
  dsimp only [dynHandleWrap]
  refine (exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
    ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
      ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans ?_))
  dsimp only [exactX]
  rw [exactX_renameM_eq _ _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))
    (fun _ k => by
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => cases k with | zero => rfl | succ a => exact nomatch a)]
  refine (Nat.add_le_add_left (m := 0) ?_ _).trans (Nat.add_zero _).le
  apply Computational.Proofs.WordRAM.Session.ElimDynTransferBase.nat_sSup_le
  rintro _ ⟨_, _, rfl⟩
  exact le_rfl

private theorem exactX_dynFinishWrap_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [σ₀, aOut, IdsT ℓ Pt] out)
    (st : σ₀.denote) (b : aOut.denote) (idA idB : IdentityKey) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red) (dynFinishWrap cF) (.cons (st, (idA, idB)) (.cons b .nil)) ≤
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red) cF
      (appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil)) := by
  dsimp only [dynFinishWrap]
  refine (exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
    ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans
      ((exactX_bind_ret_zero_le _ _ _ _ _ _ rfl).trans ?_))
  rw [exactX_renameM_eq _ _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil))
    (fun _ k => by
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => cases k with | zero => rfl | succ a => exact nomatch a)]

private theorem mem_gsupp_dynInitWrap {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [.unit, IdsT ℓ Pt] (.prod .unit σ₀))
    (idA idB : IdentityKey) {v : (Ty.prod .unit (.prod σ₀ (IdsT ℓ Pt))).denote}
    (hv : v ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (dynInitWrap cI) (.cons ((idA, idB), ()) .nil))) :
    ∃ v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval cI (appendEnv (.cons () .nil) (.cons (idA, idB) .nil))),
      v = (v0.1, (v0.2, (idA, idB))) := by
  dsimp only [dynInitWrap, wireEval] at hv
  obtain ⟨_, h1, hv1⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure h1
  obtain ⟨_, h2, hv2⟩ := mem_gsupp_bind hv1; cases mem_gsupp_pure h2
  obtain ⟨v0, hv0, hv3⟩ := mem_gsupp_bind hv2; cases mem_gsupp_pure hv3
  rw [wireEval_renameM_eq _ _ (ρ₁ := appendEnv (.cons () .nil) (.cons (idA, idB) .nil))
    (fun _ k => by
      cases k with
      | zero => rfl
      | succ k => cases k with | zero => rfl | succ a => exact nomatch a)] at hv0
  exact ⟨v0, hv0, rfl⟩

private theorem mem_gsupp_dynHandleWrap {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (st : σ₀.denote) (qv : Q.denote) (idA idB : IdentityKey)
    {v : (Ty.prod R (.prod σ₀ (IdsT ℓ Pt))).denote}
    (hv : v ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (dynHandleWrap cH) (.cons (st, (idA, idB)) (.cons qv .nil)))) :
    ∃ v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval cH (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))),
      v = (v0.1, (v0.2, (idA, idB))) := by
  dsimp only [dynHandleWrap, wireEval] at hv
  obtain ⟨_, h1, hv1⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure h1
  obtain ⟨_, h2, hv2⟩ := mem_gsupp_bind hv1; cases mem_gsupp_pure h2
  obtain ⟨_, h3, hv3⟩ := mem_gsupp_bind hv2; cases mem_gsupp_pure h3
  obtain ⟨v0, hv0, hv4⟩ := mem_gsupp_bind hv3; cases mem_gsupp_pure hv4
  rw [wireEval_renameM_eq _ _
    (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))
    (fun _ m => by
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m => cases m with | zero => rfl | succ a => exact nomatch a)] at hv0
  exact ⟨v0, hv0, rfl⟩

private theorem compFitsW_dynInitWrap {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) {σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [.unit, IdsT ℓ Pt] (.prod .unit σ₀))
    (idA idB : IdentityKey)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) cI
      (appendEnv (.cons () .nil) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) (dynInitWrap cI)
      (.cons ((idA, idB), ()) .nil) := by
  have hIdsFit := valFitsW_idsT_local (ℓ := ℓ) (Pt := Pt) hw64 (idA, idB)
  dsimp only [dynInitWrap, compFitsW]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨hIdsFit, trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨trivial, ?_, fun v0 hv0 => ?_⟩
  · rw [compFitsW_renameM_iff _ _ _ _ _ (ρ₁ := appendEnv (.cons () .nil) (.cons (idA, idB) .nil))
      (fun _ k => by
        cases k with
        | zero => rfl
        | succ k => cases k with | zero => rfl | succ a => exact nomatch a)]
    exact hCoreFits
  · rw [wireEval_renameM_eq _ _ (ρ₁ := appendEnv (.cons () .nil) (.cons (idA, idB) .nil))
      (fun _ k => by
        cases k with
        | zero => rfl
        | succ k => cases k with | zero => rfl | succ a => exact nomatch a)] at hv0
    have hEnv : EnvFitsW w (aEnc ℓ Pt)
        (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) :=
      ⟨trivial, hIdsFit, trivial⟩
    have hvFit := compFitsW_val w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) cI
      (.cons (t := .unit) () (.cons (t := IdsT ℓ Pt) (idA, idB) .nil)) hEnv hCoreFits v0 hv0
    exact ⟨hvFit, trivial, trivial, trivial⟩

private theorem compFitsW_dynHandleWrap {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (st : σ₀.denote) (qv : Q.denote) (idA idB : IdentityKey)
    (hstFit : ValFitsW w (aEnc ℓ Pt) σ₀ st) (hqvFit : ValFitsW w (aEnc ℓ Pt) Q qv)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) cH
      (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) (dynHandleWrap cH)
      (.cons (st, (idA, idB)) (.cons qv .nil)) := by
  have hIdsFit := valFitsW_idsT_local (ℓ := ℓ) (Pt := Pt) hw64 (idA, idB)
  dsimp only [dynHandleWrap, compFitsW]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨hIdsFit, trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨hqvFit, trivial, fun _ h3 => ?_⟩; cases mem_gsupp_pure h3
  refine ⟨hstFit, ?_, fun v0 hv0 => ?_⟩
  · rw [compFitsW_renameM_iff _ _ _ _ _
      (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))
      (fun _ m => by
        cases m with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ m => cases m with | zero => rfl | succ a => exact nomatch a)]
    exact hCoreFits
  · rw [wireEval_renameM_eq _ _
      (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))
      (fun _ m => by
        cases m with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => rfl
          | succ m => cases m with | zero => rfl | succ a => exact nomatch a)] at hv0
    have hEnv : EnvFitsW w (aEnc ℓ Pt)
        (.cons st (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))) :=
      ⟨hstFit, hqvFit, hIdsFit, trivial⟩
    have hvFit := compFitsW_val w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) cH
      (.cons st (.cons qv (.cons (t := IdsT ℓ Pt) (idA, idB) .nil))) hEnv hCoreFits v0 hv0
    exact ⟨hvFit, trivial, trivial, trivial⟩

private theorem compFitsW_dynFinishWrap {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [σ₀, aOut, IdsT ℓ Pt] out)
    (st : σ₀.denote) (b : aOut.denote) (idA idB : IdentityKey)
    (hstFit : ValFitsW w (aEnc ℓ Pt) σ₀ st) (hbFit : ValFitsW w (aEnc ℓ Pt) aOut b)
    (hCoreFits : compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) cF
      (appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red) (dynFinishWrap cF)
      (.cons (st, (idA, idB)) (.cons b .nil)) := by
  have hIdsFit := valFitsW_idsT_local (ℓ := ℓ) (Pt := Pt) hw64 (idA, idB)
  dsimp only [dynFinishWrap, compFitsW]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨hIdsFit, trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨hbFit, trivial, fun _ h3 => ?_⟩; cases mem_gsupp_pure h3
  refine ⟨hstFit, ?_⟩
  rw [compFitsW_renameM_iff _ _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil))
    (fun _ m => by
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m => cases m with | zero => rfl | succ a => exact nomatch a)]
  exact hCoreFits

private theorem compQFit_dynInitWrap {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Q_dom : ∀ g : (slotPadI ℓ Pt C encT w hw0).Tag,
      ((slotPadI ℓ Pt C encT w hw0).dom g).denote → Prop}
    {σ₀ : Ty (atomicSig ℓ Pt)}
    (cI : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [.unit, IdsT ℓ Pt] (.prod .unit σ₀))
    (idA idB : IdentityKey)
    (hCoreQ : compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) Q_dom cI
      (appendEnv (.cons () .nil) (.cons (idA, idB) .nil))) :
    compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) Q_dom (dynInitWrap cI)
      (.cons ((idA, idB), ()) .nil) := by
  dsimp only [dynInitWrap, compQFit]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨?_, fun _ _ => trivial⟩
  rw [compQFit_renameM_iff _ _ _ _ (ρ₁ := appendEnv (.cons () .nil) (.cons (idA, idB) .nil))
    (fun _ k => by
      cases k with
      | zero => rfl
      | succ k => cases k with | zero => rfl | succ a => exact nomatch a)]
  exact hCoreQ

private theorem compQFit_dynHandleWrap {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Q_dom : ∀ g : (slotPadI ℓ Pt C encT w hw0).Tag,
      ((slotPadI ℓ Pt C encT w hw0).dom g).denote → Prop}
    {σ₀ Q R : Ty (atomicSig ℓ Pt)}
    (cH : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [σ₀, Q, IdsT ℓ Pt] (.prod R σ₀))
    (st : σ₀.denote) (qv : Q.denote) (idA idB : IdentityKey)
    (hCoreQ : compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) Q_dom cH
      (appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))) :
    compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) Q_dom (dynHandleWrap cH)
      (.cons (st, (idA, idB)) (.cons qv .nil)) := by
  dsimp only [dynHandleWrap, compQFit]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨trivial, fun _ h3 => ?_⟩; cases mem_gsupp_pure h3
  refine ⟨?_, fun _ _ => trivial⟩
  rw [compQFit_renameM_iff _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons qv .nil)) (.cons (idA, idB) .nil))
    (fun _ m => by
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m => cases m with | zero => rfl | succ a => exact nomatch a)]
  exact hCoreQ

private theorem compQFit_dynFinishWrap {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Q_dom : ∀ g : (slotPadI ℓ Pt C encT w hw0).Tag,
      ((slotPadI ℓ Pt C encT w hw0).dom g).denote → Prop}
    {σ₀ aOut out : Ty (atomicSig ℓ Pt)}
    (cF : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [σ₀, aOut, IdsT ℓ Pt] out)
    (st : σ₀.denote) (b : aOut.denote) (idA idB : IdentityKey)
    (hCoreQ : compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) Q_dom cF
      (appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil))) :
    compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) Q_dom (dynFinishWrap cF)
      (.cons (st, (idA, idB)) (.cons b .nil)) := by
  dsimp only [dynFinishWrap, compQFit]
  refine ⟨trivial, fun _ h1 => ?_⟩; cases mem_gsupp_pure h1
  refine ⟨trivial, fun _ h2 => ?_⟩; cases mem_gsupp_pure h2
  refine ⟨trivial, fun _ h3 => ?_⟩; cases mem_gsupp_pure h3
  rw [compQFit_renameM_iff _ _ _ _
    (ρ₁ := appendEnv (.cons st (.cons b .nil)) (.cons (idA, idB) .nil))
    (fun _ m => by
      cases m with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ m => cases m with | zero => rfl | succ a => exact nomatch a)]
  exact hCoreQ

private def slotDynLiftC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {r : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ r) :
    Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) (Γ ++ [IdsT ℓ Pt]) r :=
  Comp.inlR _ _
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c)))

private theorem slotDynLift_ite_qFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {r : Ty (atomicSig ℓ Pt)}
    (b : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ .bool)
    (c d : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ r)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (elimDynExpr (pureOpLiftFs ℓ Pt C encT) b) = true) :
    slotDynLiftC hw0 C encT (.ite b c d) =
    .ite (elimDynExpr (pureOpLiftFs ℓ Pt C encT) b)
      (slotDynLiftC hw0 C encT c)
      (slotDynLiftC hw0 C encT d) := by
  dsimp only [slotDynLiftC, reSampC, elimDynComp, liftC]
  simp only [hq, ↓reduceIte]; rfl

private theorem slotDynLift_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a r : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ a)
    (k : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) (a :: Γ) r) :
    slotDynLiftC hw0 C encT (.bind c k) =
    .bind (slotDynLiftC hw0 C encT c) (slotDynLiftC hw0 C encT k) := rfl

private theorem liftE_of_qFree_local {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : qFree tbl e = true) :
    liftE I Emb tbl (noStbl (T' := T') I) e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ =>
      have h1 : (tbl o).isSome = false := by
        cases hsome : (tbl o).isSome
        · rfl
        · simp [qFree, hsome] at h
      dsimp only [liftE]
      simp only [h1, Bool.false_eq_true, ↓reduceDIte, guardQ, h, ↓reduceIte]
  | _ => dsimp only [liftE, guardQ]; rw [h]; rfl

private theorem slotDynLift_ret_qFree {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {r : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFsOps ℓ Pt C encT)) Γ r)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e) = true) :
    slotDynLiftC hw0 C encT (Comp.ret (I := slotOtccaTargetIface ℓ Pt) e) =
    .ret (elimDynExpr (pureOpLiftFs ℓ Pt C encT) e) := by
  dsimp only [slotDynLiftC, reSampC, elimDynComp, liftC]
  rw [liftE_of_qFree_local _ _ _ _ hq]; rfl

private theorem compNodes_elimDyn_slotSw_le {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (c : Comp (swOpsOf (Pt := Pt) ℓ C encT defaultIdOf)
      (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1) Γ t) :
    compNodes (slotDynLiftC hw0 C encT
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) c)) ≤
    srcTightCN swOpBExt swOpNExt slotSwSB slotSwQB c := by
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  dsimp only [slotDynLiftC]
  rw [compNodes_inlR, ← reSampC_elimDynComp]
  refine (compNodes_liftC_le_tightCN _ _ tbl
    (fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
  rw [tightCN_reSampC]
  have hsB : ∀ s, tightCN tbl (elimDynComp (pureOpLiftFs ℓ Pt C encT)
      ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).sampMacro s)) ≤ slotSwSB s := by
    intro s; dsimp only [slotSwMacroBundleExt]
    erw [elimDynComp_liftStaticC, tightCN_renameM tbl]
    exact slotSwSampMacro_tightCN_le C encT defaultIdOf s
  have hqB : ∀ g, tightCN tbl (elimDynComp (pureOpLiftFs ℓ Pt C encT)
      ((slotSwMacroBundleExt (Pt := Pt) ℓ C encT).queryMacro g)) ≤ slotSwQB g := by
    intro g; dsimp only [slotSwMacroBundleExt]
    erw [elimDynComp_liftStaticC, tightCN_renameM tbl]
    exact slotSwQueryMacro_tightCN_le C encT defaultIdOf g
  exact tightCN_elimDyn_compilePureComp_le (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) tbl
    swOpBExt swOpNExt slotSwSB slotSwQB
    (swOpMacroExt_tightEN_le C encT (SlotG Pt ℓ)) (swOpMacroExt_exprNodes_le C encT) hsB hqB c

private theorem slotSw_four_dyn_arms_nodes {ℓ w q m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    compNodes (slotDynLiftC hw0 C encT
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedEncC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
          (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := Γ))
          (Γ := Γ_q)))) ≤ 3500 ∧
    compNodes (slotDynLiftC hw0 C encT
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedDecC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
          (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false false (fsQ q) (Γ := Γ))
          (Γ := Γ_q)))) ≤ 3500 ∧
    compNodes (slotDynLiftC hw0 C encT
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedEncC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q) (Γ := Γ))
          (Γ := Γ_q)))) ≤ 3500 ∧
    compNodes (slotDynLiftC hw0 C encT
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedDecC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q) (Γ := Γ))
          (Γ := Γ_q)))) ≤ 3500 := by
  intro Γ_q
  refine ⟨(compNodes_elimDyn_slotSw_le hw0 C encT _).trans ?_,
    (compNodes_elimDyn_slotSw_le hw0 C encT _).trans ?_,
    (compNodes_elimDyn_slotSw_le hw0 C encT _).trans ?_,
    (compNodes_elimDyn_slotSw_le hw0 C encT _).trans ?_⟩ <;>
  · dsimp only [slotRedEncC, slotRedDecC, querySlotEncC, querySlotDecC, leE, isSlotChalSaltE,
      otImplEncC, otImplDecC, slotSaltEncC, slotSaltDecC, slotKeyOfC, sampleSlotMsgKeyC,
      sampleSlotIdealC, isSomeE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE, saltOfE, encKE, decKE,
      encRE, decRE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5, Expr.v6]
    simp only [Bool.false_eq_true, Bool.and_self, Bool.and_true, Bool.and_false, ↓reduceIte,
      srcTightCN, srcTightEN, exprNoOp, srcExprN, swOpBExt, swOpNExt, swOpB, slotSwSB, slotSwQB]
    omega

/-- `CompXBSum`-capable `RedGenOK1HTSum` for dynamic `dynFsSlotSaltRed m` (sibling of `dynSlotWireRed_genHTSum`). -/
private theorem dynSlotSaltRed_genHTSum {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey)
    (hw0 : 0 < w) (hw : 64 ≤ w) (hw192 : w ≤ 192)
    (hPtL : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n sOp))
    (hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀)) (m : ℕ) :
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (slotOtccaWireSurjR ℓ Pt w hw0)
    let I_slot := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    ∀ (P : ∀ q' : (wireSpec I_slot).Domain, (wireSpec I_slot).Range q' → Prop)
      (_hPrim : ∀ o x r, P ⟨.inl (.inl o), x⟩ r → fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inl o)) x r)
      (_hSlot : ∀ g₀ x r, P ⟨.inl (.inr (.inr g₀)), x⟩ r →
        fsSlotPadA ℓ Pt C encT w hw0 n (.inl (.inr (.inr g₀))) x r),
      RedGenOK1HTSum P 35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).E
        ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).EC
        (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
  intro _ _ I_slot P hPrim hSlot
  have hEC := slotOtccaEC_extOKCHaltOn C encT hw0 hw hw192 hPtL hPt hcapP hcapS
    ((dynFsCompileCodeInst ℓ Pt C encT w hw0 n q).slotSaltRed m).E P hPrim hSlot
  have hO := dynFsSlotSaltRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m
  exact
    { init := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).init
      handle := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.1
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).handle
      finish := fun hX => compileComp_fsEMF97_okHTSum P hw (by omega) (by omega) _ _ hEC hX hO.2.2
        (redQueriesIn_liftRestRed_isLeft _ _ _ _ _).finish }

end StructuralHelpers

/-! ## §2. Tight `capFs` `.dec` Bounds (`680 * n_red`), `PostStep`, & Outgoing `compQFit` -/

section TightDecAndQFit

private def capFs (ℓ n : ℕ) : ℕ :=
  sessQueryMaxFs ℓ n + 2 ^ 16

private theorem capFs_le_sessQueryMaxSlot (ℓ n : ℕ) :
    capFs ℓ n ≤ sessQueryMaxSlot ℓ n := by
  dsimp only [capFs, sessQueryMaxFs, sessQueryMaxSlot, LinkSlices.sessQueryMaxSlot]
  omega

private theorem slotPairFit_dec_bounds {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (a : ℕ × (CryptoGames.SM.Construction.Header Pt ×
      CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart))
    (c : LibsignalCiphertextWithSalt32)
    (hqP : sessSlotQPred ℓ n (.inr (a, c))) :
    SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (slotAdV (ℓ := ℓ) (Pt := Pt) a) ∧
    WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c) ∧
    (BitCodec.encode (slotAdOfV (slotAdV (ℓ := ℓ) (Pt := Pt) a),
      wireSaltCtOfV (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c))).length ≤ sessQueryMaxSlot ℓ n := by
  have hqf := hqP.1
  have hpf := hqP.2.2
  dsimp only [BankedSessionSpecs.slotQueryFit] at hqf
  dsimp only [BankedSessionSpecs.slotPairFit] at hpf
  have hsum : (BitCodec.encode (Sum.inr (a, c) : (SlotG Pt ℓ).Domain)).length =
      1 + (BitCodec.encode (a, c)).length := encode_sum_inr_len _
  have had : SlotAdBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (slotAdV a) := by
    apply slotAdBound_of_enc_len
    rw [slotAdOfV_slotAdV]
    exact hpf.1
  have hct : WireSaltCtBound (ℓ := ℓ) (Pt := Pt) (capFs ℓ n) (wireSaltCtV c) := by
    have hc := encode_wireSaltCtOfV_len (ℓ := ℓ) (Pt := Pt) (wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
    rw [wireSaltCtOfV_wireSaltCtV] at hc
    have hle := hpf.2
    dsimp only [WireSaltCtBound, capFs]
    omega
  refine ⟨had, hct, ?_⟩
  rw [slotAdOfV_slotAdV, wireSaltCtOfV_wireSaltCtV]
  omega

private theorem qFree_aeadKDecExpr_local {ℓ : ℕ} {Pt : Type} [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (aeadKDecExpr ℓ Pt C encT idOf) = false := by
  have h : ∀ a b c d e f : Bool, c = false → ((a && b) && (((c && d) && e) && f)) = false := by
    intro _ _ c _ _ _ hc; subst hc; simp
  exact h _ _ _ _ _ _ rfl

private theorem qFree_aeadRDecExpr_local {ℓ : ℕ} {Pt : Type} [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (aeadRDecExpr ℓ Pt C encT idOf) = false := by
  have h : ∀ a b c d : Bool, b = false → ((a && (b && c)) && d) = false := by
    intro _ b _ _ hb; subst hb; simp
  exact h _ _ _ _ rfl

/-- Parametric-`cap` (`cap ≤ sessQueryMaxSlot ℓ n`) refinement of `slotLiftC_slotSaltDecC_ok`. -/
private theorem slotLiftC_slotSaltDecC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (cap : ℕ) (hcap : cap ≤ LinkSlices.sessQueryMaxSlot ℓ n)
    (nf b : Bool) (qR bound : ℕ) (hqR : qR < 2 ^ 32) (hbound : bound + 1 < 2 ^ 32)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SessOK (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (saltSlotStAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        SaltSlotOK bound (envHd ρ) ∧
        SlotAdBound cap (envHd (envTl ρ)).1 ∧
        WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 nf b qR (Γ := Γ))))
      (fun _ y => SaltSlotOK (bound + 1) y.2)
      (340 * cap + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28) := by
  let Γ_sw := saltSlotStTy (Pt := Pt) ℓ ::
    .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ
  let Γ₀ := saltSlotStAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let P0 : Env Γ₀ → Prop := fun ρ =>
    SaltSlotOK bound (envHd ρ) ∧
    SlotAdBound cap (envHd (envTl ρ)).1 ∧
    WireSaltCtBound cap (envHd (envTl ρ)).2
  have hAdMono : ∀ a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote,
      SlotAdBound cap a → SlotAdBound (LinkSlices.sessQueryMaxSlot ℓ n) a :=
    fun _ h => ⟨h.1.trans hcap, fun ad had => (h.2 ad had).trans hcap⟩
  have hCtMono : ∀ c : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote,
      WireSaltCtBound cap c → WireSaltCtBound (LinkSlices.sessQueryMaxSlot ℓ n) c :=
    fun _ h => le_trans h hcap
  let eqSaltTerm := slotCompileE C ℓ encT idOf (Γ := Γ_sw)
    (.not (eqSaltE C clampedProtoSignalCodec ℓ encT idOf 1
      (.snd (.snd (.var (.succ .zero))))
      (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
  have hqSalt : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) eqSaltTerm = true := by
    dsimp only [eqSaltTerm, slotCompileE_not, qFree]
    exact qFree_compile_eqSaltE C encT idOf (Γ := Γ_sw) _ _ rfl
      (qFree_compile_saltOfE C encT idOf (Γ := Γ_sw) _ rfl)
  have hSaltCond : ∀ ρ : Env Γ₀, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) eqSaltTerm ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX eqSaltTerm ρ ≤ 2 ^ 16 := fun ρ _ _ => by
    have h := compile_eqSaltE_ok hWin hℓ hW C encT idOf (Γ := Γ_sw)
      (.snd (.snd (.var (.succ .zero))))
      (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))
      ρ trivial ⟨trivial, trivial⟩
    refine ⟨h.1, ?_⟩
    have h0 : exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
            (.fst (.var (.succ .zero))))) ρ = 0 := rfl
    have h1 : exprWork (slotE ℓ Pt C encT w).opX
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (.snd (.snd (.var (.succ .zero))))) ρ = 0 := rfl
    dsimp only [eqSaltTerm, slotCompileE_not, exprWork]
    have h2 := h.2; rw [h0, h1] at h2; omega
  have hRetNone : SessOK (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftC hw0 C encT (.ret (.pair .none (.var .zero))))
      (fun _ y => SaltSlotOK (bound + 1) y.2) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ (hp : P0 ρ) _ => by
        simp only [Expr.eval, env_get_zero]
        exact saltSlotOK_mono (Nat.le_succ _) hp.1)
      (fun _ _ _ => le_refl 0)
  have hEqChal : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
          (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
          (.snd (.var (.succ (.succ .zero)))))))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) :=
    slotLiftE_compile_eqChalSomeE_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (Γ := Γ_sw)
      _ _ _ rfl rfl rfl
      (fun ρ hp _ => ⟨trivial, rfl, by
        simp only [slotCompileE_fst, slotCompileE_var, mapPureVar, Expr.eval, env_get_zero]
        exact hp.1.1⟩)
      (fun ρ _ hp _ => by
        simp only [slotCompileE_fst, slotCompileE_snd, slotCompileE_var, mapPureVar,
          Expr.eval, env_get_succ, env_get_zero]
        exact ⟨trivial, rfl, hAdMono _ hp.2.1, trivial, rfl, hCtMono _ hp.2.2⟩)
  let Γ_dec := .prod (.base .msgKey) (saltSlotStTy (Pt := Pt) ℓ) :: .base .salt :: Γ_sw
  have hBody : SessOK (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftC hw0 C encT (.bind
        (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
        (.bind (slotCompileC C ℓ encT idOf
            (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR
              (Γ := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)))
          (.ret (.pair (slotCompileE C ℓ encT idOf (Γ := Γ_dec)
              (decKE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (.fst (.var (.succ (.succ (.succ .zero)))))
                (.snd (.var (.succ (.succ (.succ .zero)))))))
            (.snd (.var .zero)))))))
      (fun _ y => SaltSlotOK (bound + 1) y.2)
      (qR * 2 ^ 16 + 18 + (340 * cap + 2000 * ℓ + 2 ^ 26)) := by
    have hSalt : SessOK (t := BV256) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P0
        (slotLiftC hw0 C encT (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero)))))))
        (fun _ _ => True) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT
        (qFree_compile_saltOfE C encT idOf (Γ := Γ_sw) _ rfl)
        (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
    have hKey := (slotLiftC_slotKeyOfC_ok (Pt := Pt) (ℓ := ℓ) (n := n) hWin hw0 hℓ hW C encT idOf
      qR bound hqR hbound (Γ := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)).conseq
      (P' := fun ρ' : Env (BV256 :: Γ₀) => P0 (envTl ρ') ∧ True)
      (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl
    let Γ₂ := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt) :: BV256 :: Γ₀
    let P2 : Env Γ₂ → Prop := fun ρ'' =>
      (P0 (envTl (envTl ρ'')) ∧ True) ∧
      ((envHd ρ'').2.1 = (envHd (envTl (envTl ρ''))).1 ∧ (envHd ρ'').2.2.length ≤ bound + 1)
    let decArgE : Expr (atomicFsOps ℓ Pt C encT) Γ₂
        (.prod derivedMsgKeysT (.prod slotAdT wireSaltCtT)) :=
      .pair (.fst (.var .zero))
        (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ (.succ .zero))))))
    let decComp := Expr.letE decArgE (Expr.wkTop1 (aeadKDecExpr ℓ Pt C encT idOf))
    have hqDec : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) decComp = false := by
      dsimp only [decComp, qFree]; rw [qFree_renameM, qFree_aeadKDecExpr_local]; simp
    have hDec : SessOK (t := .opt PlainT) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P2 (slotLiftE hw0 C encT decComp)
        (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 26) := by
      dsimp only [decComp]
      rw [slotLiftE_letE_eq hw0 C encT _ _ hqDec, slotLiftE_wkTop1 hw0 C encT]
      have hArg : SessOK (t := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT))
          w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
          (slotSiteD ℓ Pt C encT w hw0 n) P2 (slotLiftE hw0 C encT decArgE)
          (fun _ x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2) 0 :=
        slotLiftE_ret_of_qFree hw0 C encT rfl
          (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ'' hp _ => by
            simp only [decArgE, Expr.eval, env_get_succ, env_get_zero]
            exact ⟨hp.1.1.2.1, hp.1.1.2.2⟩)
          (fun _ _ _ => le_refl 0)
      have hKD := sessOK_wkTop1
        (a := .prod derivedMsgKeysT (.prod slotAdT wireSaltCtT))
        (P := fun p => SlotAdBound cap p.2.1 ∧ WireSaltCtBound cap p.2.2)
        (Q := fun _ _ => True)
        (Γ := Γ₂)
        (slotLiftE_aeadKDecExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf cap hcap)
      exact (SessOK.bind (Qb := fun _ _ => True) hArg
        (hKD.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hStRet : SessOK (t := saltSlotStAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P2
        (slotLiftE hw0 C encT (.snd (.var .zero)))
        (fun _ s => SaltSlotOK (bound + 1) s) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
        (fun ρ'' hp _ => by
          simp only [Expr.eval, env_get_zero]
          exact ⟨hp.2.1.symm ▸ hp.1.1.1.1, hp.2.2⟩)
        (fun _ _ _ => le_refl 0)
    have hRetPair := slotLiftE_pair hw0 C encT
      (by dsimp only [qFree]; rw [hqDec]; simp) hDec hStRet
    have hPair : SessOK (t := .prod (.opt PlainT) (saltSlotStAT ℓ Pt))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P2
        (slotLiftC hw0 C encT (.ret (.pair decComp (.snd (.var .zero)))))
        (fun _ y => SaltSlotOK (bound + 1) y.2)
        (340 * cap + 2000 * ℓ + 2 ^ 26) :=
      hRetPair.conseq (fun _ h => h) (fun _ _ _ h => h.2) (by omega)
    have hDecEq : slotCompileE C ℓ encT idOf (Γ := Γ_dec)
        (decKE C clampedProtoSignalCodec ℓ encT idOf 1
          (.fst (.var .zero))
          (.fst (.var (.succ (.succ (.succ .zero)))))
          (.snd (.var (.succ (.succ (.succ .zero)))))) = decComp := rfl
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    exact (SessOK.bind (Qa := fun _ _ => True)
      (Qb := fun _ (y : (Ty.prod (.opt PlainT) (saltSlotStAT ℓ Pt)).denote) => SaltSlotOK (bound + 1) y.2)
      hSalt (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind
          (Qb := fun _ (y : (Ty.prod (.opt PlainT) (saltSlotStAT ℓ Pt)).denote) => SaltSlotOK (bound + 1) y.2)
          hKey (sessOK_of_cm_eq hw0 C encT (by rw [hDecEq]) hPair)))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  cases nf
  · have hscDecF : slotCompileC C ℓ encT idOf
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false b qR (Γ := Γ)) =
      .ite eqSaltTerm (.ret (.pair .none (.var .zero)))
        (.ite (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
                (.snd (.var (.succ (.succ .zero)))))))
          (.ret (.pair .none (.var .zero)))
          (.bind (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
              (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
            (.bind (slotCompileC C ℓ encT idOf
                (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR
                  (Γ := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)))
              (.ret (.pair (slotCompileE C ℓ encT idOf (Γ := Γ_dec)
                  (decKE C clampedProtoSignalCodec ℓ encT idOf 1
                    (.fst (.var .zero))
                    (.fst (.var (.succ (.succ (.succ .zero)))))
                    (.snd (.var (.succ (.succ (.succ .zero)))))))
                (.snd (.var .zero))))))) := rfl
    refine sessOK_of_cm_eq hw0 C encT
      ((congrArg (slotLiftC hw0 C encT) hscDecF).trans
        (slotLiftC_ite_qFree hw0 C encT _ _ _ hqSalt)) ?_
    have hqRej : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero))))))) = false := by
      dsimp only [orE, slotCompileE_ite, slotCompileE_bool, qFree]
      rw [qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)]; simp
    have hRej : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P0
        (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero))))))))
        (fun _ _ => True) (400 * ℓ + 2 ^ 26) := by
      have horEq : slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero)))))) =
        .ite (.bool b) (.bool true)
          (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero)))))) := rfl
      refine sessOK_of_cm_eq hw0 C encT (congrArg (slotLiftE hw0 C encT) horEq) ?_
      exact (slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT
        (a := .bool b) rfl
        (qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw) _ _ _)
        (fun _ _ _ => ⟨trivial, le_refl 0⟩) hEqChal).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
    have hElse := slotLiftC_ite_sessOK hw0 C encT hqRej hRej hRetNone hBody
    exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
      (W := slotSiteD ℓ Pt C encT w hw0 n) (b := eqSaltTerm) hSaltCond
      (hRetNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hElse.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · have hscDecT : slotCompileC C ℓ encT idOf
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true b qR (Γ := Γ)) =
      .ite eqSaltTerm (.ret (.pair .none (.var .zero)))
        (.ite (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1
              (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
                (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var .zero))
                  (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                    (.fst (.var (.succ (.succ .zero))))))))
              (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
                (.snd (.var (.succ (.succ .zero)))))))
          (.ret (.pair .none (.var .zero)))
          (.bind (.ret (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
              (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ .zero))))))
            (.bind (slotCompileC C ℓ encT idOf
                (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 qR
                  (Γ := .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)))
              (.ret (.pair (slotCompileE C ℓ encT idOf (Γ := Γ_dec)
                  (decKE C clampedProtoSignalCodec ℓ encT idOf 1
                    (.fst (.var .zero))
                    (.fst (.var (.succ (.succ (.succ .zero)))))
                    (.snd (.var (.succ (.succ (.succ .zero)))))))
                (.snd (.var .zero))))))) := rfl
    refine sessOK_of_cm_eq hw0 C encT
      ((congrArg (slotLiftC hw0 C encT) hscDecT).trans
        (slotLiftC_ite_qFree hw0 C encT _ _ _ hqSalt)) ?_
    have hqLeft : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
            (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero))
              (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var (.succ (.succ .zero))))))))) = true := by
      dsimp only [orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_not, qFree]
      rw [qFree_compile_isSlotChalSaltE C encT idOf (Γ := Γ_sw) _ _ rfl
        (qFree_compile_saltOfE C encT idOf _ rfl)]
      rfl
    have hqRej : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero))))))) = false := by
      dsimp only [orE, slotCompileE_ite, slotCompileE_bool, qFree]
      rw [qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)]; simp
    have hLeftOk : ∀ ρ : Env Γ₀, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt)
          (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))) ρ ∧
        exprWork (slotE ℓ Pt C encT w).opX
          (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))) ρ ≤ 2 ^ 16 := fun ρ _ _ => by
      have his := compile_isSlotChalSaltE_ok hWin hℓ hW C encT idOf (Γ := Γ_sw)
        (.fst (.var .zero))
        (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.var (.succ (.succ .zero)))))
        ρ trivial rfl (fun _ => ⟨⟨trivial, trivial⟩, rfl⟩)
      dsimp only [orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_not]
      refine ⟨⟨trivial, by cases b <;> [exact his.1; exact trivial]⟩, ?_⟩
      change (0 + max 0 _) ≤ 2 ^ 16
      dsimp only [exprWork]
      have h2 := his.2; omega
    have hRej : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P0
        (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero))))))))
        (fun _ _ => True) (2 ^ 16 + (400 * ℓ + 2 ^ 26)) := by
      have horEq : slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (orE C clampedProtoSignalCodec ℓ encT idOf 1
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero)))))) =
        .ite (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.bool b)
              (.not (isSlotChalSaltE C clampedProtoSignalCodec ℓ encT idOf 1
                (.fst (.var .zero))
                (saltOfE C clampedProtoSignalCodec ℓ encT idOf 1
                  (.fst (.var (.succ (.succ .zero))))))))) (.bool true)
          (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
            (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
              (.fst (.var .zero)) (.fst (.var (.succ (.succ .zero))))
              (.snd (.var (.succ (.succ .zero)))))) := rfl
      refine sessOK_of_cm_eq hw0 C encT (congrArg (slotLiftE hw0 C encT) horEq) ?_
      exact slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT hqLeft
        (qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw) _ _ _) hLeftOk hEqChal
    have hElse := slotLiftC_ite_sessOK hw0 C encT hqRej hRej hRetNone hBody
    exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
      (W := slotSiteD ℓ Pt C encT w hw0 n) (b := eqSaltTerm) hSaltCond
      (hRetNone.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hElse.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Parametric-`cap` (`cap ≤ sessQueryMaxSlot ℓ n`) refinement of `slotLiftC_otImplDecC_ok`. -/
private theorem slotLiftC_otImplDecC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (cap : ℕ) (hcap : cap ≤ LinkSlices.sessQueryMaxSlot ℓ n)
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    SessOK (t := .prod (.opt PlainT) (FsSimSlotStep.ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (FsSimSlotStep.ostAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        OstSlotOK (envHd ρ) ∧
        SlotAdBound cap (envHd (envTl ρ)).1 ∧
        WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))))
      (fun _ y => OstSlotOK y.2)
      (340 * cap + 3000 * ℓ + 2 ^ 28) := by
  let Γ_sw := ostTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ
  let Γ₀ := FsSimSlotStep.ostAT ℓ Pt :: .prod slotAdT wireSaltCtT :: mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let P0 : Env Γ₀ → Prop := fun ρ =>
    OstSlotOK (envHd ρ) ∧ SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2
  have hEqChal : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
          (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
          (.snd (.var (.succ (.succ .zero)))))))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) :=
    slotLiftE_compile_eqChalSomeE_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (Γ := Γ_sw)
      _ _ _ rfl rfl rfl
      (fun ρ hp _ => ⟨trivial, rfl, by
        simp only [slotCompileE_snd, slotCompileE_var, mapPureVar, Expr.eval, env_get_zero]
        exact hp.1.2⟩)
      (fun ρ _ hp _ => by
        simp only [slotCompileE_fst, slotCompileE_snd, slotCompileE_var, mapPureVar,
          Expr.eval, env_get_succ, env_get_zero]
        exact ⟨trivial, rfl, ⟨hp.2.1.1.trans hcap, fun ad had => (hp.2.1.2 ad had).trans hcap⟩,
          trivial, rfl, le_trans hp.2.2 hcap⟩)
  have hqRej : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
      (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.snd (.var .zero)))
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero))))))) = false := by
    dsimp only [orE, slotCompileE_ite, slotCompileE_bool, slotCompileE_fst, slotCompileE_snd,
      slotCompileE_var, mapPureVar, qFree]
    rw [qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw)]; simp
  have hRej : SessOK (t := .bool) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftE hw0 C encT (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.snd (.var .zero)))
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero))))))))
      (fun _ _ => True) (400 * ℓ + 2 ^ 26) := by
    have horEq : slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.snd (.var .zero)))
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero)))))) =
      .ite (.fst (.snd (.var .zero))) (.bool true)
        (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero)))))) := rfl
    refine sessOK_of_cm_eq hw0 C encT (congrArg (slotLiftE hw0 C encT) horEq) ?_
    exact (slotLiftE_or_sessOK (w := w) (n := n) hw0 C encT
      (a := .fst (.snd (.var .zero))) rfl
      (qFree_compile_eqChalSomeE C encT idOf (Γ := Γ_sw) _ _ _)
      (fun _ _ _ => ⟨trivial, le_refl 0⟩) hEqChal).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hThen : SessOK (t := .prod (.opt PlainT) (FsSimSlotStep.ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftC hw0 C encT (.ret (.pair .none (.var .zero))))
      (fun _ y => OstSlotOK y.2) 0 :=
    SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ (hp : P0 ρ) _ => by simp only [Expr.eval, env_get_zero]; exact hp.1)
      (fun _ _ _ => le_refl 0)
  let decArgE : Expr (atomicFsOps ℓ Pt C encT) Γ₀ (.prod BV256 (.prod slotAdT wireSaltCtT)) :=
    .pair (.fst (.var .zero)) (.pair (.fst (.var (.succ .zero))) (.snd (.var (.succ .zero))))
  let decComp := Expr.letE decArgE (Expr.wkTop1 (aeadRDecExpr ℓ Pt C encT idOf))
  have hqDec : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) decComp = false := by
    dsimp only [decComp, qFree]; rw [qFree_renameM, qFree_aeadRDecExpr_local]; simp
  have hDec : SessOK (t := .opt PlainT) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0 (slotLiftE hw0 C encT decComp)
      (fun _ _ => True) (340 * cap + 2000 * ℓ + 2 ^ 27) := by
    dsimp only [decComp]
    rw [slotLiftE_letE_eq hw0 C encT _ _ hqDec, slotLiftE_wkTop1 hw0 C encT]
    have hArg : SessOK (t := .prod BV256 (.prod slotAdT wireSaltCtT))
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) P0 (slotLiftE hw0 C encT decArgE)
        (fun _ x => SlotAdBound cap x.2.1 ∧ WireSaltCtBound cap x.2.2) 0 :=
      slotLiftE_ret_of_qFree hw0 C encT rfl
        (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
        (fun ρ hp _ => by simp only [decArgE, Expr.eval, env_get_succ, env_get_zero]; exact hp.2)
        (fun _ _ _ => le_refl 0)
    have hRD := sessOK_wkTop1
      (a := .prod BV256 (.prod slotAdT wireSaltCtT))
      (P := fun p => SlotAdBound cap p.2.1 ∧ WireSaltCtBound cap p.2.2)
      (Q := fun _ _ => True)
      (Γ := Γ₀)
      (slotLiftE_aeadRDecExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT idOf cap hcap)
    exact (SessOK.bind (Qb := fun _ _ => True) hArg
      (hRD.conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hSt : SessOK (t := FsSimSlotStep.ostAT ℓ Pt) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0 (slotLiftE hw0 C encT (.var .zero))
      (fun _ s => OstSlotOK s) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
      (fun ρ (hp : P0 ρ) _ => by simp only [Expr.eval, env_get_zero]; exact hp.1)
      (fun _ _ _ => le_refl 0)
  have hElse : SessOK (t := .prod (.opt PlainT) (FsSimSlotStep.ostAT ℓ Pt))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P0
      (slotLiftC hw0 C encT (.ret (.pair decComp (.var .zero))))
      (fun _ y => OstSlotOK y.2) (340 * cap + 2000 * ℓ + 2 ^ 27) :=
    (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqDec]; simp) hDec hSt).conseq
      (fun _ h => h) (fun _ _ _ hy => hy.2) (by omega)
  have hscOtDec : slotCompileC C ℓ encT idOf
      (otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ)) =
    .ite (slotCompileE C ℓ encT idOf (Γ := Γ_sw)
        (orE C clampedProtoSignalCodec ℓ encT idOf 1 (.fst (.snd (.var .zero)))
          (eqChalSomeE C clampedProtoSignalCodec ℓ encT idOf 1
            (.snd (.snd (.var .zero))) (.fst (.var (.succ (.succ .zero))))
            (.snd (.var (.succ (.succ .zero)))))))
      (.ret (.pair .none (.var .zero)))
      (.ret (.pair decComp (.var .zero))) := rfl
  refine sessOK_of_cm_eq hw0 C encT (congrArg (slotLiftC hw0 C encT) hscOtDec) ?_
  exact (slotLiftC_ite_sessOK hw0 C encT hqRej hRej hThen hElse).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Parametric-`cap` generic `slotRedDecC` `SessOK` combinator (`max (97 * sessQueryMaxSlot + ...) (max BR BL)`). -/
private theorem slotLiftC_slotRedDecC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (cap : ℕ) {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ) (hk : k + 1 < 2 ^ 32)
    (InvL0 InvL1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy).denote → Prop)
    (InvR0 InvR1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy).denote → Prop)
    (hML : ∀ s, InvL0 s → InvL1 s) (hMR : ∀ s, InvR0 s → InvR1 s)
    (decL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (decR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy))
    {BL BR : ℕ} {Γ : List (Ty (saltWireSig Pt ℓ))}
    (hDecL : SessOK (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvL0 (envHd ρ) ∧ SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvL1 y.2) BL)
    (hDecR : SessOK (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        InvR0 (envHd ρ) ∧ SlotAdBound cap (envHd (envTl ρ)).1 ∧ WireSaltCtBound cap (envHd (envTl ρ)).2)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ))))
      (fun _ y => InvR1 y.2) BR) :
    SessOK (t := .prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
          (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)) (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) =>
        (∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound cap (envHd ρ).1 ∧ WireSaltCtBound cap (envHd ρ).2 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤
          LinkSlices.sessQueryMaxSlot ℓ n)
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ))))
      (fun _ y => (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ ∃ o, y.1 = .inr o)
      (max (97 * LinkSlices.sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) (max BR BL)) := by
  let tOut : Ty (atomicSig ℓ Pt) := .prod (slotOtccaCodec ℓ Pt).R
    (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)))
  let Γ_d := .prod slotAdT wireSaltCtT ::
    .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
    mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ
  let Qd : Env Γ_d → tOut.denote → Prop := fun _ y =>
    (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ ∃ o, y.1 = .inr o
  have hscDec : slotCompileC C ℓ encT idOf
      (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ)) =
    .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
      (.bind (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))
        (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero))))))
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
          (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
        (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inr (.fst (.var .zero)))
              (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                  (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))))
        (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inr (.fst (.var .zero)))
              (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.snd (.var (.succ (.succ (.succ .zero))))))))))) := rfl
  refine sessOK_of_cm_eq hw0 C encT
    ((congrArg (slotLiftC hw0 C encT) hscDec).trans (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)) ?_
  have hk1Fit : Fits w (k + 1) := fits_of_lt_2p64 hWin.1 (by omega)
  have hkFit : Fits w k := fits_of_lt_2p64 hWin.1 (by omega)
  have h1Fit : Fits w 1 := fits_of_lt_2p64 hWin.1 (by decide)
  let PExt : Env Γ_d → Prop := fun ρ =>
    ((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
      SlotAdBound cap (envHd ρ).1 ∧ WireSaltCtBound cap (envHd ρ).2 ∧
      (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤
        LinkSlices.sessQueryMaxSlot ℓ n) ∧
    (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = true
  have hExt : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PExt
      (slotLiftC hw0 C encT (.bind
        (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))
        (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero)))))))
      Qd (97 * LinkSlices.sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hq := slotLiftC_querySlotDecC_ok (n := n) (P := PExt) hWin hw0 hℓ C encT
      (x := .var .zero) rfl (fun ρ hp _ =>
        ⟨trivial, rfl, by simp only [Expr.eval, env_get_zero]; exact hp.1.2.2.2.2⟩)
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ' : Env (.opt PlainT :: Γ_d) => PExt (envTl ρ') ∧ True)
        (slotLiftC hw0 C encT (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero))))))
        (fun ρ' y => Qd (envTl ρ') y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' hp _ => by
          simp only [Qd, Expr.eval, env_get_succ, env_get_zero]
          exact ⟨fun i => hML _ (hp.1.1.1 i), fun i => hMR _ (hp.1.1.2.1 i), envHd ρ', rfl⟩)
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qa := fun _ _ => True) (Qb := Qd) hq hret).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PRight : Env Γ_d → Prop := fun ρ =>
    (((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound cap (envHd ρ).1 ∧ WireSaltCtBound cap (envHd ρ).2 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤
          LinkSlices.sessQueryMaxSlot ℓ n) ∧
      (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = false) ∧
    (Expr.and (O := atomicFsOps ℓ Pt C encT) (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
      (.not (.lt (.nat k) (.fst (.fst (.var .zero)))))).eval ρ = true
  have hRight : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PRight
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inr (.fst (.var .zero)))
            (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
              (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))))
      Qd BR := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SessOK (t := mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PRight
        (slotLiftC hw0 C encT (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero))))))
        (fun _ s => InvR0 s) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ hp _ => by simp only [Expr.eval, env_get_succ, env_get_zero]; exact hp.1.1.2.1 (envHd ρ).1.1)
        (fun _ _ _ => le_refl 0)
    have hMidR := hDecR.conseq
      (P' := fun ρ' : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: Γ_d) =>
        PRight (envTl ρ') ∧ InvR0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1, h.1.1.1.2.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ'' : Env (.prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy) ::
            mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: Γ_d) =>
          (PRight (envTl (envTl ρ'')) ∧ InvR0 (envHd (envTl ρ''))) ∧ InvR1 (envHd ρ'').2)
        (slotLiftC hw0 C encT (.ret (.pair (.inr (.fst (.var .zero)))
          (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
            (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
        (fun ρ'' y => Qd (envTl (envTl ρ'')) y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨trivial, ⟨trivial, trivial, trivial⟩⟩⟩)
        (fun ρ'' hp _ => by
          simp only [Qd, Expr.eval, env_get_succ, env_get_zero]
          refine ⟨fun i => hML _ (hp.1.1.1.1.1 i), fun i => ?_, (envHd ρ'').1, rfl⟩
          change InvR1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2
            else (envHd (envTl (envTl (envTl ρ'')))).2 i)
          split_ifs
          · exact hp.2
          · exact hMR _ (hp.1.1.1.1.2.1 i))
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qd) hget
      (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind (Qb := fun ρ' y => Qd (envTl ρ') y) hMidR hret))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PLeft : Env Γ_d → Prop := fun ρ =>
    (((∀ i, InvL0 ((envHd (envTl ρ)).1 i)) ∧ (∀ i, InvR0 ((envHd (envTl ρ)).2 i)) ∧
        SlotAdBound cap (envHd ρ).1 ∧ WireSaltCtBound cap (envHd ρ).2 ∧
        (BitCodec.encode (slotAdOfV (envHd ρ).1, wireSaltCtOfV (envHd ρ).2)).length ≤
          LinkSlices.sessQueryMaxSlot ℓ n) ∧
      (Expr.eqN (O := atomicFsOps ℓ Pt C encT) (.fst (.fst (.var .zero))) (.nat (k + 1))).eval ρ = false) ∧
    (Expr.and (O := atomicFsOps ℓ Pt C encT) (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
      (.not (.lt (.nat k) (.fst (.fst (.var .zero)))))).eval ρ = false
  have hLeft : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) PLeft
      (slotLiftC hw0 C encT (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
        (.bind (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
          (.ret (.pair (.inr (.fst (.var .zero)))
            (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
              (.snd (.var (.succ (.succ (.succ .zero)))))))))))
      Qd BL := by
    refine sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _) ?_
    have hget : SessOK (t := mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy)
        w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n) PLeft
        (slotLiftC hw0 C encT (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero))))))
        (fun _ s => InvL0 s) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ hp _ => by simp only [Expr.eval, env_get_succ, env_get_zero]; exact hp.1.1.1 (envHd ρ).1.1)
        (fun _ _ _ => le_refl 0)
    have hMidL := hDecL.conseq
      (P' := fun ρ' : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: Γ_d) =>
        PLeft (envTl ρ') ∧ InvL0 (envHd ρ'))
      (fun _ h => ⟨h.2, h.1.1.1.2.2.1, h.1.1.1.2.2.2.1⟩) (fun _ _ _ hy => hy) le_rfl
    have hret : SessOK (t := tOut) w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
        (slotSiteD ℓ Pt C encT w hw0 n)
        (fun ρ'' : Env (.prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy) ::
            mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: Γ_d) =>
          (PLeft (envTl (envTl ρ'')) ∧ InvL0 (envHd (envTl ρ''))) ∧ InvL1 (envHd ρ'').2)
        (slotLiftC hw0 C encT (.ret (.pair (.inr (.fst (.var .zero)))
          (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
            (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
            (.snd (.var (.succ (.succ (.succ .zero)))))))))
        (fun ρ'' y => Qd (envTl (envTl ρ'')) y) 0 :=
      SessOK.ret _ _ (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩)
        (fun ρ'' hp _ => by
          simp only [Qd, Expr.eval, env_get_succ, env_get_zero]
          refine ⟨fun i => ?_, fun i => hMR _ (hp.1.1.1.1.2.1 i), (envHd ρ'').1, rfl⟩
          change InvL1 (if i = (envHd (envTl (envTl ρ''))).1.1 then (envHd ρ'').2
            else (envHd (envTl (envTl (envTl ρ'')))).1 i)
          split_ifs
          · exact hp.2
          · exact hML _ (hp.1.1.1.1.1 i))
        (fun _ _ _ => le_refl 0)
    exact (SessOK.bind (Qb := Qd) hget
      (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ _)
        (SessOK.bind (Qb := fun ρ' y => Qd (envTl ρ') y) hMidL hret))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hInner := sessOK_of_cm_eq hw0 C encT (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl)
    (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
      (W := slotSiteD ℓ Pt C encT w hw0 n)
      (b := .and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
        (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
      (Bb := 0)
      (fun _ _ _ => ⟨by dsimp only [exprFitsW]; exact ⟨⟨trivial, h1Fit⟩, ⟨hkFit, trivial⟩⟩,
        le_refl 0⟩) hRight hLeft)
  exact (sessOK_ite_max (w := w) (enc := aEnc ℓ Pt)
    (W := slotSiteD ℓ Pt C encT w hw0 n)
    (b := .eqN (.fst (.fst (.var .zero))) (.nat (k + 1))) (Bb := 0)
    (fun _ _ _ => ⟨by dsimp only [exprFitsW]; exact ⟨trivial, hk1Fit⟩, le_refl 0⟩)
    hExt hInner).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem slotLiftC_slotRedHandleC_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy)) :
    slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)) =
    .caseSum (.var (.succ .zero))
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) := by
  have hscH : slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR) =
    .caseSum (.var (.succ .zero))
      (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))
      (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))) := rfl
  exact (congrArg (slotLiftC hw0 C encT) hscH).trans (slotLiftC_caseSum_qFree hw0 C encT _ _ _ rfl)

private theorem slotLiftC_slotRedEncC_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (encR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    {Γ : List (Ty (saltWireSig Pt ℓ))} :
    slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ))) =
    .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
      (slotLiftC hw0 C encT (.bind (.bind (.ret (.var .zero))
          (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))
        (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))))))
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
          (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
        (slotLiftC hw0 C encT (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero)))
              (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                  (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))))
        (slotLiftC hw0 C encT (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotCompileC C ℓ encT idOf (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ)))
            (.ret (.pair (.inl (.fst (.var .zero)))
              (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.snd (.var (.succ (.succ (.succ .zero)))))))))))) :=
  (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl).trans
    (congrArg _ (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl))

private theorem slotLiftCOpq_slotRedHandleC_eq {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy)) :
    slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)) =
    .caseSum (.var (.succ .zero))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) := by
  dsimp only [slotLiftCOpq]
  exact slotLiftC_slotRedHandleC_eq hw0 C encT idOf k encL decL encR decR

section SaltTightHandle

attribute [local irreducible] slotLiftCOpq slotCompileC slotCompileE

/-- Generic `capFs`-tight `slotRedHandleC` `SessOK` theorem using `slotLiftCOpq`
(`ReducibilityHints.regular`) so the C++ kernel checks head congruence in `O(1)`. -/
private theorem slotLiftCOpq_slotRedHandleC_cap_ok {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ) (hk : k + 1 < 2 ^ 32)
    (InvL0 InvL1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy).denote → Prop)
    (InvR0 InvR1 : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy).denote → Prop)
    (hML : ∀ s, InvL0 s → InvL1 s) (hMR : ∀ s, InvR0 s → InvR1 s)
    (encL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy))
    {BeL BeR BdL BdR : ℕ}
    (hEncL : SessOK (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
            (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvL0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvL1 y.2 ∧ (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
      BeL)
    (hEncR : SessOK (t := .prod (.opt wireSaltCtT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT PlainT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
            (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvR0 (envHd ρ) ∧ SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ)).1)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvR1 y.2 ∧ (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
      BeR)
    (hDecL : SessOK (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
            (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvL0 (envHd ρ) ∧ SlotAdBound (capFs ℓ n) (envHd (envTl ρ)).1 ∧
        WireSaltCtBound (capFs ℓ n) (envHd (envTl ρ)).2)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvL1 y.2) BdL)
    (hDecR : SessOK (t := .prod (.opt PlainT) (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy :: .prod slotAdT wireSaltCtT ::
          .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
            (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        InvR0 (envHd ρ) ∧ SlotAdBound (capFs ℓ n) (envHd (envTl ρ)).1 ∧
        WireSaltCtBound (capFs ℓ n) (envHd (envTl ρ)).2)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))))
      (fun _ y => InvR1 y.2) BdR)
    (t : (SlotG Pt ℓ).Domain) (htP : sessSlotQPred ℓ n t)
    (s : (Ty.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))).denote)
    (hsL : ∀ i, InvL0 (s.1 i)) (hsR : ∀ i, InvR0 (s.2 i)) :
    SessOK (t := .prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
          (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
          (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
          mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]) =>
        ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)))
      (fun _ y => (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ SlotRespOK ℓ t y.1)
      (max (max (10000 * ℓ + 2 ^ 30) (max BeR BeL))
        (max (97 * LinkSlices.sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20) (max BdR BdL))) := by
  refine sessOK_of_eq hw0 C encT
    (slotLiftCOpq_slotRedHandleC_eq hw0 C encT idOf k encL decL encR decR) ?_
  let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  let Γ_tail : List (Ty (atomicSig ℓ Pt)) :=
    .prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)) ::
    mapPureCtx (swBaseTy (Pt := Pt) (ℓ := ℓ)) Γ_q
  let tOutH : Ty (atomicSig ℓ Pt) := .prod (slotOtccaCodec ℓ Pt).R
    (.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy)))
  let QH : tOutH.denote → Prop := fun y =>
    (∀ i, InvL1 (y.2.1 i)) ∧ (∀ i, InvR1 (y.2.2 i)) ∧ SlotRespOK ℓ t y.1
  have hEncArm := (sessOK_to_opq hw0 C encT (slotLiftC_slotRedEncC_ok (slTy := slTy) (srTy := srTy)
    hWin hw0 hℓ C encT idOf k hk InvL0 InvL1 InvR0 InvR1 hML hMR encL encR
    (Γ := Γ_q) (sessOK_of_opq hw0 C encT hEncL) (sessOK_of_opq hw0 C encT hEncR))).conseq
    (P' := fun ρ' : Env (slotAdT.prod PlainT :: Γ_tail) =>
      (envTl ρ' = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
      (∃ t0, t = .inl t0 ∧ envHd ρ' = (slotAdV t0.1, t0.2)))
    (Q' := fun _ y => QH y)
    (fun ρ' ⟨hρ, t0, ht, hhd⟩ => by
      subst ht
      have hsEq : envHd (envTl ρ') = s := congrArg envHd hρ
      have hqf0 : slotQueryFit ℓ n (.inl t0) := htP.1
      refine ⟨fun i => hsEq.symm ▸ hsL i, fun i => hsEq.symm ▸ hsR i, ?_, ?_⟩
      · rw [hhd]; exact slotQueryFit_enc_bound t0.1 t0.2 hqf0
      · rw [hhd]
        change (BitCodec.encode (slotAdOfV (slotAdV t0.1), t0.2)).length ≤ sessSendMaxSlot ℓ
        rw [slotAdOfV_slotAdV]
        have hp0 : (t0.1, t0.2) = t0 := rfl
        rw [hp0]
        have hlen := encode_sum_inl_len
          (α := (ℕ × (CryptoGames.SM.Construction.Header Pt ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) × Plain ℓ)
          (β := (ℕ × (CryptoGames.SM.Construction.Header Pt ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) ×
            LibsignalCiphertextWithSalt32) t0
        dsimp only [slotQueryFit] at hqf0; omega)
    (fun _ y ⟨_, t0, ht, _⟩ ⟨hL, hR, o, ho, hlen⟩ => by
      subst ht; dsimp only [QH]; rw [ho]; exact ⟨hL, hR, hlen⟩)
    le_rfl
  have hDecArm := (sessOK_to_opq hw0 C encT (slotLiftC_slotRedDecC_cap_ok (slTy := slTy) (srTy := srTy)
    hWin hw0 hℓ C encT idOf (capFs ℓ n) k hk InvL0 InvL1 InvR0 InvR1 hML hMR decL decR
    (Γ := Γ_q) (sessOK_of_opq hw0 C encT hDecL) (sessOK_of_opq hw0 C encT hDecR))).conseq
    (P' := fun ρ' : Env (slotAdT.prod wireSaltCtT :: Γ_tail) =>
      (envTl ρ' = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ∧
      (∃ t0, t = .inr t0 ∧ envHd ρ' = (slotAdV t0.1, wireSaltCtV t0.2)))
    (Q' := fun _ y => QH y)
    (fun ρ' ⟨hρ, t0, ht, hhd⟩ => by
      subst ht
      have hsEq : envHd (envTl ρ') = s := congrArg envHd hρ
      have hbd := slotPairFit_dec_bounds t0.1 t0.2 htP
      refine ⟨fun i => hsEq.symm ▸ hsL i, fun i => hsEq.symm ▸ hsR i, ?_, ?_, ?_⟩
      · rw [hhd]; exact hbd.1
      · rw [hhd]; exact hbd.2.1
      · rw [hhd]; exact hbd.2.2)
    (fun _ y ⟨_, t0, ht, _⟩ ⟨hL, hR, o, ho⟩ => by
      subst ht; dsimp only [QH]; rw [ho]; exact ⟨hL, hR, trivial⟩)
    le_rfl
  have he : ∀ ρ : Env Γ_tail,
      ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil) →
      EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)) ρ ≤ 0 ∧
      (∀ x : (slotAdT.prod PlainT).denote,
        (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)).eval ρ = .inl x →
        ∃ t0, t = .inl t0 ∧ x = (slotAdV t0.1, t0.2)) ∧
      (∀ y : (slotAdT.prod wireSaltCtT).denote,
        (Expr.var (O := atomicFsOps ℓ Pt C encT) (.succ .zero)).eval ρ = .inr y →
        ∃ t0, t = .inr t0 ∧ y = (slotAdV t0.1, wireSaltCtV t0.2)) := by
    intro ρ hρ _
    refine ⟨trivial, le_refl 0, ?_, ?_⟩
    · intro x hx; subst hρ
      cases t with
      | inl t0 => exact ⟨t0, rfl, Sum.inl.inj hx.symm⟩
      | inr t0 =>
        have hx' : (Sum.inr (slotAdV t0.1, wireSaltCtV t0.2) :
            (slotAdT.prod PlainT).denote ⊕ (slotAdT.prod wireSaltCtT).denote) = .inl x := hx
        cases hx'
    · intro y hy; subst hρ
      cases t with
      | inl t0 =>
        have hy' : (Sum.inl (slotAdV t0.1, t0.2) :
            (slotAdT.prod PlainT).denote ⊕ (slotAdT.prod wireSaltCtT).denote) = .inr y := hy
        cases hy'
      | inr t0 => exact ⟨t0, rfl, Sum.inr.inj hy.symm⟩
  exact (sessOK_caseSum_max (w := w) (enc := aEnc ℓ Pt)
    (W := slotSiteD ℓ Pt C encT w hw0 n) (Γ := Γ_tail) (e := .var (.succ .zero)) (Be := 0)
    (Qa := fun _ x => ∃ t0, t = .inl t0 ∧ x = (slotAdV t0.1, t0.2))
    (Qb := fun _ y => ∃ t0, t = .inr t0 ∧ y = (slotAdV t0.1, wireSaltCtV t0.2))
    (Q := fun _ y => QH y) he hEncArm hDecArm).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem slotSaltRed_tight_budget_le {ℓ n q qR : ℕ} (hqR_le : qR ≤ fsQ q) :
    max (max (10000 * ℓ + 2 ^ 30)
        (max (qR * 2 ^ 16 + 40000 * ℓ + 2 ^ 29) (40000 * ℓ + 2 ^ 29)))
      (max (97 * LinkSlices.sessQueryMaxSlot ℓ n + 1000 * ℓ + 2 ^ 20)
        (max (340 * capFs ℓ n + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28)
          (340 * capFs ℓ n + 3000 * ℓ + 2 ^ 28))) ≤
      fsSlotActualXS ℓ n q := by
  dsimp only [fsSlotActualXS, capFs, sessQueryMaxFs, LinkSlices.sessQueryMaxSlot]
  omega

/-- Tight `SessOK` step bound (`≤ fsSlotActualXS ℓ n q`) for `slotSaltRedProg.handle` under `sessSlotQPred`. -/
private theorem slotSaltRed_handle_tight_sessOK {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (k qR stepLeft : ℕ) (hk : k + 1 < 2 ^ 32) (hqR : qR < 2 ^ 32) (hstep : stepLeft < qR)
    (hqR_le : qR ≤ fsQ q)
    (t : (SlotG Pt ℓ).Domain) (htP : sessSlotQPred ℓ n t)
    (s : (Ty.prod (.tbl (FsSimSlotStep.ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote)
    (hs : SlotSaltReach qR (stepLeft + 1) s) :
    SessOK (t := .prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (FsSimSlotStep.ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))))
      w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod (.tbl (FsSimSlotStep.ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt)),
          (slotOtccaCodec ℓ Pt).Q] =>
        ρ = .cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k
          (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
          (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR (Γ := Γ)))))
      (fun _ y => SlotSaltReach qR stepLeft y.2 ∧ SlotRespOK ℓ t y.1)
      (fsSlotActualXS ℓ n q) := by
  let b0 := qR - (stepLeft + 1)
  have hbEq : b0 + 1 = qR - stepLeft := by dsimp only [b0]; omega
  have hb32 : b0 + 1 < 2 ^ 32 := by dsimp only [b0]; omega
  have hEncL := (sessOK_to_opq hw0 C encT (slotLiftC_otImplEncC_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf
    (Γ := [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)),
      (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))).conseq
    (Q' := fun _ (y : (Ty.prod (.opt wireSaltCtT) (FsSimSlotStep.ostAT ℓ Pt)).denote) =>
      OstSlotOK y.2 ∧ (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    (fun _ h => h)
    (fun _ (y : (Ty.prod (.opt wireSaltCtT) (FsSimSlotStep.ostAT ℓ Pt)).denote) _ hy =>
      ⟨hy.1, enc_opt_len_le_of_wireSaltCtBound y.1 hy.2⟩) le_rfl
  have hEncR := (sessOK_to_opq hw0 C encT (slotLiftC_slotSaltEncC_false_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf qR b0 hqR hb32
    (Γ := [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)),
      (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))).conseq
    (Q' := fun _ (y : (Ty.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)).denote) =>
      SaltSlotOK (qR - stepLeft) y.2 ∧
      (BitCodec.encode (y.1.map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
    (fun _ h => h)
    (fun _ (y : (Ty.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)).denote) _ hy =>
      ⟨hbEq ▸ hy.1, enc_opt_len_le_of_wireSaltCtBound y.1 hy.2⟩) le_rfl
  have hDecL := sessOK_to_opq hw0 C encT (slotLiftC_otImplDecC_cap_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (capFs ℓ n) (capFs_le_sessQueryMaxSlot ℓ n)
    (Γ := [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)),
      (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))
  have hDecR := (sessOK_to_opq hw0 C encT (slotLiftC_slotSaltDecC_cap_ok (Pt := Pt) (ℓ := ℓ) (n := n)
    hWin hw0 hPtLe hPtEq hℓ hW C encT idOf (capFs ℓ n) (capFs_le_sessQueryMaxSlot ℓ n)
    false false qR b0 hqR hb32
    (Γ := [.prod (.tbl (ostTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)),
      (CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]))).conseq
    (Q' := fun _ (y : (Ty.prod (.opt PlainT) (saltSlotStAT ℓ Pt)).denote) =>
      SaltSlotOK (qR - stepLeft) y.2)
    (fun _ h => h)
    (fun _ (y : (Ty.prod (.opt PlainT) (saltSlotStAT ℓ Pt)).denote) _ hy => hbEq ▸ hy) le_rfl
  have hMain := slotLiftCOpq_slotRedHandleC_cap_ok
    (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
    hWin hw0 hℓ C encT idOf k hk OstSlotOK OstSlotOK (SaltSlotOK b0) (SaltSlotOK (qR - stepLeft))
    (fun _ h => h) (fun _ h => saltSlotOK_mono (Nat.sub_le_sub_left (Nat.le_succ stepLeft) qR) h)
    (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
    (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ))
    (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
    (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR (Γ := Γ))
    (BeL := 40000 * ℓ + 2 ^ 29)
    (BeR := qR * 2 ^ 16 + 40000 * ℓ + 2 ^ 29)
    (BdL := 340 * capFs ℓ n + 3000 * ℓ + 2 ^ 28)
    (BdR := 340 * capFs ℓ n + 3000 * ℓ + qR * 2 ^ 16 + 2 ^ 28)
    hEncL hEncR hDecL hDecR t htP s hs.1 hs.2
  exact hMain.conseq (fun _ h => h)
    (fun _ (y : (Ty.prod (slotOtccaCodec ℓ Pt).R
        (.prod (.tbl (FsSimSlotStep.ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt)))).denote) _ hy =>
      ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩)
    (slotSaltRed_tight_budget_le hqR_le)

end SaltTightHandle

/-- Generic `PostStep` derivation from `SlotRespOK ℓ t r` for both `slotSaltRed` and `slotWireRed`. -/
private theorem postStep_of_slotRespOK {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    {ℓ w : ℕ} (hLaw : LawfulBitCodec Pt) (hℓ : ℓ < 10 ^ 6)
    (t : (SlotG Pt ℓ).Domain) (r : (slotOtccaCodec ℓ Pt).R.denote) (hr : SlotRespOK ℓ t r) :
    let outBits := (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits r
    outBits.length ≤ sessSlotAnsCap ℓ t ∧
    BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
      BitCodec.encode t ++ outBits := by
  rcases t with t0 | t0 <;> rcases r with o | o
  · dsimp only [SlotRespOK, fsSlotAnsCap] at hr
    have hbits : (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl o) =
        BitCodec.encode (o.map wireSaltCtOfV) := slotRTSer_bits_inl w o
    have hdecR : (gameOf (SlotG Pt ℓ)).decR (.inl t0)
        ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl o)) = o.map wireSaltCtOfV := by
      rw [hbits]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inl t0))
        (slotG_range_lawful hLaw (.inl t0)) default (o.map wireSaltCtOfV)
    refine ⟨?_, ?_⟩
    · rw [hbits]; dsimp only [sessSlotAnsCap]; exact hr
    · rw [hdecR, hbits]; exact slotG_sigma_split (.inl t0) (o.map wireSaltCtOfV)
  · exact hr.elim
  · exact hr.elim
  · have hbits : (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr o) = BitCodec.encode o :=
      slotRTSer_bits_inr w o
    have hdecR : (gameOf (SlotG Pt ℓ)).decR (.inr t0)
        ((slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inr o)) = o := by
      rw [hbits]
      exact @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inr t0))
        (slotG_range_lawful hLaw (.inr t0)) default o
    refine ⟨?_, ?_⟩
    · rw [hbits]
      dsimp only [sessSlotAnsCap]
      cases o with
      | none => rw [encode_option_none_len]; omega
      | some pm =>
          rw [encode_option_some_len, encode_vec8_length]
          omega
    · rw [hdecR, hbits]; exact slotG_sigma_split (.inr t0) o

private def compNoQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k => compNoQueriesB c && compNoQueriesB k
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d =>
    compNoQueriesB c && compNoQueriesB d
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compNoQueriesB b

private theorem queriesIn_of_noQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compNoQueriesB c = true → QueriesIn (fun _ => False) c := by
  intro Γ t c h
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact Bool.noConfusion h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compNoQueriesB, Bool.and_eq_true] at h
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem compQFit_of_noQueriesB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (hc : compNoQueriesB c = true := by rfl) (ρ : Env Γ) :
    compQFit A Q c ρ :=
  compQFit_of_queriesIn A Q (fun _ => False) (fun _ _ h => h.elim) c
    (queriesIn_of_noQueriesB c hc) ρ

private theorem queriesIn_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (U : I.Tag → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      QueriesIn U c → QueriesIn U (c.renameM ξ)
  | _, _, _, _, .ret _, _ | _, _, _, _, .sample _ _, _ => trivial
  | _, _, _, _, .query _ _, h => h
  | _, _, _, ξ, .bind _ _, h =>
      ⟨queriesIn_renameM_local U ξ _ h.1, queriesIn_renameM_local U (liftRen ξ) _ h.2⟩
  | _, _, _, ξ, .ite _ _ _, h =>
      ⟨queriesIn_renameM_local U ξ _ h.1, queriesIn_renameM_local U ξ _ h.2⟩
  | _, _, _, ξ, .caseOpt _ _ _, h =>
      ⟨queriesIn_renameM_local U ξ _ h.1, queriesIn_renameM_local U (liftRen ξ) _ h.2⟩
  | _, _, _, ξ, .caseSum _ _ _, h =>
      ⟨queriesIn_renameM_local U (liftRen ξ) _ h.1, queriesIn_renameM_local U (liftRen ξ) _ h.2⟩
  | _, _, _, ξ, .iter _ _ _, h | _, _, _, ξ, .findM _ _ _, h | _, _, _, ξ, .anyM _ _ _, h
  | _, _, _, ξ, .mapM _ _ _, h | _, _, _, ξ, .consumeFirstM _ _ _ _, h =>
      queriesIn_renameM_local U (liftRen ξ) _ h
  | _, _, _, ξ, .foldM _ _ _ _, h =>
      queriesIn_renameM_local U (liftRen (liftRen ξ)) _ h

private theorem queriesIn_compilePureComp_noQueries {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂)
    (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      QueriesIn (fun _ => False) c →
      QueriesIn (fun _ => False) (compilePureComp M c) := by
  intro Γ t c h
  induction c with
  | ret _ => trivial
  | sample s _ => exact ⟨trivial, queriesIn_renameM_local _ _ _ (hSamp s)⟩
  | query _ _ => exact h.elim
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      exact ih h

private theorem slotSwSampMacro_noQueries {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    ∀ s : (slotOtccaIface (Pt := Pt) C clampedProtoSignalCodec ℓ encT 1).smp.Samp,
      QueriesIn (fun _ => False) ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s)
  | .inl () | .inr (.base false) => queriesIn_of_noQueriesB _ rfl
  | .inr .bool | .inr (.index _) | .inr (.base true) => trivial

private theorem queriesIn_noQueries_slotCompileC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Γ : List (Ty (saltWireSig Pt ℓ))} {t : Ty (saltWireSig Pt ℓ)}
    (c : Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1) Γ t)
    (hc : compNoQueriesB c = true := by rfl) :
    QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf c) :=
  queriesIn_compilePureComp_noQueries (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
    (slotSwSampMacro_noQueries C encT idOf) c (queriesIn_of_noQueriesB c hc)

@[reducible] private def slotQDom (ℓ w n : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ g : (slotPadI ℓ Pt C encT w hw0).Tag, ((slotPadI ℓ Pt C encT w hw0).dom g).denote → Prop :=
  fun g x =>
    g.isLeft = true ∧
      match g, x with
      | .inl (.inr (.inr g₀)), x₀ =>
          sessSlotQPred ℓ n ((slotOtccaWireSurjR ℓ Pt w hw0).toQ g₀ x₀) ∧
          (BitCodec.encode ((slotOtccaWireSurjR ℓ Pt w hw0).toQ g₀ x₀)).length ≤ sessQueryMaxSlot ℓ n
      | _, _ => True

/-- Outgoing `compQFit` on `slotRedHandleC` whenever `encL`, `decL`, `encR`, `decR` make no
`OTCCATag` game queries and the incoming query `t` satisfies `Q_ok`. -/
private theorem compQFit_slotRedHandleC {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) {slTy srTy : Ty (saltWireSig Pt ℓ)} (k : ℕ)
    (encL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
      (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
      (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy))
    (hNoEL : ∀ {Γ}, QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf (encL (Γ := Γ))))
    (hNoDL : ∀ {Γ}, QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf (decL (Γ := Γ))))
    (hNoER : ∀ {Γ}, QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf (encR (Γ := Γ))))
    (hNoDR : ∀ {Γ}, QueriesIn (fun _ => False) (slotCompileC C ℓ encT idOf (decR (Γ := Γ))))
    (t : (SlotG Pt ℓ).Domain)
    (ht : sessSlotQPred ℓ n t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n)
    (s : (Ty.prod (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) slTy))
      (.tbl (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) srTy))).denote) :
    compQFit (fsSlotPadA ℓ Pt C encT w hw0 n) (slotQDom ℓ w n Pt hw0 C encT)
      (slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)))
      (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) := by
  let hI := slotOtccaWireSurjR ℓ Pt w hw0
  let I_pad := slotPadI ℓ Pt C encT w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n
  let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := slotQDom ℓ w n Pt hw0 C encT
  change compQFit A Q_dom _ _
  dsimp only [slotLiftCOpq]
  have hImp : ∀ g : I_pad.Tag, ∀ x, NoGameTag ℓ Pt C encT w hw0 g → Q_dom g x := by
    rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hN⟩
    · exact ⟨hL, trivial⟩
    · exact nomatch hs
    · exact hN.elim
    · exact Bool.noConfusion hL
  have hQFitNoGame : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ' t'),
      QueriesIn (fun _ => False) c → ∀ ρ : Env Γ', compQFit A Q_dom (slotLiftC hw0 C encT c) ρ :=
    fun c hc ρ => compQFit_of_queriesIn A Q_dom (NoGameTag ℓ Pt C encT w hw0) hImp _
      (queriesIn_noGame_slotLiftC hw0 C encT c hc) ρ
  let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  have hCase :
      slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
        (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL decL encR decR)) =
      .caseSum (.var (.succ .zero))
        (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
          (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ_q))))
        (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
          (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ_q)))) :=
    slotLiftC_caseSum_qFree hw0 C encT _ _ _ rfl
  rw [hCase]
  rcases t with ⟨a, pm⟩ | ⟨a, ct⟩
  · change compQFit A Q_dom
        (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
          (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ_q))))
        (.cons (slotAdV a, pm) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc (.inl (a, pm))) .nil)))
    have hEncEq :
        slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
          (slotRedEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 k encL encR (Γ := Γ_q))) =
        .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
          (slotLiftC hw0 C encT (.bind (.bind (.ret (.var .zero))
              (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))
            (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))))))
          (slotLiftC hw0 C encT (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
              (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
            (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
              (.bind (slotCompileC C ℓ encT idOf (encR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ_q)))
                (.ret (.pair (.inl (.fst (.var .zero)))
                  (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                    (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                      (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))))
            (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
              (.bind (slotCompileC C ℓ encT idOf (encL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ_q)))
                (.ret (.pair (.inl (.fst (.var .zero)))
                  (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                    (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                    (.snd (.var (.succ (.succ (.succ .zero)))))))))))) :=
      slotLiftC_ite_qFree hw0 C encT _ _ _ rfl
    rw [hEncEq]
    dsimp only [compQFit]
    split_ifs
    · dsimp only [slotLiftC, compWkTop1, reSampC, liftC, qFree, ↓reduceIte, Comp.inlR,
        Comp.renameM, Expr.renameM, compQFit, wireEval]
      refine ⟨⟨trivial, fun x0 hx0 => ?_⟩, fun _ _ => trivial⟩
      cases mem_gsupp_pure hx0
      refine ⟨rfl, ?_⟩
      change sessSlotQPred ℓ n (.inl (slotAdOfV (slotAdV a), pm)) ∧
        (BitCodec.encode (Sum.inl (slotAdOfV (slotAdV a), pm) : (SlotG Pt ℓ).Domain)).length ≤
          sessQueryMaxSlot ℓ n
      rw [slotAdOfV_slotAdV]
      exact ht
    · refine hQFitNoGame _ ?_ _
      exact ⟨⟨trivial, hNoER, trivial⟩, ⟨trivial, hNoEL, trivial⟩⟩
  · change compQFit A Q_dom
        (slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
          (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ_q))))
        (.cons (slotAdV a, wireSaltCtV ct) (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc (.inr (a, ct))) .nil)))
    have hDecEq :
        slotLiftC hw0 C encT (slotCompileC C ℓ encT idOf
          (slotRedDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 k decL decR (Γ := Γ_q))) =
        .ite (.eqN (.fst (.fst (.var .zero))) (.nat (k + 1)))
          (slotLiftC hw0 C encT (.bind (.bind (.ret (.var .zero))
              (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))
            (.ret (.pair (.inr (.var .zero)) (.var (.succ (.succ .zero)))))))
          (slotLiftC hw0 C encT (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
              (.not (.lt (.nat k) (.fst (.fst (.var .zero))))))
            (.bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
              (.bind (slotCompileC C ℓ encT idOf (decR (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ_q)))
                (.ret (.pair (.inr (.fst (.var .zero)))
                  (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
                    (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
                      (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))))))
            (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
              (.bind (slotCompileC C ℓ encT idOf (decL (Γ := .prod (.tbl slTy) (.tbl srTy) :: Γ_q)))
                (.ret (.pair (.inr (.fst (.var .zero)))
                  (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                    (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                    (.snd (.var (.succ (.succ (.succ .zero)))))))))))) :=
      slotLiftC_ite_qFree hw0 C encT _ _ _ rfl
    rw [hDecEq]
    dsimp only [compQFit]
    split_ifs
    · dsimp only [slotLiftC, compWkTop1, reSampC, liftC, qFree, ↓reduceIte, Comp.inlR,
        Comp.renameM, Expr.renameM, compQFit, wireEval]
      refine ⟨⟨trivial, fun x0 hx0 => ?_⟩, fun _ _ => trivial⟩
      cases mem_gsupp_pure hx0
      refine ⟨rfl, ?_⟩
      change sessSlotQPred ℓ n (.inr (slotAdOfV (slotAdV a), wireSaltCtOfV (wireSaltCtV ct))) ∧
        (BitCodec.encode (Sum.inr (slotAdOfV (slotAdV a), wireSaltCtOfV (wireSaltCtV ct)) :
          (SlotG Pt ℓ).Domain)).length ≤ sessQueryMaxSlot ℓ n
      rw [slotAdOfV_slotAdV, wireSaltCtOfV_wireSaltCtV]
      exact ht
    · refine hQFitNoGame _ ?_ _
      exact ⟨⟨trivial, hNoDR, trivial⟩, ⟨trivial, hNoDL, trivial⟩⟩

end TightDecAndQFit

/-! ## §3. Runtime Bundles for Fallback (`¬ hm_le`), Active `slotSaltRed`, & Active `slotWireRed` -/

section RuntimeBundles

attribute [local irreducible] gsupp defaultIdKey CryptoGames.Ratchet.LibsignalInst.lIds
  CryptoGames.HMAC.keyToBytes32

/-- Common runtime obligation bundle consumed by the unified `SlotG → SlotG` closer. -/
private def SlotRuntimeBundle (ℓ w n_red q : ℕ) (Pt : Type)
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (R_dyn : CostedReduction (atomicFsOps ℓ Pt C encT)
      (slotPadI ℓ Pt C encT w hw0) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool) : Prop :=
  let I_pad := slotPadI ℓ Pt C encT w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
  let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
    sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
  (R_dyn.init.cost ≤ C_max ∧ R_dyn.handle.cost ≤ C_max ∧ R_dyn.finish.cost ≤ C_max) ∧
  (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.init) ∧
   LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
   LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.finish)) ∧
  (R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
   R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
   R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 32 ∧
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
      compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) ∧
    (∀ xIn, compQFit A (slotQDom ℓ w n_red Pt hw0 C encT) R_dyn.init (.cons xIn .nil)) ∧
    (∀ xIn k t s, k < fsQ q → Q_ok t → Reach xIn (k + 1) s →
      compQFit A (slotQDom ℓ w n_red Pt hw0 C encT) R_dyn.handle
        (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ xIn k s b, k ≤ fsQ q → Reach xIn k s →
      compQFit A (slotQDom ℓ w n_red Pt hw0 C encT) R_dyn.finish (.cons s (.cons b .nil)))

private theorem slotRuntimeBundle_congr {ℓ w n_red q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {R₁ R₂ : CostedReduction (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool}
    (hEq : R₁ = R₂) (h : SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT R₂) :
    SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT R₁ := by
  subst hEq; exact h

private theorem mkSlotLayoutOK {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) {qep q : ℕ}
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ' t'),
      compNodes cm ≤ 4680 →
      LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (compReq (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red) cm) := by
  have _ := hPtFixed; have _ := hℓ; have _ := hWRAM
  intro hw0 Γ' t' cm hnd
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hWin.1 C encT
  have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT
  have hr := compReq_le_nodes (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red)
    (by decide : 4 ≤ 7) hExtR hExtRC cm
  exact layoutOK_of_compReq_le (hr.trans (by omega))

private theorem mkSlotHandleLayoutOK {ℓ w n_red : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    ∀ {σ₀ : Ty (atomicSig ℓ Pt)}
      (cEnc : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
        [.prod slotAdT PlainT, σ₀, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]
        (.prod (slotOtccaCodec ℓ Pt).R σ₀))
      (cDec : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
        [.prod slotAdT wireSaltCtT, σ₀, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]
        (.prod (slotOtccaCodec ℓ Pt).R σ₀)),
      compNodes cEnc ≤ 3500 → compNodes cDec ≤ 3500 →
      LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (compReq (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red)
          (dynHandleWrap (.caseSum (.var (.succ .zero)) cEnc cDec))) := by
  intro hw0 σ₀ cEnc cDec hnE hnD
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  let I_pad := slotPadI ℓ Pt C encT w hw0
  have hExtR := fsEMF_extR7 (Pt := Pt) (ℓ := ℓ) hWin.1 C encT
  have hExtRC := slotEC_extRC7 (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 C encT
  let _ := I_pad; have _ := hExtRC
  refine layoutOK_of_compReq_le ?_
  have hr1 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.snd .v0 : Expr _ [σ₀.prod (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q] _)
  have hr2 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.v2 : Expr _ [IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q] _)
  have hr3 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.fst .v2 :
      Expr _ [(slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q] _)
  have hr4 := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.pair (.fst .v0) (.pair (.snd .v0) .v3) :
      Expr _ [((slotOtccaCodec ℓ Pt).R).prod σ₀, σ₀, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt,
        σ₀.prod (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q] _)
  have hrv := exprReq_le_nodes E (by decide : 4 ≤ 7) hExtR
    (Expr.var (ren3 (a := σ₀) (b := (slotOtccaCodec ℓ Pt).Q) (c := IdsT ℓ Pt)
        (Γ := [σ₀.prod (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q]) (.succ .zero)) :
      Expr _ [σ₀, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt, σ₀.prod (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q] _)
  dsimp only [exprNodes, Expr.v0, Expr.v2, Expr.v3] at hr1 hr2 hr3 hr4 hrv
  have hrE := compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC
    (cEnc.renameM (liftRen (ren3 (Γ := [σ₀.prod (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q]))))
  have hrD := compReq_le_nodes E EC (by decide : 4 ≤ 7) hExtR hExtRC
    (cDec.renameM (liftRen (ren3 (Γ := [σ₀.prod (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q]))))
  rw [compNodes_renameM] at hrE hrD
  dsimp only [dynHandleWrap, Expr.v0, Expr.v2, Expr.v3, Comp.renameM, Expr.renameM, compReq]
  change max 3 (max (exprReq E _ + 1) (max 3 (max (exprReq E _ + 1)
    (max 3 (max (exprReq E _ + 1) (max 3 (max (max 4 (max (exprReq E _ + 1)
      (max (compReq E EC _ + 3) (compReq E EC _ + 3))) + 1) (exprReq E _ + 2)) + 2)) + 2)) + 2)) ≤ 32764
  omega

private theorem slotNatFit60_to_natFieldsFit {ℓ w : ℕ} {Pt : Type}
    (hw64 : 64 ≤ w) (t : (SlotG Pt ℓ).Domain)
    (h60 : BankedSessionSpecs.slotNatFit60 t) :
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t := by
  have hw60 : 2 ^ 60 < 2 ^ w :=
    Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le (by decide : 60 < 64) hw64)
  rcases t with ⟨⟨i, ⟨ep, T?⟩, pn, pq, salt, addrs⟩, _⟩ | ⟨⟨i, ⟨ep, T?⟩, pn, pq, salt, addrs⟩, _⟩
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

/-- Shared runtime bundle for the dummy fallback reduction (`m = 2 * (fsQ q + maxForwardJumps + 1) + 1`),
serving BOTH `slotSaltRed m` and `slotWireRed m` when `¬ (m ≤ 2 * (fsQ q + maxForwardJumps + 1))`. -/
private theorem dynFsSlotFallback_runtime_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_fb : CostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
        (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool :=
      ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩
    let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (elimDynRed (pureOpLiftFs ℓ Pt C encT) (liftStaticRed R_fb)))
    SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT R_dyn := by
  intro hw0 R_fb R_dyn_raw
  let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) (liftStaticRed R_fb)))
  refine slotRuntimeBundle_congr hw0 C encT
    (congrArg (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
      (reSampR_elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) (liftStaticRed R_fb))) ?_
  let I_pad := slotPadI ℓ Pt C encT w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  have hfin : GsuppFiniteAll _ _ :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  have hcI : R_dyn.init.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [fsLiftRest1_elimDynRed_init hw0 C encT (liftStaticRed R_fb)]
    refine (cost_dynInitWrap_le _).trans ?_
    dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC,
      liftC, liftE, guardQ, qFree]
    simp only [Bool.and_self, ↓reduceIte, Comp.inlR, Comp.cost, Expr.cost]
    omega
  have hcS : R_dyn.handle.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT (liftStaticRed R_fb)]
    refine (cost_dynHandleWrap_le _).trans ?_
    dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC,
      liftC, liftE, guardQ, qFree]
    simp only [Bool.and_self, ↓reduceIte, Comp.inlR, Comp.cost, Expr.cost]
    omega
  have hcF : R_dyn.finish.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT (liftStaticRed R_fb)]
    refine (cost_dynFinishWrap_le _).trans ?_
    dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC,
      liftC, liftE, guardQ, qFree, Comp.inlR, Comp.cost, Expr.cost]
    omega
  have hnI : compNodes R_dyn.init ≤ 4680 := by
    rw [fsLiftRest1_elimDynRed_init hw0 C encT (liftStaticRed R_fb)]
    refine (compNodes_dynInitWrap_le _).trans ?_
    dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC,
      liftC, liftE, guardQ, qFree]
    simp only [Bool.and_self, ↓reduceIte, Comp.inlR, compNodes, exprNodes]
    omega
  have hnS : compNodes R_dyn.handle ≤ 4680 := by
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT (liftStaticRed R_fb)]
    refine (compNodes_dynHandleWrap_le _).trans ?_
    dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC,
      liftC, liftE, guardQ, qFree]
    simp only [Bool.and_self, ↓reduceIte, Comp.inlR, compNodes, exprNodes]
    omega
  have hnF : compNodes R_dyn.finish ≤ 4680 := by
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT (liftStaticRed R_fb)]
    refine (compNodes_dynFinishWrap_le _).trans ?_
    dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC,
      liftC, liftE, guardQ, qFree, Comp.inlR, compNodes, exprNodes]
    omega
  have hqFb : ∀ wt : I_pad.Tag → ℕ,
      R_dyn.init.queries wt (fun _ => 0) = 0 ∧
      R_dyn.handle.queries wt (fun _ => 0) = 0 ∧
      R_dyn.finish.queries wt (fun _ => 0) = 0 := by
    intro wt
    refine ⟨(queries_fsLiftRest1_elimDynRed_init hw0 C encT wt (liftStaticRed R_fb)).trans ?_,
      (queries_fsLiftRest1_elimDynRed_handle hw0 C encT wt (liftStaticRed R_fb)).trans ?_,
      (queries_fsLiftRest1_elimDynRed_finish hw0 C encT wt (liftStaticRed R_fb)).trans ?_⟩ <;>
    · dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC,
        liftC, liftE, guardQ, qFree]
      simp only [Bool.and_self, ↓reduceIte, Comp.queries]
  refine ⟨⟨hcI, hcS, hcF⟩,
    ⟨mkSlotLayoutOK hWin hPtFixed hℓ hWRAM C encT _ hnI,
     mkSlotLayoutOK hWin hPtFixed hℓ hWRAM C encT _ hnS,
     mkSlotLayoutOK hWin hPtFixed hℓ hWRAM C encT _ hnF⟩,
    ⟨(hqFb _).1.le, (hqFb _).1.le, (hqFb _).2.1.le.trans (by decide),
      (hqFb _).2.1.le.trans (by decide), (hqFb _).2.2.le, (hqFb _).2.2.le⟩, ?_⟩
  let Reach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop :=
    fun xIn _ s => s = ((), xIn.1)
  refine ⟨Reach, exactX A E EC R_dyn.init, exactX A E EC R_dyn.handle, exactX A E EC R_dyn.finish,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.init),
    fun xIn => ?_,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.handle),
    fun xIn k t s _ _ _ => ?_,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.finish),
    fun xIn k s b _ _ => ?_,
    fun xIn v hv => ?_,
    fun xIn k t s _ _ hR v hv => ?_,
    fun xIn hxIn => ?_,
    fun xIn k t s _ ht hR => ?_,
    fun xIn k s b _ hR => ?_,
    fun _ => compQFit_of_noQueriesB A _ R_dyn.init rfl _,
    fun _ _ _ _ _ _ _ => compQFit_of_noQueriesB A _ R_dyn.handle rfl _,
    fun _ _ _ _ _ _ => compQFit_of_noQueriesB A _ R_dyn.finish rfl _⟩
  · rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [fsLiftRest1_elimDynRed_init hw0 C encT (liftStaticRed R_fb)]
    exact (exactX_dynInitWrap_le hw0 C encT _ idA idB).trans (Nat.zero_le _)
  · rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    rcases s with ⟨st, ids⟩
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT (liftStaticRed R_fb)]
    exact (exactX_dynHandleWrap_le hw0 C encT _ st _ ids.1 ids.2).trans (Nat.zero_le _)
  · rcases s with ⟨st, ids⟩
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT (liftStaticRed R_fb)]
    exact (exactX_dynFinishWrap_le hw0 C encT _ st b ids.1 ids.2).trans (Nat.zero_le _)
  · rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [fsLiftRest1_elimDynRed_init hw0 C encT (liftStaticRed R_fb)] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynInitWrap hw0 C encT _ idA idB hv
    dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC,
      liftC, liftE, guardQ, qFree, Comp.inlR, wireEval] at hv0
    cases mem_gsupp_pure hv0
    rfl
  · rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    rcases hR with rfl
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT (liftStaticRed R_fb)] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap (σ₀ := .unit) hw0 C encT _ ()
      ((slotOtccaCodec ℓ Pt).qenc t) idA idB hv
    dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr, reSampC,
      liftC, liftE, guardQ, qFree, Comp.inlR, wireEval] at hv0
    cases mem_gsupp_pure hv0
    dsimp only [Expr.eval]
    have htime : 2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time (.inl none) + 5) ≤ fsOtherTS ℓ q :=
      slotRTSer_time_le (Pt := Pt) (ℓ := ℓ) (w := w) (q := q)
        (.inl ((0, (0, none), ⟨0#32, [], List.Vector.replicate 32 0#8, none⟩),
          List.Vector.replicate ℓ 0#8))
        (.inl none)
        (by dsimp only [SlotRespOK, fsSlotAnsCap, Option.map]; rw [encode_option_none_len]; omega)
    have hbits : (slotRTSer (ℓ := ℓ) (Pt := Pt) w).bits (.inl none) = [false] :=
      slotRTSer_bits_inl w none
    refine ⟨htime, ⟨?_, ?_⟩, rfl⟩
    · rw [hbits]
      simpa only [List.length_singleton] using sessSlotAnsCap_pos ℓ t
    · rw [hbits]
      rcases t with am | ac
      · have hdec : (gameOf (SlotG Pt ℓ)).decR (.inl am) [false] =
            (none : Option LibsignalCiphertextWithSalt32) :=
          @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inl am))
            (slotG_range_lawful hLaw (.inl am)) default none
        rw [hdec]
        exact slotG_sigma_split (.inl am) none
      · have hdec : (gameOf (SlotG Pt ℓ)).decR (.inr ac) [false] =
            (none : Option (Plain ℓ)) :=
          @nativeWire_decodeOut _ (OracleRangeCodec.codec (G := SlotG Pt ℓ) (.inr ac))
            (slotG_range_lawful hLaw (.inr ac)) default none
        rw [hdec]
        exact slotG_sigma_split (.inr ac) none
  · have _ := hxIn
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [fsLiftRest1_elimDynRed_init hw0 C encT (liftStaticRed R_fb)]
    exact compFitsW_dynInitWrap hWin.1 hw0 C encT _ idA idB ⟨trivial, trivial⟩
  · rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    rcases hR with rfl
    have hQin : slotQueryFit ℓ n_red t ∧
        natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
      ⟨ht.1.1, slotNatFit60_to_natFieldsFit hWin.1 t ht.1.2.1⟩
    have hqv := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT (liftStaticRed R_fb)]
    exact compFitsW_dynHandleWrap (σ₀ := .unit) hWin.1 hw0 C encT _ ()
      ((slotOtccaCodec ℓ Pt).qenc t) idA idB trivial hqv
      (by dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr,
            reSampC, liftC, liftE, guardQ, qFree, Comp.inlR, compFitsW]
          exact ⟨trivial, trivial⟩)
  · rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    rcases hR with rfl
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT (liftStaticRed R_fb)]
    exact compFitsW_dynFinishWrap (σ₀ := .unit) hWin.1 hw0 C encT _ () b idA idB trivial trivial
      (by dsimp only [R_fb, liftStaticRed, liftStaticC, liftStaticE, elimDynComp, elimDynExpr,
            reSampC, liftC, liftE, guardQ, qFree, Comp.inlR, compFitsW]
          trivial)

private theorem slotWire_hHandleEq_local {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w : ℕ} (hw0 : 0 < w) (C : Crypto) (idOf : Party → IdentityKey) (encT : Pt → PublicKey)
    (qR m : ℕ) :
    (Comp.inlR _ _
      (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl _)
        (reSampC (fsSampFn ℓ Pt w hw0)
          (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR m).handle)) :
      Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) _ _) =
    slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT idOf
      (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 (m / 2)
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false qR (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true qR (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true qR (Γ := Γ)))) := by
  have hRaw : slotRedHandleC (Pt := Pt) C clampedProtoSignalCodec ℓ encT idOf 1 1 (m / 2)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR)
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false qR)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true qR)
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true qR) =
      slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 (m / 2)
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 true false qR (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 true qR (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false true qR (Γ := Γ)) := rfl
  dsimp only [slotLiftCOpq, slotLiftC, slotCompileC, fsSlotWireRedAtomic, compilePureRed,
    castHandle, slotWireRedProg]
  exact congrArg (fun c => (Comp.inlR _ _ (liftC _ _ _ _ (reSampC _
    (compilePureComp (slotSwMacroBundle C ℓ encT idOf) c))) :
      Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) _ _)) hRaw

private theorem gsupp_slotPad_inlR {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (ReductionDsl.OpQuerySess.fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) C encT)
        (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))) Γ t)
    (ρ : Env Γ) :
    gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
        (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov) c) ρ) =
    gsupp _ (fun g x y => (fsSlotPadA ℓ Pt C encT w hw0 n_red) (.inl g) x y) (wireEval c ρ) :=
  gsupp_inlR_eq _ _ _ c ρ

private theorem gsupp_slotPad_inlR_fsCov {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ))
        (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))) Γ t)
    (ρ : Env Γ) :
    gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
        ReductionDsl.OpQueryPad.fsCov) c) ρ) =
    gsupp _ (fun g x y => (fsSlotPadA ℓ Pt C encT w hw0 n_red) (.inl g) x y) (wireEval c ρ) :=
  gsupp_inlR_eq _ _ _ c ρ

private theorem exactX_slotPad_inlR {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT)
      (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (ReductionDsl.OpQuerySess.fsTbl ℓ Pt (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)) C encT)
        (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))) Γ t)
    (ρ : Env Γ) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red)
      (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
        (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov) c) ρ =
    exactX (fun g x y => (fsSlotPadA ℓ Pt C encT w hw0 n_red) (.inl g) x y)
      (slotE ℓ Pt C encT w)
      (Computational.Proofs.WordRAM.Session.ElimDynTransferBase.unpadEC _ _
        (slotEC ℓ Pt C encT w hw0 n_red)) c ρ :=
  exactX_inlR_eq _ _ _ _ _ c ρ

private theorem slotUnpadA_gsuppFinite {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {ℓ w n_red : ℕ} (hw0 : 0 < w) (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (encT : Pt → PublicKey) :
    GsuppFiniteAll
      (withOpQ (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
        (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0)))
      (fun g x y => (fsSlotPadA ℓ Pt C encT w hw0 n_red) (.inl g) x y) := by
  refine gsupp_finite_of_ansFinite _ fun g _ => ?_
  rcases g with o | ⟨_, hs⟩ | g₀
  · exact (Computational.Proofs.WordRAM.Session.FsSim1Inst.fsCovPrimAns_finite o).subset
      fun _ hy => hy
  · exact nomatch hs
  · exact (Computational.Proofs.WordRAM.Session.FsSim1Inst.finite_of_layEnc_le hLaw _
      (slotOtccaCod_adm g₀) (fsSlotAnsCap ℓ g₀)).subset
      fun _ hy => hy

private theorem compFitsW_slotDynLift {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (ρ : Env Γ)
    (hStat : compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c))))
      ρ) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  have hTbl : ∀ p, (tbl ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false :=
    fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  have hStatU := (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R))
    (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
      (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
    w (aEnc ℓ Pt) A _ ρ).mp hStat
  have hDynU := compFitsW_liftC_elimDynComp (pureOpEmbFs ℓ Pt C encT) hWin I_R Emb tbl (noStbl I_R)
    hTbl (fun g x y => A (.inl g) x y) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c) ρ hStatU
  exact (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R))
    (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
      (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
    w (aEnc ℓ Pt) A
    (liftC I_R Emb tbl (noStbl I_R)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c)))
    (appendEnv ρ (.cons ((idA, idB) : (IdsT ℓ Pt).denote) .nil))).mpr hDynU

private theorem exactX_slotDynLift_raw_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hMax : maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0) c) = 0)
    (ρ : Env Γ) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red)
      (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c))))
      ρ := by
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  have hfinU : GsuppFiniteAll (withOpQ I_R Emb tbl (noStbl I_R)) (fun g x y => A (.inl g) x y) :=
    slotUnpadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n_red := n_red) hw0 hLaw C encT
  have hTbl : ∀ p, (tbl ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false :=
    fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  have hL := exactX_slotPad_inlR (n_red := n_red) hw0 C encT
    (liftC I_R Emb tbl (noStbl I_R)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c)))
    (appendEnv ρ (.cons (idA, idB) .nil))
  have hR := exactX_slotPad_inlR (n_red := n_red) hw0 C encT
    (liftC I_R Emb tbl (noStbl I_R)
      (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c)))
    ρ
  have h0 := exactX_liftC_elimDynComp_le (pureOpEmbFs ℓ Pt C encT) I_R Emb tbl (noStbl I_R)
    hTbl (fun g x y => A (.inl g) x y) hfinU E
    (Computational.Proofs.WordRAM.Session.ElimDynTransferBase.unpadEC _ _ EC)
    idA idB (reSampC (fsSampFn ℓ Pt w hw0) c) ρ
  rw [hMax, Nat.mul_zero, Nat.add_zero] at h0
  exact hL.trans_le (h0.trans hR.symm.le)

private theorem exactX_slotDynLift_le {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hMax : maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0) c) = 0)
    (ρ : Env Γ) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) ≤
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red)
      (slotLiftC hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) ρ := by
  have h0 := exactX_slotDynLift_raw_le (n_red := n_red) hw0 hLaw C encT idA idB c hMax ρ
  have hEq : exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red)
      (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c)))) ρ =
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red)
      (slotLiftC hw0 C encT (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)) ρ :=
    congrArg (fun x => exactX (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red)
      (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0)) x)) ρ)
      (reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm
  exact h0.trans hEq.le

private theorem sessOK_exactX_le {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ}
    (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {cm : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hOK : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P cm Q B)
    (ρ : Env Γ) (hp : P ρ) (hf : EnvFitsW w (aEnc ℓ Pt) ρ) :
    exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n) cm ρ ≤ B :=
  (exactX_le_dynX_slot (ℓ := ℓ) (n := n) hw0 C encT cm ρ).trans (hOK.dyn ρ hp hf)

private theorem comp_caseSum_inj {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b v : Ty S} {e₁ e₂ : Expr O Γ (.sum a b)}
    {l₁ l₂ : Comp O I (a :: Γ) v} {r₁ r₂ : Comp O I (b :: Γ) v}
    (h : Comp.caseSum e₁ l₁ r₁ = Comp.caseSum e₂ l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  ⟨eq_of_heq (Comp.caseSum.inj h).2.2.2.1, eq_of_heq (Comp.caseSum.inj h).2.2.2.2⟩

private theorem comp_ite_inj {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} {b₁ b₂ : Expr O Γ .bool}
    {c₁ c₂ d₁ d₂ : Comp O I Γ t}
    (h : Comp.ite b₁ c₁ d₁ = Comp.ite b₂ c₂ d₂) : c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨(Comp.ite.inj h).2.1, (Comp.ite.inj h).2.2⟩

private theorem comp_bind_inj {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t u : Ty S} {c₁ c₂ : Comp O I Γ t}
    {k₁ k₂ : Comp O I (t :: Γ) u}
    (h : Comp.bind c₁ k₁ = Comp.bind c₂ k₂) : c₁ = c₂ ∧ k₁ = k₂ :=
  ⟨eq_of_heq (Comp.bind.inj h).2.1, eq_of_heq (Comp.bind.inj h).2.2⟩

private theorem mem_gsupp_slotDynLift {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    (ρ : Env Γ) (v0 : t.denote)
    (hv : v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval
        (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
            ReductionDsl.OpQueryPad.fsCov)
          (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
            (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
            (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c))))
        (appendEnv ρ (.cons (idA, idB) .nil)))) :
    v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval
        (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
            (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
          (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
            (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
            (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c))))
        ρ) := by
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  have hTbl : ∀ p, (tbl ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false :=
    fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  have h1 := gsupp_slotPad_inlR_fsCov (n_red := n_red) hw0 C encT
    (liftC I_R Emb tbl (noStbl I_R)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c)))
    (appendEnv ρ (.cons (idA, idB) .nil))
  have h2 := wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) I_R Emb tbl (noStbl I_R)
    hTbl idA idB (reSampC (fsSampFn ℓ Pt w hw0) c) ρ
  have h3 := gsupp_slotPad_inlR (n_red := n_red) hw0 C encT
    (liftC I_R Emb tbl (noStbl I_R)
      (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c))) ρ
  exact (h1.trans ((congrArg (gsupp _ _) h2).trans h3.symm)) ▸ hv

private theorem mem_gsupp_slotDynLift_fsCov {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at)
    (ρ : Env Γ) (v0 : t.denote)
    (hv : v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval
        (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
            ReductionDsl.OpQueryPad.fsCov)
          (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
            (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
            (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c))))
        (appendEnv ρ (.cons (idA, idB) .nil)))) :
    v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval
        (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
            ReductionDsl.OpQueryPad.fsCov)
          (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
            (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
            (reSampC (fsSampFn ℓ Pt w hw0) c_at)))
        ρ) := by
  subst hInst
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  have hTbl : ∀ p, (tbl ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false :=
    fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  have h1 := gsupp_slotPad_inlR_fsCov (n_red := n_red) hw0 C encT
    (liftC I_R Emb tbl (noStbl I_R)
      (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c)))
    (appendEnv ρ (.cons (idA, idB) .nil))
  have h2 := wireEval_liftC_elimDynComp_eq (pureOpEmbFs ℓ Pt C encT) I_R Emb tbl (noStbl I_R)
    hTbl idA idB (reSampC (fsSampFn ℓ Pt w hw0) c) ρ
  have h3 := gsupp_slotPad_inlR_fsCov (n_red := n_red) hw0 C encT
    (liftC I_R Emb tbl (noStbl I_R)
      (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c))) ρ
  have h4 : gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          ReductionDsl.OpQueryPad.fsCov)
        (liftC I_R Emb tbl (noStbl I_R)
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c)))) ρ) =
    gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          ReductionDsl.OpQueryPad.fsCov)
        (liftC I_R Emb tbl (noStbl I_R)
          (reSampC (fsSampFn ℓ Pt w hw0)
            (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)))) ρ) :=
    congrArg (fun x => gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          ReductionDsl.OpQueryPad.fsCov)
        (liftC I_R Emb tbl (noStbl I_R) x)) ρ))
      (reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm
  exact (h1.trans ((congrArg (gsupp _ _) h2).trans (h3.symm.trans h4))) ▸ hv

private theorem mem_gsupp_slotDynLift_at {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at)
    (ρ : Env Γ) (v0 : t.denote)
    (hv : v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval
        (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
            ReductionDsl.OpQueryPad.fsCov)
          (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
            (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
            (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c))))
        (appendEnv ρ (.cons (idA, idB) .nil)))) :
    v0 ∈ gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval
        (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
            (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
          (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
            (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
            (reSampC (fsSampFn ℓ Pt w hw0) c_at)))
        ρ) := by
  subst hInst
  have hv0 := mem_gsupp_slotDynLift (n_red := n_red) hw0 C encT idA idB c ρ v0 hv
  have h4 : gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c)))) ρ) =
    gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
          (reSampC (fsSampFn ℓ Pt w hw0)
            (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c)))) ρ) :=
    congrArg (fun x => gsupp (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (wireEval (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0)) x)) ρ))
      (reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm
  exact h4 ▸ hv0

attribute [local irreducible] compFitsW

private theorem compFitsW_slotDynLift_fsCov {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at)
    (ρ : Env Γ)
    (hStat : compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          ReductionDsl.OpQueryPad.fsCov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
          (reSampC (fsSampFn ℓ Pt w hw0) c_at)))
      ρ) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT c) (appendEnv ρ (.cons (idA, idB) .nil)) := by
  subst hInst
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  have hStatU := (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R))
    (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ) ReductionDsl.OpQueryPad.fsCov)
    w (aEnc ℓ Pt) A _ ρ).mp hStat
  have hEqU : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c) =
      reSampC (fsSampFn ℓ Pt w hw0) (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) :=
    (reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm
  have hStatAdv : compFitsW w (aEnc ℓ Pt) A
      (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
        (liftC I_R Emb tbl (noStbl I_R)
          (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c)))) ρ :=
    (compFitsW_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R))
      (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
        (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
      w (aEnc ℓ Pt) A _ ρ).mpr
      (by rw [hEqU]; exact hStatU)
  exact compFitsW_slotDynLift hWin hw0 C encT idA idB c ρ hStatAdv

attribute [local semireducible] compFitsW

private theorem compQFit_slotDynLift_at {ℓ w n_red : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t)
    {c_at : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t}
    (hInst : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c = c_at)
    (ρ : Env Γ)
    (hStat : compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotQDom ℓ w n_red Pt hw0 C encT)
      (slotLiftCOpq hw0 C encT c_at) ρ) :
    compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotQDom ℓ w n_red Pt hw0 C encT)
      (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
          ReductionDsl.OpQueryPad.fsCov)
        (liftC (slotOtccaTargetIfaceR ℓ Pt w hw0) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
          (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0))
          (elimDynComp (pureOpLiftFs ℓ Pt C encT) (reSampC (fsSampFn ℓ Pt w hw0) c))))
      (appendEnv ρ (.cons (idA, idB) .nil)) := by
  subst hInst
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let Q_dom := slotQDom ℓ w n_red Pt hw0 C encT
  have hTbl : ∀ p, (tbl ((pureOpEmbFs ℓ Pt C encT).toOp p)).isSome = false :=
    fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  refine (compQFit_inlR_iff _ _ A Q_dom _ _).mpr ?_
  refine (compQFit_liftC_elimDynComp_iff (pureOpEmbFs ℓ Pt C encT) I_R Emb tbl (noStbl I_R) hTbl
    _ _ idA idB (reSampC (fsSampFn ℓ Pt w hw0) c) ρ).mpr ?_
  have hEqU : instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB (reSampC (fsSampFn ℓ Pt w hw0) c) =
      reSampC (fsSampFn ℓ Pt w hw0) (instDynComp (pureOpLiftFs ℓ Pt C encT) idA idB c) :=
    (reSampC_instDynComp (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) idA idB c).symm
  rw [hEqU]
  exact (compQFit_inlR_iff (withOpQ I_R Emb tbl (noStbl I_R))
    (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
      (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
    A Q_dom _ ρ).mp hStat

section SaltActiveBundle

attribute [local irreducible] wireEval compQFit

/-- Explicit field-separated mirror of `fsSlotSaltRedAtomicExt`, preventing WHNF unfolding of
`handle` whenever `.σ`, `.init`, or `.finish` is projected. -/
private def saltExtExplicit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (q m : ℕ) :
    CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool where
  σ := .prod (.tbl (FsSimSlotStep.ostAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
  init := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotSaltInitC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
      (if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q) (Γ := [.unit]))
  handle := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotRedHandleC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
      (otImplEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1)
      (otImplDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1)
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q))
      (slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false false (fsQ q)))
  finish := .ret (.var (.succ .zero))

private theorem fsSlotSaltRedAtomicExt_eq_explicit {ℓ q m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) :
    fsSlotSaltRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m = saltExtExplicit ℓ Pt C encT q m :=
  rfl

private theorem saltExtExplicit_inst_parts {ℓ q m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let L := pureOpLiftFs ℓ Pt C encT
    let R_ext := saltExtExplicit ℓ Pt C encT q m
    instDynComp L idA idB R_ext.init =
      slotCompileC C ℓ encT (idsOf idA idB)
        (slotSaltInitC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1
          (if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q)
          (Γ := [.unit])) ∧
    instDynComp L idA idB R_ext.handle =
      (slotCompileC C ℓ encT (idsOf idA idB)
        (slotRedHandleC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
          (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
          (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q) (Γ := Γ))) :
        Comp _ _ [R_ext.σ, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R R_ext.σ)) ∧
    instDynComp L idA idB R_ext.finish = .ret (.var (.succ .zero)) := by
  have hExtEq : dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m =
      saltExtExplicit ℓ Pt C encT q m := by
    simp only [dynFsSlotSaltRedExt, hℓ, hm_le, and_self, ↓reduceIte]
    exact fsSlotSaltRedAtomicExt_eq_explicit C encT
  have hInstAt : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (saltExtExplicit ℓ Pt C encT q m) =
      fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    have h0 := dynFsSlotSaltRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB (fsQ q) m
    rw [hExtEq] at h0; rw [h0]
    simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  have hp := costedRed_parts_eq (rIn := .unit) hInstAt
  exact ⟨hp.1, hp.2.1, rfl⟩

private theorem slotSalt_maxLIds_init {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (saltExtExplicit ℓ Pt C encT q m).init) = 0 :=
  maxLIdsC_reSampC_slotSw_b hw0 C encT _

private theorem slotSalt_maxLIds_handle {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (saltExtExplicit ℓ Pt C encT q m).handle) = 0 :=
  maxLIdsC_reSampC_slotSw_b hw0 C encT _

private theorem slotSalt_maxLIds_finish {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (saltExtExplicit ℓ Pt C encT q m).finish) = 0 :=
  rfl

private theorem dynFsSlotSaltRed_active_costs_nodes {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_ext := saltExtExplicit ℓ Pt C encT q m
    let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R_ext))
    let E := slotE ℓ Pt C encT w
    let EC := slotEC ℓ Pt C encT w hw0 n_red
    let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
    (R_dyn.init.cost ≤ C_max ∧ R_dyn.handle.cost ≤ C_max ∧ R_dyn.finish.cost ≤ C_max) ∧
    (LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.init) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) ∧
     LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.finish)) := by
  intro hw0 R_ext R_dyn E EC C_max
  let _ := (E, EC, C_max)
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  let id0 : IdentityKey := defaultIdKey
  obtain ⟨hInstInit0, hInstHdl0, hInstFin0⟩ :=
    saltExtExplicit_inst_parts hℓ hm_le C encT id0 id0
  have hMaxI : maxLIdsC (reSampC f R_ext.init) = 0 :=
    slotSalt_maxLIds_init (q := q) (m := m) hw0 C encT
  have hMaxH : maxLIdsC (reSampC f R_ext.handle) = 0 :=
    slotSalt_maxLIds_handle (q := q) (m := m) hw0 C encT
  have hMaxF : maxLIdsC (reSampC f R_ext.finish) = 0 :=
    slotSalt_maxLIds_finish (q := q) (m := m) hw0 C encT
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  have hCostI0 : (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.init))).cost ≤
      20 * (8000000 + 400 * fsQ q) + 20 := by
    refine (liftC_reSampC_inst_cost_le hw0 C encT id0 id0 R_ext.init _ hInstInit0).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 20 ?_) 20)
    refine (compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      swOpCU slotSwSC slotSwQC (swOpMacro_cost_le C ℓ encT _ hℓ)
      (slotSwSampMacro_cost_le C ℓ encT _ hℓ) (slotSwQueryMacro_cost_le C ℓ encT _ hℓ) _).trans ?_
    have hc1 : ReductionDsl.bits 1 = 1 := rfl
    dsimp only [slotSaltInitC, sampleSlotSeedC, emptySaltSlotStE, saltWireOps,
      Ops.sum, CryptoGames.OTCCA.Costed.otccaOps, slotOtccaIface, Iface.withSamp, Expr.v0,
      Expr.v1, compCostBound, exprCostBound, slotSwSC]
    simp only [hc1, hmfj]; split_ifs <;> omega
  have hCostH0 : (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.handle))).cost ≤
      20 * (5000000 + 200 * fsQ q) + 20 := by
    refine (liftC_reSampC_inst_cost_le hw0 C encT id0 id0 R_ext.handle _ hInstHdl0).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 20 ?_) 20)
    have hb1 := bits_le_qR_add_15 (show m / 2 ≤ fsQ q + 25002 by omega)
    have hb2 := bits_le_qR_add_15 (show m / 2 + 1 ≤ fsQ q + 25002 by omega)
    have hl1 : ∀ {Γ}, compCostBound swOpCU slotSwSC slotSwQC
        (otImplEncC (Pt := Pt) C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 (Γ := Γ)) ≤
          3000000 + 50 * fsQ q := by
      intro Γ; refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [otImplEncC, sampleSlotIdealC, isSomeE, encRE, saltWireOps, Ops.sum,
        CryptoGames.OTCCA.Costed.otccaOps, slotOtccaIface, Iface.withSamp, Expr.v0, Expr.v1,
        Expr.v2, Expr.v3, compCostBoundUB, exprCostBoundUB, swOpCU, slotSwSC]
      omega
    have hl2 : ∀ {Γ}, compCostBound swOpCU slotSwSC slotSwQC
        (otImplDecC (Pt := Pt) C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 (Γ := Γ)) ≤
          1000000 + 50 * fsQ q := by
      intro Γ; refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [otImplDecC, orE, eqChalSomeE, eqADE, eqCE, decRE, saltWireOps, Ops.sum,
        CryptoGames.OTCCA.Costed.otccaOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, compCostBoundUB,
        exprCostBoundUB, swOpCU]
      omega
    have hh := slotRedHandleC_cost_le (Pt := Pt) C ℓ encT (idsOf id0 id0) (m / 2) (fsQ q) hb1 hb2
      (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 (Γ := Γ))
      (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 (Γ := Γ))
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 false false (fsQ q) (Γ := Γ))
      hl1 hl2
      (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) false (fsQ q))
      (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) false false (fsQ q))
    exact (compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      swOpCU slotSwSC slotSwQC (swOpMacro_cost_le C ℓ encT _ hℓ)
      (slotSwSampMacro_cost_le C ℓ encT _ hℓ) (slotSwQueryMacro_cost_le C ℓ encT _ hℓ) _).trans hh
  have hCostF0 : (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.finish))).cost ≤ 100 := by
    refine (liftC_reSampC_inst_cost hw0 C encT id0 id0 R_ext.finish _ hInstFin0).le.trans ?_
    dsimp only [liftC, liftE, guardQ, qFree, Comp.cost, Expr.cost]
    omega
  have hcI : R_dyn.init.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    refine (cost_dynInitWrap_le _).trans ?_
    rw [cost_inlR]
    have hc := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.init)
    rw [hMaxI, Nat.mul_zero, Nat.add_zero] at hc
    exact (Nat.add_le_add_right (hc.trans hCostI0) 20).trans (by omega)
  have hcS : R_dyn.handle.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT R_ext]
    refine (cost_dynHandleWrap_le _).trans ?_
    rw [cost_inlR]
    have hc := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.handle)
    rw [hMaxH, Nat.mul_zero, Nat.add_zero] at hc
    exact (Nat.add_le_add_right (hc.trans hCostH0) 20).trans (by omega)
  have hcF : R_dyn.finish.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    refine (cost_dynFinishWrap_le _).trans ?_
    rw [cost_inlR]
    have hc := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.finish)
    rw [hMaxF, Nat.mul_zero, Nat.add_zero] at hc
    exact (Nat.add_le_add_right (hc.trans hCostF0) 20).trans (by omega)
  have hNodesI : compNodes R_dyn.init ≤ 4680 := by
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    refine (compNodes_dynInitWrap_le _).trans ?_
    rw [compNodes_inlR]
    have hn := compNodes_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.init)
    have hs : compNodes (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.init))) ≤ 100 := by
      rw [← reSampC_instDynComp, hInstInit0]
      refine (compNodes_liftC_le_tightCN _ _ tbl (fsTbl_postE_nodes (TEmbed.primL (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))) _).trans ?_
      refine (tightCN_reSampC (I := slotOtccaTargetIface ℓ Pt) tbl f _).le.trans ?_
      dsimp only [R_ext, saltExtExplicit, slotCompileC, slotSaltInitC, sampleSlotSeedC,
        emptySaltSlotStE, slotSwMacroBundle,
        compilePureComp, compilePureExpr, mapPureVar, mapPureCtx, mapTy, swBaseTy, ostTy,
        saltSlotStTy, CryptoGames.Ratchet.LibsignalInst.Costed.chalOptTy,
        CryptoGames.Ratchet.LibsignalInst.Costed.chalPairTy, slotAdTy, lctTy, slotAdT,
        FsSimSlotStep.ostAT, saltSlotStAT, BV256, derivedMsgKeysT, wireSaltCtT, PlainT, B, U64, BV128,
        slotOtccaTargetIface, Iface.withSamp, ReductionDsl.atomicBaseSamplers,
        compWkTop1, Expr.v0, Expr.v1, Expr.v2,
        Expr.v3, Comp.renameM, Expr.renameM, tightCN, tightEN, tightENP, Bool.and]
      simp only [↓reduceIte]
      omega
    exact (Nat.add_le_add_right (hn.trans (Nat.mul_le_mul_left 9 hs)) 30).trans (by omega)
  have hLayH : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) := by
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    let saltEncArm := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotRedEncC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
        (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := Γ))
        (Γ := Γ_q))
    let saltDecArm := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
      (slotRedDecC (slTy := ostTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
        C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
        (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false false (fsQ q) (Γ := Γ))
        (Γ := Γ_q))
    have hHdlEqS : R_dyn.handle = dynHandleWrap
        (.caseSum (.var (.succ .zero)) (slotDynLiftC hw0 C encT saltEncArm)
          (slotDynLiftC hw0 C encT saltDecArm)) :=
      fsLiftRest1_elimDynRed_handle hw0 C encT R_ext
    rw [hHdlEqS]
    have hArms := slotSw_four_dyn_arms_nodes (ℓ := ℓ) (q := q) (m := m) hw0 C encT
    exact mkSlotHandleLayoutOK hWin C encT _ _ hArms.1 hArms.2.1
  have hNodesF : compNodes R_dyn.finish ≤ 4680 := by
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    refine (compNodes_dynFinishWrap_le _).trans ?_
    rw [compNodes_inlR]
    have hn := compNodes_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.finish)
    have hs : compNodes (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.finish))) ≤ 50 := by
      rw [← reSampC_instDynComp, hInstFin0]
      dsimp only [reSampC, liftC, liftE, guardQ, qFree, compNodes, exprNodes]
      omega
    exact (Nat.add_le_add_right (hn.trans (Nat.mul_le_mul_left 9 hs)) 30).trans (by omega)
  exact ⟨⟨hcI, hcS, hcF⟩,
    ⟨mkSlotLayoutOK hWin hPtFixed hℓ hWRAM C encT _ hNodesI,
     hLayH,
     mkSlotLayoutOK hWin hPtFixed hℓ hWRAM C encT _ hNodesF⟩⟩

private theorem dynFsSlotSaltRed_active_queries {ℓ w q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let R_ext := saltExtExplicit ℓ Pt C encT q m
    let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R_ext))
    let I_pad := slotPadI ℓ Pt C encT w hw0
    R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
    R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
    R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 32 ∧
    R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 ∧
    R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
    R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
  intro R_ext R_dyn I_pad
  let id0 : IdentityKey := defaultIdKey
  obtain ⟨hInstInit0, hInstHdl0, hInstFin0⟩ :=
    saltExtExplicit_inst_parts hℓ hm_le C encT id0 id0
  have hqI1 : R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    rw [queries_fsLiftRest1_elimDynRed_init hw0 C encT _ R_ext]
    refine (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.init _ hInstInit0).trans ?_
    refine (compOpCount_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (nonPureFsOpW ℓ Pt C encT) swOpQB slotSwSampQB (fun _ => 0)
      (swOpMacro_exprOpCount_le C encT _) (slotSwSampMacro_compOpCount_le C encT _)
      (slotSwQueryMacro_compOpCount_le C encT _) _).trans ?_
    dsimp only [slotSaltInitC, sampleSlotSeedC, emptySaltSlotStE, srcCompOpB,
      exprOpCount, slotSwSampQB, Expr.v0, Expr.v1]
    simp only [Nat.add_zero]
    exact le_rfl
  have hqI2 : R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    rw [queries_fsLiftRest1_elimDynRed_init hw0 C encT _ R_ext,
      rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.init _ hInstInit0]
    refine (compilePureComp_queries_le_srcGameQ
      (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (slotSwSampMacro_queries_zero C encT _) (slotSwQueryMacro_queries_le C encT _) _).trans ?_
    dsimp only [slotSaltInitC, sampleSlotSeedC, srcGameQ]
    simp only [Nat.add_zero, Nat.mul_zero]
    exact le_rfl
  have hqS1 : R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 32 := by
    rw [queries_fsLiftRest1_elimDynRed_handle hw0 C encT _ R_ext]
    refine (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.handle _ hInstHdl0).trans ?_
    refine (compOpCount_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (nonPureFsOpW ℓ Pt C encT) swOpQB slotSwSampQB (fun _ => 0)
      (swOpMacro_exprOpCount_le C encT _) (slotSwSampMacro_compOpCount_le C encT _)
      (slotSwQueryMacro_compOpCount_le C encT _) _).trans ?_
    dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC,
      querySlotDecC, leE, isSlotChalSaltE, otImplEncC, otImplDecC, slotSaltEncC, slotSaltDecC,
      slotKeyOfC, sampleSlotMsgKeyC, sampleSlotIdealC, isSomeE, orE, eqChalSomeE, eqADE, eqCE,
      eqSaltE, saltOfE, encKE, decKE, encRE, decRE, saltWireOps, Ops.sum,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.wireOps,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
      srcCompOpB, exprOpCount, swOpQB, slotSwSampQB]
    simp only [Bool.false_eq_true, ↓reduceIte, exprOpCount, swOpQB]
    simp only [Nat.add_zero, Nat.mul_zero]
    omega
  have hqS2 : R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 := by
    rw [queries_fsLiftRest1_elimDynRed_handle hw0 C encT _ R_ext,
      rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.handle _ hInstHdl0]
    refine (compilePureComp_queries_le_srcGameQ
      (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (slotSwSampMacro_queries_zero C encT _) (slotSwQueryMacro_queries_le C encT _) _).trans ?_
    dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC,
      querySlotDecC, otImplEncC, otImplDecC, slotSaltEncC, slotSaltDecC, slotKeyOfC,
      sampleSlotMsgKeyC, sampleSlotIdealC, srcGameQ]
    simp only [Nat.add_zero, Nat.max_self]
    omega
  have hqF1 : R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    rw [queries_fsLiftRest1_elimDynRed_finish hw0 C encT _ R_ext]
    refine (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.finish _ hInstFin0).trans ?_
    exact le_rfl
  have hqF2 : R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    rw [queries_fsLiftRest1_elimDynRed_finish hw0 C encT _ R_ext,
      rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.finish _ hInstFin0]
    exact le_rfl
  exact ⟨hqI1, hqI2, hqS1, hqS2, hqF1, hqF2⟩

private theorem dynFsSlotSaltRed_active_congr {ℓ w q m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let R_ext := saltExtExplicit ℓ Pt C encT q m
    fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m)) =
    fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R_ext)) := by
  intro R_ext
  have hExtEq : dynFsSlotSaltRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext := by
    simp only [dynFsSlotSaltRedExt, hℓ, hm_le, and_self, ↓reduceIte]
    exact fsSlotSaltRedAtomicExt_eq_explicit C encT
  exact congrArg (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0))
    ((congrArg (reSampR (fsSampFn ℓ Pt w hw0))
      (congrArg (elimDynRed (pureOpLiftFs ℓ Pt C encT)) hExtEq)).trans
      (reSampR_elimDynRed (pureOpLiftFs ℓ Pt C encT) (fsSampFn ℓ Pt w hw0) R_ext))

private theorem dynFsSlotSaltRed_active_statOK {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let L := pureOpLiftFs ℓ Pt C encT
    let f := fsSampFn ℓ Pt w hw0
    let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
    let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
    let I_pad := slotPadI ℓ Pt C encT w hw0
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let R_ext := saltExtExplicit ℓ Pt C encT q m
    let N_init := if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q
    (∀ idA idB : IdentityKey,
      SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n_red)
        (fun ρ : Env [.unit] => ρ = .cons () .nil)
        (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _)
            (instDynComp L idA idB (reSampC f R_ext.init))) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _)
        (fun _ (y : Unit × R_ext.σ.denote) => SlotSaltReach (fsQ q) (fsQ q) y.2) (6 + N_init * 6)) ∧
    (∀ (idA idB : IdentityKey) (k : ℕ) (t : (SlotG Pt ℓ).Domain) (st : R_ext.σ.denote),
      k < fsQ q → sessSlotQPred ℓ n_red t → SlotSaltReach (fsQ q) (k + 1) st →
      SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n_red)
        (fun ρ : Env [R_ext.σ, (slotOtccaCodec ℓ Pt).Q] =>
          ρ = .cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
        (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _)
            (instDynComp L idA idB (reSampC f R_ext.handle))) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _)
        (fun _ (y : (slotOtccaCodec ℓ Pt).R.denote × R_ext.σ.denote) =>
          SlotSaltReach (fsQ q) k y.2 ∧ SlotRespOK ℓ t y.1)
        (fsSlotActualXS ℓ n_red q)) := by
  intro hw0 L f I_R Emb tbl I_pad A R_ext N_init
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : fsQ q < 2 ^ 32 := by omega
  have hk32 : m / 2 + 1 < 2 ^ 32 := by omega
  have hN_le : N_init ≤ fsQ q + 25001 := by dsimp only [N_init]; split_ifs <;> omega
  have hN64 : N_init + 2 < 2 ^ 64 := by omega
  refine ⟨fun idA idB => ?_, fun idA idB k t st hk htP hSR => ?_⟩
  · obtain ⟨hInstInit, _, _⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT idA idB
    have hInitEq : (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _)
          (instDynComp L idA idB (reSampC f R_ext.init))) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _) =
        slotLiftC hw0 C encT
          (slotCompileC C ℓ encT (idsOf idA idB)
            (slotSaltInitC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1
              N_init (Γ := [.unit]))) :=
      congrArg (fun x => (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _) x) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _))
        ((reSampC_instDynComp L f idA idB R_ext.init).symm.trans
          (congrArg (reSampC f) hInstInit))
    exact sessOK_of_cm_eq hw0 C encT hInitEq
      (slotLiftC_slotSaltInitC_ok (Pt := Pt) (ℓ := ℓ) (n := n_red) hWin hw0
        C encT (idsOf idA idB) N_init (fsQ q) hN64 (Γ := [.unit]))
  · obtain ⟨_, hInstHdl, _⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT idA idB
    have hHdlEq : (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _)
          (instDynComp L idA idB (reSampC f R_ext.handle))) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _) =
        slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT (idsOf idA idB)
          (slotRedHandleC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
            (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
            (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q) (Γ := Γ)))) :=
      congrArg (fun x => (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _) x) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _))
        ((reSampC_instDynComp L f idA idB R_ext.handle).symm.trans
          (congrArg (reSampC f) hInstHdl))
    exact sessOK_of_eq hw0 C encT hHdlEq
      (slotSaltRed_handle_tight_sessOK hWin hw0 hPtLe hPtEq hℓ hWRAM C encT
        (idsOf idA idB) (m / 2) (fsQ q) k hk32 hqR32 hk le_rfl t htP st hSR)

private theorem dynFsSlotSaltRed_active_qout {ℓ w n_red q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    (∀ xIn, compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotQDom ℓ w n_red Pt hw0 C encT)
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (elimDynRed (pureOpLiftFs ℓ Pt C encT)
          (reSampR (fsSampFn ℓ Pt w hw0) (saltExtExplicit ℓ Pt C encT q m)))).init
      (.cons xIn .nil)) ∧
    (∀ (idA idB : IdentityKey) (t : (SlotG Pt ℓ).Domain)
      (st : (saltExtExplicit ℓ Pt C encT q m).σ.denote),
      (sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red) →
      compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotQDom ℓ w n_red Pt hw0 C encT)
        (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
          (elimDynRed (pureOpLiftFs ℓ Pt C encT)
            (reSampR (fsSampFn ℓ Pt w hw0) (saltExtExplicit ℓ Pt C encT q m)))).handle
        (.cons (st, (idA, idB)) (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ s b, compQFit (fsSlotPadA ℓ Pt C encT w hw0 n_red) (slotQDom ℓ w n_red Pt hw0 C encT)
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (elimDynRed (pureOpLiftFs ℓ Pt C encT)
          (reSampR (fsSampFn ℓ Pt w hw0) (saltExtExplicit ℓ Pt C encT q m)))).finish
      (.cons s (.cons b .nil))) := by
  let R_ext := saltExtExplicit ℓ Pt C encT q m
  let I_pad := slotPadI ℓ Pt C encT w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let Q_dom : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop := slotQDom ℓ w n_red Pt hw0 C encT
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  refine ⟨fun ⟨⟨idA, idB⟩, ⟨⟩⟩ => ?_, fun idA idB t st ht => ?_, fun ⟨st, ⟨idA, idB⟩⟩ b => ?_⟩
  · obtain ⟨hInstInit, _, _⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT idA idB
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    refine compQFit_dynInitWrap hw0 C encT _ idA idB ?_
    refine (compQFit_inlR_iff _ _ A Q_dom _ _).mpr ?_
    refine (compQFit_liftC_elimDynComp_iff emb I_R Emb tbl (noStbl _) hTbl _ _ idA idB
      (reSampC f R_ext.init) (.cons () .nil)).mpr ?_
    refine (compQFit_inlR_iff (withOpQ I_R Emb tbl (noStbl _))
      (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
        (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
      A Q_dom _ _).mp ?_
    have hInitEq : (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _)
          (instDynComp L idA idB (reSampC f R_ext.init))) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _) =
        slotLiftC hw0 C encT
          (slotCompileC C ℓ encT (idsOf idA idB)
            (slotSaltInitC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1
              (if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q)
              (Γ := [.unit]))) :=
      congrArg (fun x => (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _) x) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _))
        ((reSampC_instDynComp L f idA idB R_ext.init).symm.trans
          (congrArg (reSampC f) hInstInit))
    rw [hInitEq]
    exact compQFit_of_queriesIn A _ (NoGameTag ℓ Pt C encT w hw0)
      (by rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hN⟩; exact ⟨hL, trivial⟩; exact nomatch hs; exact hN.elim; exact Bool.noConfusion hL)
      _ (queriesIn_noGame_slotLiftC hw0 C encT _ (queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)) _
  · obtain ⟨_, hInstHdl, _⟩ := saltExtExplicit_inst_parts hℓ hm_le C encT idA idB
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT R_ext]
    refine compQFit_dynHandleWrap hw0 C encT _ st ((slotOtccaCodec ℓ Pt).qenc t) idA idB ?_
    refine (compQFit_inlR_iff _ _ A Q_dom _ _).mpr ?_
    refine (compQFit_liftC_elimDynComp_iff emb I_R Emb tbl (noStbl _) hTbl _ _ idA idB
      (reSampC f R_ext.handle) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))).mpr ?_
    refine (compQFit_inlR_iff (withOpQ I_R Emb tbl (noStbl _))
      (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
        (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
      A Q_dom _ _).mp ?_
    have hHdlEq : (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _)
          (instDynComp L idA idB (reSampC f R_ext.handle))) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _) =
        slotLiftCOpq hw0 C encT (slotCompileC C ℓ encT (idsOf idA idB)
          (slotRedHandleC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
            (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
            (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
            (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q) (Γ := Γ)))) :=
      congrArg (fun x => (Comp.inlR _ _ (liftC I_R Emb tbl (noStbl _) x) :
          Comp (atomicFsOps ℓ Pt C encT) I_pad _ _))
        ((reSampC_instDynComp L f idA idB R_ext.handle).symm.trans
          (congrArg (reSampC f) hInstHdl))
    rw [hHdlEq]
    exact compQFit_slotRedHandleC hw0 C encT (idsOf idA idB) (m / 2)
      (fun {Γ} => otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
      (fun {Γ} => otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (Γ := Γ))
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false (fsQ q) (Γ := Γ))
      (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
      (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
      (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
      (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
      t ht st
  · rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    refine compQFit_dynFinishWrap hw0 C encT (slotDynLiftC hw0 C encT R_ext.finish) st b idA idB ?_
    exact compQFit_of_noQueriesB A _ _ rfl _

/-- Active (`m ≤ 2 * (fsQ q + maxForwardJumps + 1)`) runtime bundle for `dynFsSlotSaltRed`. -/
private theorem dynFsSlotSaltRed_active_bundle {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m))
    SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT R_dyn := by
  intro hw0 R_dyn_raw
  have hfin : GsuppFiniteAll _ _ :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  let I_pad := slotPadI ℓ Pt C encT w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  let R_ext := saltExtExplicit ℓ Pt C encT q m
  let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) I_R (elimDynRed L (reSampR f R_ext))
  refine slotRuntimeBundle_congr hw0 C encT (dynFsSlotSaltRed_active_congr hw0 hℓ C encT hm_le) ?_
  have hMaxI : maxLIdsC (reSampC f R_ext.init) = 0 :=
    slotSalt_maxLIds_init (q := q) (m := m) hw0 C encT
  have hMaxH : maxLIdsC (reSampC f R_ext.handle) = 0 :=
    slotSalt_maxLIds_handle (q := q) (m := m) hw0 C encT
  have hmfj : maxForwardJumps = 25000 := rfl
  let N_init := if isLookaheadHop m then fsQ q + (maxForwardJumps + 1) else fsQ q
  have hN_le : N_init ≤ fsQ q + 25001 := by dsimp only [N_init]; split_ifs <;> omega
  obtain ⟨hCosts, hLay⟩ :=
    dynFsSlotSaltRed_active_costs_nodes hWin hPtFixed hℓ hq32 hWRAM C encT hm_le
  have hQueries := dynFsSlotSaltRed_active_queries hw0 hℓ C encT hm_le
  obtain ⟨hInitStatOK, hStepStatOK⟩ :=
    dynFsSlotSaltRed_active_statOK (n_red := n_red) hWin hPtFixed hℓ hq32 hWRAM C encT hm_le
  obtain ⟨hQOutI, hQOutS, hQOutF⟩ :=
    dynFsSlotSaltRed_active_qout (n_red := n_red) hw0 hℓ C encT hm_le
  refine ⟨hCosts, hLay, hQueries, ?_⟩
  let DynReach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop :=
    fun xIn k s =>
      s.2 = xIn.1 ∧ k ≤ fsQ q ∧ ValFitsW w (aEnc ℓ Pt) R_ext.σ s.1 ∧ SlotSaltReach (fsQ q) k s.1
  have hQok_to_Qin : ∀ t : (SlotG Pt ℓ).Domain,
      sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red →
      slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
    fun t ⟨⟨hqf, h60, _⟩, _⟩ => ⟨hqf, slotNatFit60_to_natFieldsFit hWin.1 t h60⟩
  refine ⟨DynReach, exactX A E EC R_dyn.init, exactX A E EC R_dyn.handle, exactX A E EC R_dyn.finish, ?_⟩
  refine ⟨compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.init),
    fun xIn => ?_,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.handle),
    fun xIn k t s hk ht hR => ?_,
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.finish),
    fun _ _ s b _ _ => ?_,
    fun xIn v hv => ?_,
    fun xIn k t s hk ht hR v hv => ?_,
    fun xIn hxIn => ?_,
    fun xIn k t s hk ht hR => ?_,
    fun _ _ s b _ hR => ?_,
    hQOutI,
    fun xIn _ t s _ ht hR => ?_,
    fun _ _ s b _ _ => hQOutF s b⟩
  · -- `XI ≤ fsSlotActualXI q`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    refine (exactX_dynInitWrap_le (n_red := n_red) hw0 C encT _ idA idB).trans ?_
    have htr := exactX_slotDynLift_raw_le (n_red := n_red) hw0 hLaw C encT idA idB
      R_ext.init hMaxI (.cons () .nil)
    have hstat := sessOK_exactX_le hw0 C encT (hInitStatOK idA idB)
      (.cons () .nil) rfl ⟨trivial, trivial⟩
    dsimp only [fsSlotActualXI]
    exact htr.trans (hstat.trans (by omega))
  · -- `XS ≤ fsSlotActualXS ℓ n_red q`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; rcases s with ⟨st, ids⟩
    obtain ⟨hids, _, hstFit, hSR⟩ := hR; dsimp only at hids; subst hids
    have hQin := hQok_to_Qin t ht
    have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT R_ext]
    refine (exactX_dynHandleWrap_le (n_red := n_red) hw0 C encT _ st
      ((slotOtccaCodec ℓ Pt).qenc t) idA idB).trans ?_
    have htr := exactX_slotDynLift_raw_le (n_red := n_red) hw0 hLaw C encT idA idB
      R_ext.handle hMaxH (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
    have hstat := sessOK_exactX_le hw0 C encT (hStepStatOK idA idB k t st hk ht.1 hSR)
      _ rfl ⟨hstFit, hqvFit, trivial⟩
    exact htr.trans hstat
  · -- `XF ≤ fsSlotActualXF`
    rcases s with ⟨st, ids⟩
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    exact (exactX_dynFinishWrap_le (n_red := n_red) hw0 C encT _ st b ids.1 ids.2).trans
      (Nat.zero_le _)
  · -- `hInitReach`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynInitWrap hw0 C encT _ idA idB hv
    have hv0' := mem_gsupp_slotDynLift (n_red := n_red) hw0 C encT idA idB R_ext.init
      (.cons () .nil) v0 hv0
    have hOK := hInitStatOK idA idB
    exact ⟨rfl, le_rfl, (hOK.valFitsW rfl ⟨trivial, trivial⟩ hv0').2,
      hOK.post (.cons () .nil) rfl ⟨trivial, trivial⟩ v0 hv0'⟩
  · -- `hRtime`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; rcases s with ⟨st, ids⟩
    obtain ⟨hids, _, hstFit, hSR⟩ := hR; dsimp only at hids; subst hids
    have hQin := hQok_to_Qin t ht
    have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT R_ext] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap hw0 C encT _ st ((slotOtccaCodec ℓ Pt).qenc t) idA idB hv
    have hv0' := mem_gsupp_slotDynLift (n_red := n_red) hw0 C encT idA idB R_ext.handle
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) v0 hv0
    have hOK := hStepStatOK idA idB k t st hk ht.1 hSR
    have hEnv : EnvFitsW w (aEnc ℓ Pt) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) :=
      ⟨hstFit, hqvFit, trivial⟩
    obtain ⟨hSR', hResp⟩ := hOK.post _ rfl hEnv v0 hv0'
    have hv0Fit := (hOK.valFitsW rfl hEnv hv0').2
    exact ⟨slotRTSer_time_le t v0.1 hResp, postStep_of_slotRespOK hLaw hℓ t v0.1 hResp,
      ⟨rfl, Nat.le_of_lt hk, hv0Fit, hSR'⟩⟩
  · -- `hFitsI`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; have _ := hxIn
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    refine compFitsW_dynInitWrap hWin.1 hw0 C encT _ idA idB ?_
    exact compFitsW_slotDynLift hWin hw0 C encT idA idB R_ext.init (.cons () .nil)
      ((hInitStatOK idA idB).fits (.cons () .nil) rfl ⟨trivial, trivial⟩)
  · -- `hFitsS`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; rcases s with ⟨st, ids⟩
    obtain ⟨hids, _, hstFit, hSR⟩ := hR; dsimp only at hids; subst hids
    have hQin := hQok_to_Qin t ht
    have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT R_ext]
    refine compFitsW_dynHandleWrap hWin.1 hw0 C encT _ st ((slotOtccaCodec ℓ Pt).qenc t) idA idB hstFit hqvFit ?_
    exact compFitsW_slotDynLift hWin hw0 C encT idA idB R_ext.handle
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
      ((hStepStatOK idA idB k t st hk ht.1 hSR).fits _ rfl ⟨hstFit, hqvFit, trivial⟩)
  · -- `hFitsF`
    rcases s with ⟨st, ids⟩; obtain ⟨_, _, hstFit, _⟩ := hR
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    exact compFitsW_dynFinishWrap hWin.1 hw0 C encT _ st b ids.1 ids.2 hstFit trivial trivial
  · -- `hQOutS`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; rcases s with ⟨st, ids⟩
    obtain ⟨hids, _, _, _⟩ := hR; dsimp only at hids; subst hids
    exact hQOutS idA idB t st ht

attribute [local semireducible] wireEval compQFit

end SaltActiveBundle

private theorem bv128ToBytes16_op_ok_local {Pt : Type} [BitCodec Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (u : BitVec 128) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bv128ToBytes16 u + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 16) (toLEBytes 16 u) ∧
      (slotE ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u ≤ 2 ^ 16 := by
  have hlen : (toLEBytes 16 u).length = 16 := by simp [toLEBytes]
  have hio : (atomicPureOps ℓ Pt).ioW .bv128ToBytes16 u = 3 := by
    change 1 + (((toLEBytes 16 u).length + 31) / 32 + 1) = 3; rw [hlen]
  have hx := slotE_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT .bv128ToBytes16 rfl u
  have hc : (atomicPureOps ℓ Pt).cost .bv128ToBytes16 = 16 := rfl
  have hsz : compSz ℓ Pt w .bv128ToBytes16 u = (atomicPureOps ℓ Pt).ioW .bv128ToBytes16 u := rfl
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by rw [hio]; omega),
    fits_bytes_of_len hWin hℓ hW _ (by rw [hlen]; unfold LinkSlices.sessQueryMaxSlot; omega), ?_⟩
  rw [hc, hsz, hio] at hx; omega

private theorem bytesTakeK16_8_op_ok_local {Pt : Type} [BitCodec Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (bs : Bytes) (hbs : bs.length = 16) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) bs + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) (B 8) (bs.take 8) ∧
      (slotE ℓ Pt C encT w).opX (.inl (.bytesTakeK 16 8)) bs ≤ 2 ^ 16 := by
  have ht : (bs.take 8).length ≤ 8 := List.length_take_le 8 bs
  have hio : (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) bs ≤ 4 := by
    change ((bs.length + 31) / 32 + 1) + (((bs.take 8).length + 31) / 32 + 1) ≤ 4
    omega
  have hx := slotE_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT (.bytesTakeK 16 8) rfl bs
  have hc : (atomicPureOps ℓ Pt).cost (.bytesTakeK 16 8) = 24 := rfl
  have hsz : compSz ℓ Pt w (.bytesTakeK 16 8) bs =
      (atomicPureOps ℓ Pt).ioW (.bytesTakeK 16 8) bs := rfl
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega),
    fits_bytes_of_len hWin hℓ hW (bs.take 8) (by unfold LinkSlices.sessQueryMaxSlot; omega), ?_⟩
  rw [hc, hsz] at hx; omega

private theorem bytesToU64Le_op_ok_local {Pt : Type} [BitCodec Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (bs : Bytes) (hbs : bs.length ≤ 8) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bytesToU64Le bs + 1)) ∧
      ValFitsW w (aEnc ℓ Pt) U64 (AtomicPureOp.bytesToU64Le.eval ℓ Pt bs) ∧
      (slotE ℓ Pt C encT w).opX (.inl .bytesToU64Le) bs ≤ 2 ^ 16 := by
  have hio : (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs ≤ 3 := by
    change ((bs.length + 31) / 32 + 1) + 1 ≤ _; omega
  have hx := slotE_opX_le (Pt := Pt) (ℓ := ℓ) hWin.1 C encT .bytesToU64Le rfl bs
  have hc : (atomicPureOps ℓ Pt).cost .bytesToU64Le = 8 := rfl
  have hsz : compSz ℓ Pt w .bytesToU64Le bs = (atomicPureOps ℓ Pt).ioW .bytesToU64Le bs := rfl
  refine ⟨fits_opFitsK_of_headroom hWin hℓ hW (by omega), valFitsW_u64 hWin.1 _, ?_⟩
  rw [hc, hsz] at hx; omega

private theorem slotLiftC_sampleU64Comp_ok_local {Pt : Type} [BitCodec Pt] [Zero Pt]
    {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
      (slotLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT
        (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
        (Γ := Γ)))
      (fun _ _ => True) (2 ^ 18) := by
  let convE : Expr (atomicFsOps ℓ Pt C encT) (BV128 :: Γ) U64 :=
    opPure ℓ Pt C encT .bytesToU64Le
      (opPure ℓ Pt C encT (.bytesTakeK 16 8)
        (opPure ℓ Pt C encT .bv128ToBytes16 (.var .zero)))
  change SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n) P
    (.bind (Comp.sample (I := slotPadI ℓ Pt C encT w hw0) (UniformSamplerTag.base .bv128) .unit)
      (slotLiftE hw0 C encT convE))
    (fun _ _ => True) (2 ^ 18)
  have hsmp : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P
      (Comp.sample (I := slotPadI ℓ Pt C encT w hw0) (UniformSamplerTag.base .bv128) .unit)
      (fun _ _ => True) 6 :=
    (SessOK.sample (O := atomicFsOps ℓ Pt C encT) (I := slotPadI ℓ Pt C encT w hw0)
      (w := w) (enc := aEnc ℓ Pt) (A := fsSlotPadA ℓ Pt C encT w hw0 n)
      (W := slotSiteD ℓ Pt C encT w hw0 n)
      (UniformSamplerTag.base .bv128) (Expr.unit : Expr _ Γ .unit) (Be := 0) (Bs := 6)
      (fun _ _ _ => ⟨trivial, le_refl 0,
        (slotEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) hw0 C encT _ _).le⟩)
      (fun _ _ _ y _ => ⟨valFitsW_bv128 hWin.1 y, trivial⟩)).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  have hconv : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env (BV128 :: Γ) => P (envTl ρ') ∧ True)
      (slotLiftE hw0 C encT convE) (fun _ _ => True) (3 * 2 ^ 16) := by
    refine slotLiftE_ret_of_qFree hw0 C encT rfl (fun ρ' _ _ => ?_)
      (fun _ _ _ => trivial) (fun ρ' _ _ => ?_)
    · cases ρ' with
      | cons u _ =>
        have hlen16 : (toLEBytes 16 u).length = 16 := by simp [toLEBytes]
        have hlen8 : ((toLEBytes 16 u).take 8).length ≤ 8 := List.length_take_le 8 _
        have h1 := bv128ToBytes16_op_ok_local hWin hℓ hW C encT u
        have h2 := bytesTakeK16_8_op_ok_local hWin hℓ hW C encT (toLEBytes 16 u) hlen16
        have h3 := bytesToU64Le_op_ok_local hWin hℓ hW C encT ((toLEBytes 16 u).take 8) hlen8
        exact ⟨⟨⟨trivial, h1.2.1, h1.1⟩, h2.2.1, h2.1⟩, h3.2.1, h3.1⟩
    · cases ρ' with
      | cons u _ =>
        have hlen16 : (toLEBytes 16 u).length = 16 := by simp [toLEBytes]
        have hlen8 : ((toLEBytes 16 u).take 8).length ≤ 8 := List.length_take_le 8 _
        have h1 := (bv128ToBytes16_op_ok_local hWin hℓ hW C encT u).2.2
        have h2 := (bytesTakeK16_8_op_ok_local hWin hℓ hW C encT (toLEBytes 16 u) hlen16).2.2
        have h3 := (bytesToU64Le_op_ok_local hWin hℓ hW C encT ((toLEBytes 16 u).take 8) hlen8).2.2
        change ((0 + (slotE ℓ Pt C encT w).opX (.inl .bv128ToBytes16) u) +
          (slotE ℓ Pt C encT w).opX (.inl (.bytesTakeK 16 8)) (toLEBytes 16 u)) +
          (slotE ℓ Pt C encT w).opX (.inl .bytesToU64Le) ((toLEBytes 16 u).take 8) ≤
          3 * 2 ^ 16
        omega
  exact (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ _ => True) hsmp hconv).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

private theorem slotLiftC_sampleIdealComp_tail_ok_local {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : ptBitsOf Pt ≤ 512) (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey)
    (ct : Bytes) (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote)
    (hadB : SlotAdBound (sessSendMaxSlot ℓ) a) (hct : ct.length = 16 * nBlocks ℓ) :
    let sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
        Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ (.base b.sort) :=
      fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit
    let Γ₂ : List (Ty (atomicSig ℓ Pt)) := [U64, B 32, slotAdT]
    let aVar : Expr (atomicFsOps ℓ Pt C encT) Γ₂ slotAdT := .var (.succ (.succ .zero))
    let hdrE := lHeaderExpr ℓ Pt C encT aVar
    let serE := Expr.letE (.pair hdrE (.var (.succ .zero)))
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
    let retE : Expr (atomicFsOps ℓ Pt C encT) Γ₂ wireSaltCtT :=
      .pair (.pair serE (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT aVar)
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' : Env [B 32, slotAdT] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')) ∧
        9 * (envHd ρ').length + 1 ≤ 24 * ℓ + 2 ^ 16)
      (.bind (slotLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT sampU (Γ := [B 32, slotAdT])))
        (slotLiftE hw0 C encT retE))
      (fun _ out => WireSaltCtBound (24 * ℓ + 2 ^ 16) out)
      (10000 * ℓ + 2 ^ 29) := by
  have _ := a; have _ := hadB; have _ := hct
  intro sampU Γ₂ aVar hdrE serE retE
  let P1 : Env [B 32, slotAdT (ℓ := ℓ) (Pt := Pt)] → Prop := fun ρ' =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ')) ∧
    9 * (envHd ρ').length + 1 ≤ 24 * ℓ + 2 ^ 16
  let P2 : Env Γ₂ → Prop := fun ρ'' => P1 (envTl ρ'') ∧ True
  have hTag := slotLiftC_sampleU64Comp_ok_local (n := n) hWin hw0 hℓ hW C encT (P := P1)
  have hqHdr : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) hdrE = false := by
    dsimp only [hdrE, lHeaderExpr, qFree, opPure, opPtEncPk]; rw [qFree_pkLitExpr]; rfl
  have hqSer : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) serE = false := by
    dsimp only [serE, qFree]; rw [hqHdr]; simp
  have hHdr := slotLiftE_lHeaderExpr_ok hWin hw0 hPtLe hPtEq hℓ hW C encT
    (P := P2) aVar rfl (fun _ _ _ => ⟨trivial, le_refl 0⟩)
  have hCtVar : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2
      (slotLiftE hw0 C encT (.var (.succ .zero) : Expr _ Γ₂ (B 32)))
      (fun ρ'' ct0 => ct0 = envHd (envTl ρ'')) 0 :=
    slotLiftE_ret_of_qFree hw0 C encT rfl (fun _ _ _ => trivial)
      (fun _ _ _ => by simp only [Expr.eval, env_get_succ, env_get_zero])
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
        have haB := hp.1.1
        have hctB := hp.1.2
        have haEv : aVar.eval ρ'' = envHd (envTl (envTl ρ'')) := by
          simp only [aVar, Expr.eval, env_get_succ, env_get_zero]
        rw [h.2, h.1.1, h.1.2, haEv]
        exact ⟨hctB, haB.1, haB.2⟩)
      le_rfl
  have hWkEq : exprWkTop1 ℓ Pt C encT (Γ := Γ₂) (signalEncodeSerOnlyExpr ℓ Pt C encT) =
      (signalEncodeSerOnlyExpr ℓ Pt C encT).renameM
        (wkTop1Ren (Γ := Γ₂) (a := .prod wireSignalHdrT (B 32))) := by
    dsimp only [exprWkTop1]
    congr 1; funext _ v; cases v with | zero => rfl | succ u => exact nomatch u
  have hSer : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2
      (slotLiftE hw0 C encT serE)
      (fun _ ser => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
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
    exact SessOK.bind (b := B 32) (Qb := fun _ (ser : Bytes) => 9 * ser.length + 1 ≤ 24 * ℓ + 2 ^ 16)
      hHdrCt (hEnc.conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl)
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
  have hRet : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n)
      (slotSiteD ℓ Pt C encT w hw0 n) P2
      (slotLiftE hw0 C encT retE)
      (fun _ out => WireSaltCtBound (24 * ℓ + 2 ^ 16) out)
      ((((0 + 2 ^ 21) + 0) + (8000 * ℓ + 2 ^ 26) + 0) + 0) :=
    (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqSer]; simp)
      (slotLiftE_pair hw0 C encT (by dsimp only [qFree]; rw [hqSer]; simp) hSer hTagVar)
      hSaltVar).conseq
      (fun _ h => h) (fun _ _ _ hy => hy.1.1) le_rfl
  exact (SessOK.bind (Qa := fun _ _ => True) (Qb := fun _ out => WireSaltCtBound (24 * ℓ + 2 ^ 16) out)
    hTag hRet).conseq (fun _ h => h) (fun _ _ _ hy => hy) (by omega)

section WireActiveBundle

private theorem compXBSum_of_comp_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {A : AnsPred I}
    {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode O}
    {EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC O I}
    {Γ : List (Ty S)} {t : Ty S} {c₁ c₂ : Comp O I Γ t} {X : Env Γ → ℕ}
    (hEq : c₁ = c₂) (h : CompXBSum A E EC c₂ X) : CompXBSum A E EC c₁ X := by
  subst hEq; exact h

/-- Dynamic `CompXBSum` on `sampleIdealComp` over `slotPadI` (`≤ 1,210,000 * ℓ + 2 ^ 30`). -/
private theorem compXBSum_slot_sampleIdealComp {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtL : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) {Γ : List (Ty (atomicSig ℓ Pt))} :
    ∃ X : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ) → ℕ,
      CompXBSum (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n)
        (slotLiftC hw0 C encT (compWkTop1 (Γ := Γ) (sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit))))
        X ∧
      ∀ ρ : Env (slotAdT (ℓ := ℓ) (Pt := Pt) :: Γ),
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) →
        ValFitsW w (aEnc ℓ Pt) slotAdT (envHd ρ) →
        X ρ ≤ 1210000 * ℓ + 2 ^ 30 := by
  have hfin : GsuppFiniteAll _ _ :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n) hw0 hPtL C encT
  let samp128 : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [B 32, slotAdT] (.base .bv128) :=
    Comp.sample (I := slotPadI ℓ Pt C encT w hw0)
      (UniformSamplerTag.base AtomicBaseUnif.bv128) .unit
  have hsamp128 : CompXBSum (fsSlotPadA ℓ Pt C encT w hw0 n)
      (fsEMF0 ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n) samp128 (fun _ => 64) :=
    .sample _ _ _ fun _ => by
      have hs := slotEC_sampX_eq (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) hw0 C encT
        (UniformSamplerTag.base AtomicBaseUnif.bv128) ()
      change 0 + (slotEC ℓ Pt C encT w hw0 n).sampX
        (UniformSamplerTag.base AtomicBaseUnif.bv128) () ≤ 64
      omega
  obtain ⟨Xb, hBlocksSum0, hXb_le⟩ :=
    compXBSum_sampleIdealBlocksC C encT hWin.1 hℓ
      (fsSlotPadA ℓ Pt C encT w hw0 n) (slotEC ℓ Pt C encT w hw0 n) samp128 hsamp128
  have hBlocksSum : CompXBSum (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n) (sampleIdealBlocksC ℓ Pt C encT samp128) Xb := hBlocksSum0
  let sampU : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ' (.base b.sort) :=
    fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit
  let tailE : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] wireSaltCtT :=
    let a : Expr (atomicFsOps ℓ Pt C encT) [U64, B 32, slotAdT] slotAdT :=
      .var (.succ (.succ .zero))
    let hdr := lHeaderExpr ℓ Pt C encT a
    let ser := .letE (.pair hdr (.var (.succ .zero)))
      (exprWkTop1 ℓ Pt C encT (signalEncodeSerOnlyExpr ℓ Pt C encT))
    .pair (.pair ser (.var .zero)) (saltOfSlotAdExpr ℓ Pt C encT a)
  let restC : Comp (atomicFsOps ℓ Pt C encT) (slotPadI ℓ Pt C encT w hw0)
      [B 32, slotAdT] wireSaltCtT :=
    .bind (slotLiftC hw0 C encT (sampleU64Comp ℓ Pt C encT sampU (Γ := [B 32, slotAdT])))
      (slotLiftE hw0 C encT tailE)
  have hUnfold :
      slotLiftC hw0 C encT (sampleIdealComp ℓ Pt C encT sampU) =
        .bind (sampleIdealBlocksC ℓ Pt C encT samp128) restC := rfl
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtF
  have hTailLe : ∀ (a : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) (ct : Bytes),
      SlotAdBound (sessSendMaxSlot ℓ) a →
      ValFitsW w (aEnc ℓ Pt) slotAdT a →
      ct.length = 16 * nBlocks ℓ →
      exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n) restC (.cons ct (.cons a .nil)) ≤ 10000 * ℓ + 2 ^ 29 := by
    intro a ct haB haFit hct
    have hnb : nBlocks ℓ = ℓ / 16 + 1 := rfl
    have h16 : 16 * (ℓ / 16) ≤ ℓ := Nat.mul_div_le ℓ 16
    have hct9 : 9 * ct.length + 1 ≤ 24 * ℓ + 2 ^ 16 := by rw [hct, hnb]; omega
    have hTailOK := slotLiftC_sampleIdealComp_tail_ok_local (n := n) hWin hw0
      hPtLe hPtEq hℓ hW C encT ct a haB hct
    have hctFit : ValFitsW w (aEnc ℓ Pt) (B 32) ct :=
      fits_bytes_of_len hWin hℓ hW ct (by unfold LinkSlices.sessQueryMaxSlot; omega)
    exact (exactX_le_dynX_slot (n := n) hw0 C encT restC (.cons ct (.cons a .nil))).trans
      (hTailOK.dyn (.cons ct (.cons a .nil)) ⟨haB, hct9⟩ ⟨hctFit, haFit, trivial⟩)
  have hRestSum : CompXBSum (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n) restC
      (exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
        (slotEC ℓ Pt C encT w hw0 n) restC) :=
    compXBSum_of_compXB (compXB_exactX _ _ _ hfin restC)
  let P0 : Env [slotAdT (ℓ := ℓ) (Pt := Pt)] → Prop := fun ρ =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ) ∧ ValFitsW w (aEnc ℓ Pt) slotAdT (envHd ρ)
  have hComb := compXBSum_bind_of_finite hfin hBlocksSum hRestSum P0
    (fun _ ct => ct.length = 16 * nBlocks ℓ)
    (fun _ => 10000 * ℓ + 2 ^ 29)
    (fun ρ _ ct hct =>
      sampleIdealBlocksC_gsupp_len C encT (fsSlotPadA ℓ Pt C encT w hw0 n) samp128 ρ hct)
    (fun ρ hp ct hct => by
      cases ρ with | cons a ρn => cases ρn; exact hTailLe a ct hp.1 hp.2 hct)
  let X0 := bindSumBound (slotPadI ℓ Pt C encT w hw0) (fsSlotPadA ℓ Pt C encT w hw0 n)
    (sampleIdealBlocksC ℓ Pt C encT samp128) Xb
    (exactX (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n) restC)
    P0 (fun _ => 10000 * ℓ + 2 ^ 29)
  have hX0 : CompXBSum (fsSlotPadA ℓ Pt C encT w hw0 n) (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n)
      (slotLiftC hw0 C encT (sampleIdealComp ℓ Pt C encT sampU))
      X0 := compXBSum_of_comp_eq hUnfold hComb.1
  refine ⟨fun ρ => X0 (envRen (wkTop1Ren (Γ := Γ) (a := slotAdT)) ρ),
    compXBSum_of_comp_eq (slotLiftC_compWkTop1 hw0 C encT _)
      (hX0.renameM (wkTop1Ren (Γ := Γ) (a := slotAdT))), fun ρ hsa hv => ?_⟩
  cases ρ with | cons a _ =>
    have heq := hComb.2 (.cons a .nil) ⟨hsa, hv⟩
    have h1 := hXb_le (.cons a .nil)
    dsimp only [X0, envRen, wkTop1Ren, slotAdT]
    simp only [Env.get_cons_zero]
    rw [heq]; omega

private theorem slotWire_atomic_runtime {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let I_pad := slotPadI ℓ Pt C encT w hw0
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let Q_in : (SlotG Pt ℓ).Domain → Prop := fun t =>
      slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t
    let RL0 := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0)
        (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m))
    ∃ (Reach : ℕ → (Ty.prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote → Prop),
      (∀ v ∈ gsupp I_pad A (wireEval RL0.init (.cons () .nil)), Reach (fsQ q) v.2) ∧
      (∀ rem t st, Q_in t → Reach (rem + 1) st →
        compFitsW w (aEnc ℓ Pt) A RL0.handle
          (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ rem t st, rem < fsQ q → Q_in t → Reach (rem + 1) st →
        ∀ v ∈ gsupp I_pad A (wireEval RL0.handle
            (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))),
          SlotRespOK ℓ t v.1 ∧
          2 * (5 + (slotRTSer (ℓ := ℓ) (Pt := Pt) w).time v.1 + 5) ≤ fsOtherTS ℓ q ∧
          Reach rem v.2) := by
  intro hw0 I_pad A Q_in RL0
  have hRT := slotWire_step_runtime (n := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed
    C idA idB encT hℓ hq32 hWRAM m hm_le
  have hAt : (fsCostedRedsInst (Pt := Pt) C protoSignalCodec ℓ encT (idsOf idA idB)
      (fsQ q)).slotWireRed m = fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  dsimp only [] at hRT
  rw [hAt] at hRT
  obtain ⟨Reach, _, _, _, _, _, _, _, _, _, _, hFS, _, hInitR, hStepR⟩ := hRT.2.2
  exact ⟨Reach, hInitR, hFS, hStepR⟩

private theorem slotWire_encExt_le_actualXS (ℓ n_red q : ℕ) :
    10000 * ℓ + 2 ^ 30 ≤ fsSlotActualXS ℓ n_red q := by
  dsimp only [fsSlotActualXS]; omega

private theorem slotWire_encR_le_actualXS (ℓ n_red q : ℕ) :
    0 + (fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30)) ≤ fsSlotActualXS ℓ n_red q := by
  dsimp only [fsSlotActualXS]; omega

private theorem slotWire_encL_le_actualXS (ℓ n_red q : ℕ) :
    fsQ q * 2 ^ 16 + 40000 * ℓ + 2 ^ 29 ≤ fsSlotActualXS ℓ n_red q := by
  dsimp only [fsSlotActualXS]; omega

private theorem slotWire_dec_le_actualXS (ℓ n_red q : ℕ) :
    max (97 * LinkSlices.sessQueryMaxSlot ℓ n_red + 1000 * ℓ + 2 ^ 20)
      (max (340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)
        (340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)) ≤
      fsSlotActualXS ℓ n_red q := by
  dsimp only [fsSlotActualXS, capFs, sessQueryMaxFs, LinkSlices.sessQueryMaxSlot]; omega

private theorem slotWire_maxLIds_handle {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (fsSlotWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m).handle) = 0 :=
  maxLIdsC_reSampC_slotSw_b hw0 C encT _

private theorem slotWire_maxLIds_key {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotKeyOfC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (fsQ q)
          (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) ::
            .prod (.tbl (saltSlotStTy (Pt := Pt) ℓ)) (.tbl (saltSlotStTy (Pt := Pt) ℓ)) ::
            [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) = 0 :=
  maxLIdsC_reSampC_slotSw_b hw0 C encT _

private theorem slotWire_maxLIds_decArm {ℓ w q m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (slotRedDecC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q) (Γ := Γ))
          (Γ := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q])))) = 0 :=
  maxLIdsC_reSampC_slotSw_b hw0 C encT _

private theorem slotWire_maxLIds_encL {ℓ w q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    let slTy := saltSlotStTy (Pt := Pt) ℓ
    let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
    maxLIdsC (reSampC (fsSampFn ℓ Pt w hw0)
      (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
        (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
        (t := .prod (CryptoGames.Ratchet.LibsignalInst.Costed.slotReplyTy (Pt := Pt) ℓ)
          (.prod (.tbl slTy) (.tbl slTy)))
        (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
          (.bind (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q)
              (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
            (.ret (.pair (.inl (.fst (.var .zero)))
              (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.snd (.var (.succ (.succ (.succ .zero)))))))))))) = 0 :=
  maxLIdsC_reSampC_slotSw_b hw0 C encT _

/-- Explicit field-separated mirror of `fsSlotWireRedAtomicExt`, preventing WHNF unfolding of
`handle` whenever `.σ`, `.init`, or `.finish` is projected. -/
private def wireExtExplicit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (encT : Pt → PublicKey) (q m : ℕ) :
    CostedReduction (dynExtOps (atomicFsOps ℓ Pt C encT))
      (slotOtccaTargetIface ℓ Pt) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool where
  σ := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
  init := .ret (.pair .unit (.pair (.tconst (.pair .none .nil)) (.tconst (.pair .none .nil))))
  handle := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotRedHandleC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
      C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q))
      (slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q))
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q))
      (slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q)))
  finish := .ret (.var (.succ .zero))

private theorem fsSlotWireRedAtomicExt_eq_explicit {ℓ q m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) :
    fsSlotWireRedAtomicExt (Pt := Pt) ℓ C encT (fsQ q) m = wireExtExplicit ℓ Pt C encT q m :=
  rfl

private theorem wireExtExplicit_inst_hdl {ℓ q m : ℕ} {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hℓ : ℓ < 10 ^ 6) (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1))
    (C : Crypto) (encT : Pt → PublicKey) (idA idB : IdentityKey) :
    let L := pureOpLiftFs ℓ Pt C encT
    let R_ext := wireExtExplicit ℓ Pt C encT q m
    instDynComp L idA idB R_ext.handle =
      (slotCompileC C ℓ encT (idsOf idA idB)
        (slotRedHandleC (slTy := saltSlotStTy (Pt := Pt) ℓ) (srTy := saltSlotStTy (Pt := Pt) ℓ)
          C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ))
          (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))) :
        Comp _ _ [R_ext.σ, (slotOtccaCodec ℓ Pt).Q] (.prod (slotOtccaCodec ℓ Pt).R R_ext.σ)) := by
  have hExtEq : dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m =
      wireExtExplicit ℓ Pt C encT q m := by
    simp only [dynFsSlotWireRedExt, hℓ, hm_le, and_self, ↓reduceIte]
    exact fsSlotWireRedAtomicExt_eq_explicit C encT
  have hInstAt : instDynRed (pureOpLiftFs ℓ Pt C encT) idA idB (wireExtExplicit ℓ Pt C encT q m) =
      fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    have h0 := dynFsSlotWireRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB (fsQ q) m
    rw [hExtEq] at h0; rw [h0]
    simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  exact (costedRed_parts_eq (rIn := .unit) hInstAt).2.1

private theorem dynFsSlotWireRed_active_costs_nodes {ℓ w q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (_hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_ext := wireExtExplicit ℓ Pt C encT q m
    let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R_ext))
    let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
    (R_dyn.init.cost ≤ C_max ∧ R_dyn.handle.cost ≤ C_max ∧ R_dyn.finish.cost ≤ C_max) ∧
    (compNodes R_dyn.init ≤ 4680 ∧ compNodes R_dyn.finish ≤ 4680) := by
  intro hw0 R_ext R_dyn C_max
  let _ := C_max
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  let id0 : IdentityKey := defaultIdKey
  have hInstInit0 : instDynComp L id0 id0 R_ext.init =
      .ret (.pair .unit (.pair (.tconst (.pair .none .nil)) (.tconst (.pair .none .nil)))) := rfl
  have hInstHdl0 := wireExtExplicit_inst_hdl hℓ hm_le C encT id0 id0
  have hInstFin0 : instDynComp L id0 id0 R_ext.finish = .ret (.var (.succ .zero)) := rfl
  have hMaxI : maxLIdsC (reSampC f R_ext.init) = 0 := rfl
  have hMaxH : maxLIdsC (reSampC f R_ext.handle) = 0 :=
    slotWire_maxLIds_handle (q := q) (m := m) hw0 C encT
  have hMaxF : maxLIdsC (reSampC f R_ext.finish) = 0 := rfl
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  have hCostI0 : (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.init))).cost ≤ 100 := by
    refine (liftC_reSampC_inst_cost hw0 C encT id0 id0 R_ext.init _ hInstInit0).le.trans ?_
    dsimp only [R_ext, wireExtExplicit, liftC, liftE, guardQ, qFree]
    simp only [Bool.and_self, ↓reduceIte, Comp.cost, Expr.cost]
    omega
  have hCostH0 : (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.handle))).cost ≤
      20 * (5000000 + 200 * fsQ q) + 20 := by
    refine (liftC_reSampC_inst_cost_le hw0 C encT id0 id0 R_ext.handle _ hInstHdl0).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 20 ?_) 20)
    have hb1 := bits_le_qR_add_15 (show m / 2 ≤ fsQ q + 25002 by omega)
    have hb2 := bits_le_qR_add_15 (show m / 2 + 1 ≤ fsQ q + 25002 by omega)
    have hh := slotRedHandleC_cost_le (Pt := Pt) C ℓ encT (idsOf id0 id0) (m / 2) (fsQ q) hb1 hb2
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 true false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 true (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf id0 id0) 1 1 false true (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) false (fsQ q))
      (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) true false (fsQ q))
      (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) true (fsQ q))
      (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT (idsOf id0 id0) false true (fsQ q))
    exact (compilePureComp_cost_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      swOpCU slotSwSC slotSwQC (swOpMacro_cost_le C ℓ encT _ hℓ)
      (slotSwSampMacro_cost_le C ℓ encT _ hℓ) (slotSwQueryMacro_cost_le C ℓ encT _ hℓ) _).trans hh
  have hCostF0 : (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.finish))).cost ≤ 100 := by
    refine (liftC_reSampC_inst_cost hw0 C encT id0 id0 R_ext.finish _ hInstFin0).le.trans ?_
    dsimp only [liftC, liftE, guardQ, qFree, Comp.cost, Expr.cost]
    omega
  have hcI : R_dyn.init.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    refine (cost_dynInitWrap_le _).trans ?_
    rw [cost_inlR]
    have hc := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.init)
    rw [hMaxI, Nat.mul_zero, Nat.add_zero] at hc
    exact (Nat.add_le_add_right (hc.trans hCostI0) 20).trans (by omega)
  have hcS : R_dyn.handle.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT R_ext]
    refine (cost_dynHandleWrap_le _).trans ?_
    rw [cost_inlR]
    have hc := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.handle)
    rw [hMaxH, Nat.mul_zero, Nat.add_zero] at hc
    exact (Nat.add_le_add_right (hc.trans hCostH0) 20).trans (by omega)
  have hcF : R_dyn.finish.cost ≤ 2 ^ 28 + 2 ^ 20 * fsQ q := by
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    refine (cost_dynFinishWrap_le _).trans ?_
    rw [cost_inlR]
    have hc := cost_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.finish)
    rw [hMaxF, Nat.mul_zero, Nat.add_zero] at hc
    exact (Nat.add_le_add_right (hc.trans hCostF0) 20).trans (by omega)
  have hNodesI : compNodes R_dyn.init ≤ 4680 := by
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    refine (compNodes_dynInitWrap_le _).trans ?_
    rw [compNodes_inlR]
    have hn := compNodes_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.init)
    have hs : compNodes (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.init))) ≤ 100 := by
      rw [← reSampC_instDynComp, hInstInit0]
      dsimp only [R_ext, wireExtExplicit, reSampC, liftC, liftE, guardQ, qFree]
      simp only [Bool.and_self, ↓reduceIte, compNodes, exprNodes]
      omega
    exact (Nat.add_le_add_right (hn.trans (Nat.mul_le_mul_left 9 hs)) 30).trans (by omega)
  have hNodesF : compNodes R_dyn.finish ≤ 4680 := by
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    refine (compNodes_dynFinishWrap_le _).trans ?_
    rw [compNodes_inlR]
    have hn := compNodes_liftC_elimDynComp_le emb I_R Emb tbl (noStbl _) hTbl id0 id0 (reSampC f R_ext.finish)
    have hs : compNodes (liftC I_R Emb tbl (noStbl _) (instDynComp L id0 id0 (reSampC f R_ext.finish))) ≤ 50 := by
      rw [← reSampC_instDynComp, hInstFin0]
      dsimp only [reSampC, liftC, liftE, guardQ, qFree, compNodes, exprNodes]
      omega
    exact (Nat.add_le_add_right (hn.trans (Nat.mul_le_mul_left 9 hs)) 30).trans (by omega)
  exact ⟨⟨hcI, hcS, hcF⟩, ⟨hNodesI, hNodesF⟩⟩

private theorem dynFsSlotWireRed_active_queries {ℓ w q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let R_ext := wireExtExplicit ℓ Pt C encT q m
    let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R_ext))
    let I_pad := slotPadI ℓ Pt C encT w hw0
    R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
    R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
    R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 32 ∧
    R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 ∧
    R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 ∧
    R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
  intro R_ext R_dyn I_pad
  let L := pureOpLiftFs ℓ Pt C encT
  let id0 : IdentityKey := defaultIdKey
  have hInstInit0 : instDynComp L id0 id0 R_ext.init =
      .ret (.pair .unit (.pair (.tconst (.pair .none .nil)) (.tconst (.pair .none .nil)))) := rfl
  have hInstHdl0 := wireExtExplicit_inst_hdl hℓ hm_le C encT id0 id0
  have hInstFin0 : instDynComp L id0 id0 R_ext.finish = .ret (.var (.succ .zero)) := rfl
  have hqI1 : R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    rw [queries_fsLiftRest1_elimDynRed_init hw0 C encT _ R_ext]
    refine (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.init _ hInstInit0).trans ?_
    exact le_rfl
  have hqI2 : R_dyn.init.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    rw [queries_fsLiftRest1_elimDynRed_init hw0 C encT _ R_ext,
      rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.init _ hInstInit0]
    exact le_rfl
  have hqS1 : R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 32 := by
    rw [queries_fsLiftRest1_elimDynRed_handle hw0 C encT _ R_ext]
    refine (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.handle _ hInstHdl0).trans ?_
    refine (compOpCount_compilePureComp_le (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (nonPureFsOpW ℓ Pt C encT) swOpQB slotSwSampQB (fun _ => 0)
      (swOpMacro_exprOpCount_le C encT _) (slotSwSampMacro_compOpCount_le C encT _)
      (slotSwQueryMacro_compOpCount_le C encT _) _).trans ?_
    dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC,
      querySlotDecC, leE, isSlotChalSaltE, slotSaltEncC, slotSaltDecC, slotKeyOfC,
      sampleSlotMsgKeyC, sampleSlotIdealC, isSomeE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE,
      saltOfE, encKE, decKE, saltWireOps, Ops.sum,
      CryptoGames.OTCCA.Costed.otccaOps, CryptoGames.AEAD.Costed.wireOps,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
      srcCompOpB, exprOpCount, swOpQB, slotSwSampQB]
    simp only [Bool.false_eq_true, ↓reduceIte, exprOpCount, swOpQB]
    simp only [Nat.add_zero, Nat.mul_zero]
    omega
  have hqS2 : R_dyn.handle.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 1 := by
    rw [queries_fsLiftRest1_elimDynRed_handle hw0 C encT _ R_ext,
      rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.handle _ hInstHdl0]
    refine (compilePureComp_queries_le_srcGameQ
      (slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf id0 id0))
      (slotSwSampMacro_queries_zero C encT _) (slotSwQueryMacro_queries_le C encT _) _).trans ?_
    dsimp only [slotRedHandleC, slotRedEncC, slotRedDecC, querySlotEncC,
      querySlotDecC, slotSaltEncC, slotSaltDecC, slotKeyOfC, sampleSlotMsgKeyC,
      sampleSlotIdealC, srcGameQ]
    simp only [Nat.add_zero, Nat.max_self]
    omega
  have hqF1 : R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inl _) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    rw [queries_fsLiftRest1_elimDynRed_finish hw0 C encT _ R_ext]
    refine (rDyn_queries_core_inl_le hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.finish _ hInstFin0).trans ?_
    exact le_rfl
  have hqF2 : R_dyn.finish.queries (fun g : I_pad.Tag => match g with | .inl (.inr (.inr _)) => 1 | _ => 0) (fun _ => 0) ≤ 0 := by
    rw [queries_fsLiftRest1_elimDynRed_finish hw0 C encT _ R_ext,
      rDyn_queries_core_game_eq hw0 C encT id0 _ (fun _ => rfl) (fun _ => rfl) R_ext.finish _ hInstFin0]
    exact le_rfl
  exact ⟨hqI1, hqI2, hqS1, hqS2, hqF1, hqF2⟩

private theorem compFitsW_wireInit {ℓ w n_red q m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (idA idB : IdentityKey) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT (wireExtExplicit ℓ Pt C encT q m).init)
      (appendEnv (.cons (() : Ty.unit.denote) .nil) (.cons (idA, idB) .nil)) := by
  dsimp only [wireExtExplicit, slotDynLiftC, elimDynComp, elimDynExpr, reSampC, liftC,
    liftE, guardQ, qFree]
  simp only [Bool.and_self, ↓reduceIte, Comp.inlR, compFitsW, exprFitsW]
  exact ⟨trivial, ⟨trivial, trivial⟩, trivial, trivial⟩

private theorem compFitsW_wireFinish {ℓ w n_red q m : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey)
    (st : (Ty.prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote)
    (b : Bool) (idA idB : IdentityKey) :
    compFitsW w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
      (slotDynLiftC hw0 C encT (wireExtExplicit ℓ Pt C encT q m).finish)
      (appendEnv (.cons st (.cons (b : Ty.bool.denote) .nil)) (.cons (idA, idB) .nil)) := by
  dsimp only [wireExtExplicit, slotDynLiftC, elimDynComp, elimDynExpr, reSampC, liftC,
    liftE, guardQ, qFree, Comp.inlR, compFitsW, exprFitsW]

attribute [local irreducible] compFitsW compQFit

private theorem mem_gsupp_wireEval_congr {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {Γ : List (Ty S)} {t : Ty S}
    {c₁ c₂ : Comp O J Γ t} (h : c₁ = c₂) {ρ : Env Γ} {v : t.denote}
    (hv : v ∈ gsupp J A (wireEval c₁ ρ)) :
    v ∈ gsupp J A (wireEval c₂ ρ) := h ▸ hv

private theorem mem_gsupp_wireEval_caseSum_inl {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {Γ : List (Ty S)} {a b t : Ty S}
    {e : Expr O Γ (.sum a b)} {cL : Comp O J (a :: Γ) t} {cR : Comp O J (b :: Γ) t}
    {ρ : Env Γ} {x : a.denote} {v : t.denote}
    (he : e.eval ρ = Sum.inl x)
    (hv : v ∈ gsupp J A (wireEval (.caseSum e cL cR) ρ)) :
    v ∈ gsupp J A (wireEval cL (.cons x ρ)) := by
  dsimp only [wireEval] at hv; rw [he] at hv; exact hv

private theorem dynFsSlotWireRed_active_hWR_step {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := fsSampFn ℓ Pt w hw0
    let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
    let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
    let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
    let I_pad := slotPadI ℓ Pt C encT w hw0
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
    ∀ (idA idB : IdentityKey) (k : ℕ) (t : (SlotG Pt ℓ).Domain) (st : StT.denote)
      (v0 : (slotOtccaCodec ℓ Pt).R.denote × StT.denote),
      k < fsQ q → sessSlotQPred ℓ n_red t → EnvFitsW w (aEnc ℓ Pt)
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) →
      SlotWireReach (fsQ q) (k + 1) st →
      v0 ∈ gsupp I_pad A (wireEval
        (Comp.inlR _ (ReductionDsl.OpQueryPad.padRestL ℓ Pt (SlotG Pt ℓ)
            (Computational.Proofs.WordRAM.Session.FsAssembly.fsCovAdv ℓ Pt C encT (SlotG Pt ℓ)).cov)
          (liftC I_R Emb tbl (noStbl _)
            (reSampC f (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m).handle)))
        (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) →
      SlotRespOK ℓ t v0.1 →
      SlotWireReach (fsQ q) k v0.2 := by
  intro hw0 f I_R Emb tbl I_pad A StT idA idB k t st v0 hk htP hEnv hWR hv0 hResp
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : fsQ q < 2 ^ 32 := by omega
  have hk32 : m / 2 + 1 < 2 ^ 32 := by omega
  let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  let slTy := saltSlotStTy (Pt := Pt) ℓ
  let b0 := fsQ q - (k + 1)
  have hbEq : b0 + 1 = fsQ q - k := by dsimp only [b0]; omega
  have hb32 : b0 + 1 < 2 ^ 32 := by dsimp only [b0]; omega
  replace hv0 := mem_gsupp_wireEval_congr
    ((slotWire_hHandleEq_local (ℓ := ℓ) hw0 C (idsOf idA idB) encT (fsQ q) m).trans
      (slotLiftCOpq_slotRedHandleC_eq (ℓ := ℓ) hw0 C encT (idsOf idA idB) (m / 2) _ _ _ _)) hv0
  rcases t with ⟨a, pm⟩ | ⟨a, c⟩
  · have hadB := slotQueryFit_enc_bound (n := n_red) a pm htP.1
    replace hv0 := mem_gsupp_wireEval_caseSum_inl (x := (slotAdV (ℓ := ℓ) (Pt := Pt) a, pm)) rfl hv0
    dsimp only [slotLiftCOpq] at hv0
    replace hv0 := mem_gsupp_wireEval_congr
      (slotLiftC_slotRedEncC_eq (ℓ := ℓ) hw0 C encT (idsOf idA idB) (m / 2)
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ))
        (Γ := Γ_q)) hv0
    dsimp only [wireEval] at hv0
    split_ifs at hv0
    · replace hv0 := mem_gsupp_wireEval_congr (slotLiftC_bind_eq hw0 C encT _ _) hv0
      dsimp only [wireEval] at hv0
      obtain ⟨x, _, hv1⟩ := mem_gsupp_bind hv0
      change v0 ∈ gsupp I_pad A (pure (Sum.inl x, st)) at hv1
      cases mem_gsupp_pure hv1
      exact ⟨fun i => hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.1 i),
        fun i => hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.2 i)⟩
    · -- `encR` (`slotSaltEncC true`)
      replace hv0 := mem_gsupp_wireEval_congr
        ((slotLiftC_bind_eq hw0 C encT _ _).trans
          (congrArg (Comp.bind _) (slotLiftC_bind_eq hw0 C encT _ _))) hv0
      dsimp only [wireEval] at hv0
      obtain ⟨sr0, hsr0, hv1⟩ := mem_gsupp_bind hv0
      change sr0 ∈ gsupp I_pad A (pure (st.2 a.1)) at hsr0
      cases mem_gsupp_pure hsr0
      obtain ⟨yR, hyR, hv2⟩ := mem_gsupp_bind hv1
      cases mem_gsupp_pure hv2
      have hyR_ok : SaltSlotOK (b0 + 1) yR.2 := by
        let cSaltS := slotCompileE C ℓ encT (idsOf idA idB)
          (saltOfE C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1
            (Γ := slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
            (.fst (.var (.succ .zero))))
        let cKeyS := slotCompileC C ℓ encT (idsOf idA idB)
          (slotKeyOfC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (fsQ q)
            (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
        let cIdealS := Comp.bind
          (slotCompileC C ℓ encT (idsOf idA idB)
            (sampleSlotIdealC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1
              (Γ := .prod (.base .msgKey) slTy :: .base .salt :: slTy ::
                .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
              (.fst (.var (.succ (.succ (.succ .zero)))))))
          (.ret (.pair (.some (.var .zero))
            (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)))
              (.snd (.snd (.var (.succ .zero)))))))
        let eEncS := slotCompileE C ℓ encT (idsOf idA idB)
          (Γ := .prod (.base .msgKey) slTy :: .base .salt :: slTy ::
            .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
          (encKE C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1
            (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero)))))
            (.snd (.var (.succ (.succ (.succ .zero))))))
        let cDeadS := Comp.ret (I := slotOtccaTargetIface ℓ Pt)
          (.pair (.some eEncS)
            (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero))))) eEncS))
              (.snd (.snd (.var .zero)))))
        have hscT : slotLiftC hw0 C encT (slotCompileC C ℓ encT (idsOf idA idB)
            (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q)
              (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))) =
          .ite (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true))
            (.ret (.pair .none (.var .zero)))
            (.bind (slotLiftC hw0 C encT (.ret cSaltS))
              (.bind (slotLiftC hw0 C encT cKeyS)
                (slotLiftC hw0 C encT (.ite (.bool true) cIdealS cDeadS)))) := by
          rw [← slotLiftC_bind_eq, ← slotLiftC_bind_eq]
          exact slotLiftC_ite_qFree hw0 C encT _ _ _ rfl
        replace hyR := mem_gsupp_wireEval_congr hscT hyR
        dsimp only [wireEval] at hyR
        split_ifs at hyR
        · cases mem_gsupp_pure hyR
          exact saltSlotOK_mono (Nat.le_succ _) (hWR.2 a.1)
        · obtain ⟨s0, _, hyR1⟩ := mem_gsupp_bind hyR
          obtain ⟨kv, hkv, hyR2⟩ := mem_gsupp_bind hyR1
          have hKeyOK := slotLiftC_slotKeyOfC_ok (Pt := Pt) (ℓ := ℓ) (n := n_red) hWin hw0 hℓ hWRAM
            C encT (idsOf idA idB) (fsQ q) b0 hqR32 hb32
            (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
          have hs0Fit : ValFitsW w (aEnc ℓ Pt) BV256 s0 :=
            Computational.Proofs.WordRAM.Session.FsSimSlotBase.valFitsW_bv256 hWin.1 s0
          have hkvPost := hKeyOK.post
            (.cons s0 (.cons (st.2 a.1) (.cons (slotAdV (ℓ := ℓ) (Pt := Pt) a, pm)
              (.cons st (.cons (Sum.inl (slotAdV (ℓ := ℓ) (Pt := Pt) a, pm)) .nil)))))
            (hWR.2 a.1)
            ⟨hs0Fit, hEnv.1.2 a.1 hEnv.2.1.1.1, hEnv.2.1, hEnv.1, hEnv.2.1, trivial⟩ kv hkv
          replace hyR2 := mem_gsupp_wireEval_congr (slotLiftC_ite_qFree hw0 C encT _ _ _ rfl) hyR2
          dsimp only [wireEval, Expr.eval] at hyR2
          simp only [↓reduceIte] at hyR2
          replace hyR2 := mem_gsupp_wireEval_congr (slotLiftC_bind_eq hw0 C encT _ _) hyR2
          dsimp only [wireEval] at hyR2
          obtain ⟨ct, _, hyR3⟩ := mem_gsupp_bind hyR2
          change yR ∈ gsupp I_pad A
            (pure (Option.some ct, (Option.some (slotAdV (ℓ := ℓ) (Pt := Pt) a, ct), kv.2.2))) at hyR3
          cases mem_gsupp_pure hyR3
          change (BitCodec.encode (Option.some (wireSaltCtOfV ct))).length ≤ fsSlotAnsCap ℓ .enc at hResp
          rw [encode_option_some_len, encode_wireSaltCtOfV_len] at hResp
          refine ⟨⟨hadB, ?_⟩, hkvPost.2⟩
          dsimp only [WireSaltCtBound]; omega
      refine ⟨fun i => hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.1 i), fun i => ?_⟩
      dsimp only [Expr.eval, Env.get]
      change SaltSlotOK (fsQ q - k) (if i = a.1 then yR.2 else st.2 i)
      split_ifs
      · exact hbEq ▸ hyR_ok
      · exact hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.2 i)
    · -- `encL` (`slotSaltEncC false`)
      replace hv0 := mem_gsupp_wireEval_congr
        ((slotLiftC_bind_eq hw0 C encT _ _).trans
          (congrArg (Comp.bind _) (slotLiftC_bind_eq hw0 C encT _ _))) hv0
      dsimp only [wireEval] at hv0
      obtain ⟨sl0, hsl0, hv1⟩ := mem_gsupp_bind hv0
      change sl0 ∈ gsupp I_pad A (pure (st.1 a.1)) at hsl0
      cases mem_gsupp_pure hsl0
      obtain ⟨yL, hyL, hv2⟩ := mem_gsupp_bind hv1
      cases mem_gsupp_pure hv2
      have hEncLOK := slotLiftC_slotSaltEncC_false_ok (Pt := Pt) (ℓ := ℓ) (n := n_red)
        hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB) (fsQ q) b0 hqR32 hb32
        (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
      have hyL_ok := (hEncLOK.post
        (.cons (st.1 a.1) (.cons (slotAdV (ℓ := ℓ) (Pt := Pt) a, pm)
          (.cons st (.cons (Sum.inl (slotAdV (ℓ := ℓ) (Pt := Pt) a, pm)) .nil))))
        ⟨hWR.1 a.1, hadB⟩
        ⟨hEnv.1.1 a.1 hEnv.2.1.1.1, hEnv.2.1, hEnv.1, hEnv.2.1, trivial⟩ yL hyL).1
      refine ⟨fun i => ?_, fun i => hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.2 i)⟩
      dsimp only [Expr.eval, Env.get]
      change SaltSlotOK (fsQ q - k) (if i = a.1 then yL.2 else st.1 i)
      split_ifs
      · exact hbEq ▸ hyL_ok
      · exact hbEq ▸ saltSlotOK_mono (Nat.le_succ _) (hWR.1 i)
  · -- `.dec` arm: directly from `slotLiftC_slotRedDecC_cap_ok.post`!
    have hbd := slotPairFit_dec_bounds a c htP
    dsimp only [wireEval, slotOtccaCodec, Expr.eval, env_get_succ, env_get_zero] at hv0
    have hDecL := slotLiftC_slotSaltDecC_cap_ok (Pt := Pt) (ℓ := ℓ) (n := n_red)
      hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB)
      (capFs ℓ n_red) (capFs_le_sessQueryMaxSlot ℓ n_red)
      true false (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
    have hDecR := slotLiftC_slotSaltDecC_cap_ok (Pt := Pt) (ℓ := ℓ) (n := n_red)
      hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB)
      (capFs ℓ n_red) (capFs_le_sessQueryMaxSlot ℓ n_red)
      false true (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
    have hDecOK := sessOK_to_opq hw0 C encT (slotLiftC_slotRedDecC_cap_ok (slTy := slTy) (srTy := slTy)
      hWin hw0 hℓ C encT (idsOf idA idB) (capFs ℓ n_red) (m / 2) hk32
      (SaltSlotOK b0) (SaltSlotOK (b0 + 1)) (SaltSlotOK b0) (SaltSlotOK (b0 + 1))
      (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
      (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))
      (BL := 340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)
      (BR := 340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)
      (Γ := Γ_q) hDecL hDecR)
    let ac0 := (slotAdV (ℓ := ℓ) (Pt := Pt) a, wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
    obtain ⟨hL, hR, _⟩ := hDecOK.post (.cons ac0 (.cons st (.cons (.inr ac0) .nil)))
      ⟨hWR.1, hWR.2, hbd.1, hbd.2.1, hbd.2.2⟩
      ⟨hEnv.2.1, hEnv.1, hEnv.2.1, trivial⟩ v0 hv0
    exact ⟨fun i => hbEq ▸ hL i, fun i => hbEq ▸ hR i⟩

private theorem dynFsSlotWireRed_active_qout {ℓ w n_red q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw0 : 0 < w) (hℓ : ℓ < 10 ^ 6) (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let R_ext := wireExtExplicit ℓ Pt C encT q m
    let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (elimDynRed (pureOpLiftFs ℓ Pt C encT) (reSampR (fsSampFn ℓ Pt w hw0) R_ext))
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let Q_dom := slotQDom ℓ w n_red Pt hw0 C encT
    (∀ xIn : (dynInTy .unit).denote, compQFit A Q_dom R_dyn.init (.cons xIn .nil)) ∧
    (∀ (idA idB : IdentityKey) (t : (SlotG Pt ℓ).Domain)
        (st : (Ty.prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))).denote),
      (sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red) →
      compQFit A Q_dom R_dyn.handle
        (.cons (st, (idA, idB)) (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ (s : R_dyn.σ.denote) (b : Bool), compQFit A Q_dom R_dyn.finish (.cons s (.cons b .nil))) := by
  intro R_ext R_dyn A Q_dom
  refine ⟨fun ⟨⟨idA, idB⟩, ⟨⟩⟩ => ?_, fun idA idB t st ht => ?_, fun ⟨st, ⟨idA, idB⟩⟩ b => ?_⟩
  · rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    refine compQFit_dynInitWrap hw0 C encT _ idA idB ?_
    exact compQFit_of_noQueriesB A _ _ rfl _
  · rw [fsLiftRest1_elimDynRed_handle hw0 C encT R_ext]
    refine compQFit_dynHandleWrap hw0 C encT _ st ((slotOtccaCodec ℓ Pt).qenc t) idA idB ?_
    exact compQFit_slotDynLift_at (n_red := n_red) hw0 C encT idA idB R_ext.handle
      (wireExtExplicit_inst_hdl hℓ hm_le C encT idA idB)
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil))
      (compQFit_slotRedHandleC hw0 C encT (idsOf idA idB) (m / 2)
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))
        (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
        (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
        (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
        (fun {Γ} => queriesIn_noQueries_slotCompileC C encT (idsOf idA idB) _ rfl)
        t ht st)
  · rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    refine compQFit_dynFinishWrap hw0 C encT (slotDynLiftC hw0 C encT R_ext.finish) st b idA idB ?_
    exact compQFit_of_noQueriesB A _ _ rfl _

/-- Active (`m ≤ 2 * (fsQ q + maxForwardJumps + 1)`) runtime bundle for `dynFsSlotWireRed`. -/
private theorem dynFsSlotWireRed_active_bundle {ℓ w n_red qep q m : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m))
    SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT R_dyn := by
  intro hw0 R_dyn_raw
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hfin : GsuppFiniteAll _ _ :=
    slotPadA_gsuppFinite (Pt := Pt) (ℓ := ℓ) (n := n_red) hw0 hLaw C encT
  let L := pureOpLiftFs ℓ Pt C encT
  let emb := pureOpEmbFs ℓ Pt C encT
  let f := fsSampFn ℓ Pt w hw0
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
  let tbl := fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)
  let I_pad := slotPadI ℓ Pt C encT w hw0
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let EC := slotEC ℓ Pt C encT w hw0 n_red
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fsTblAdv_pure_none ℓ Pt C encT (SlotG Pt ℓ)
  let R_ext := wireExtExplicit ℓ Pt C encT q m
  have hExtEq : dynFsSlotWireRedExt (Pt := Pt) ℓ C encT (fsQ q) m = R_ext := by
    simp only [dynFsSlotWireRedExt, hℓ, hm_le, and_self, ↓reduceIte]
    exact fsSlotWireRedAtomicExt_eq_explicit C encT
  let R_dyn := fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) I_R (elimDynRed L (reSampR f R_ext))
  refine slotRuntimeBundle_congr hw0 C encT
    (congrArg (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) I_R)
      ((congrArg (reSampR f) (congrArg (elimDynRed L) hExtEq)).trans (reSampR_elimDynRed L f R_ext))) ?_
  have hInstAt : ∀ idA idB : IdentityKey,
      instDynRed L idA idB R_ext =
        fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m := by
    intro idA idB
    have h0 := dynFsSlotWireRedExt_inst_fs (Pt := Pt) ℓ C encT idA idB (fsQ q) m
    rw [hExtEq] at h0; rw [h0]
    simp only [fsCostedRedsInst, hℓ, hm_le, and_self, ↓reduceIte]
  have hInstInit : ∀ idA idB : IdentityKey,
      instDynComp L idA idB R_ext.init =
        (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m).init :=
    fun idA idB => (costedRed_parts_eq (rIn := .unit) (hInstAt idA idB)).1
  have hInstHdl : ∀ idA idB : IdentityKey,
      instDynComp L idA idB R_ext.handle =
        (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT (idsOf idA idB) (fsQ q) m).handle :=
    fun idA idB => (costedRed_parts_eq (rIn := .unit) (hInstAt idA idB)).2.1
  have hfsQ_le : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hmfj : maxForwardJumps = 25000 := rfl
  have hqR32 : fsQ q < 2 ^ 32 := by omega
  have hk32 : m / 2 + 1 < 2 ^ 32 := by omega
  obtain ⟨hCosts, hNodesI, hNodesF⟩ :=
    dynFsSlotWireRed_active_costs_nodes hWin hℓ hq32 C encT hm_le
  have hQueries := dynFsSlotWireRed_active_queries hw0 hℓ C encT hm_le
  refine ⟨hCosts, ?_⟩
  -- 2. Construct `DynReach`, `LayoutOK`, and tight `CompXBSum` (`XI`, `XS`, `XF`)!
  let StT : Ty (atomicSig ℓ Pt) := .prod (.tbl (saltSlotStAT ℓ Pt)) (.tbl (saltSlotStAT ℓ Pt))
  let DynReach : ((IdentityKey × IdentityKey) × Unit) → ℕ → R_dyn.σ.denote → Prop :=
    fun xIn k s =>
      s.2 = xIn.1 ∧ k ≤ fsQ q ∧ ValFitsW w (aEnc ℓ Pt) StT s.1 ∧ SlotWireReach (fsQ q) k s.1 ∧
      (slotWire_atomic_runtime (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed
        C xIn.1.1 xIn.1.2 encT hℓ hq32 hWRAM hm_le).choose k s.1
  let XI : Env [dynInTy .unit] → ℕ := exactX A E EC R_dyn.init
  let XF : Env [R_dyn.σ, .bool] → ℕ := exactX A E EC R_dyn.finish
  have hXISum : CompXBSum A E EC R_dyn.init XI :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.init)
  have hXFSum : CompXBSum A E EC R_dyn.finish XF :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin R_dyn.finish)
  have hXI_le : ∀ xIn, XI (.cons xIn .nil) ≤ fsSlotActualXI q := by
    rintro ⟨⟨idA, idB⟩, ⟨⟩⟩
    dsimp only [XI]
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    exact (exactX_dynInitWrap_le (n_red := n_red) hw0 C encT _ idA idB).trans (Nat.zero_le _)
  have hXF_le : ∀ xIn k s b, k ≤ fsQ q → DynReach xIn k s → XF (.cons s (.cons b .nil)) ≤ fsSlotActualXF := by
    intro _ _ ⟨st, ids⟩ b _ _
    dsimp only [XF]
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    exact (exactX_dynFinishWrap_le (n_red := n_red) hw0 C encT _ st b ids.1 ids.2).trans
      (Nat.zero_le _)
  -- Decompose `R_dyn.handle` into `C_encExt`, `C_encR` (with `sampleIdealComp`), `C_encL`, and `C_dec`!
  let Γ_q := [(CryptoGames.AEAD.Costed.slotOtccaCodec Pt ℓ).Q]
  let slTy := saltSlotStTy (Pt := Pt) ℓ
  let Γ_core : List (Ty (atomicSig ℓ Pt)) := [StT, (slotOtccaCodec ℓ Pt).Q, IdsT ℓ Pt]
  let Γ_encD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT PlainT :: Γ_core
  let Γ_decD : List (Ty (atomicSig ℓ Pt)) := .prod slotAdT wireSaltCtT :: Γ_core
  let encArmExt := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotRedEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q) (Γ := Γ))
      (Γ := Γ_q))
  let decArmExt := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotRedDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (m / 2)
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true false (fsQ q) (Γ := Γ))
      (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false true (fsQ q) (Γ := Γ))
      (Γ := Γ_q))
  let C_enc : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (slotOtccaCodec ℓ Pt).R StT) :=
    slotDynLiftC hw0 C encT encArmExt
  let C_dec : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_decD (.prod (slotOtccaCodec ℓ Pt).R StT) :=
    slotDynLiftC hw0 C encT decArmExt
  -- Sub-arms of `encArmExt`
  let encExtBr := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) (Γ :=
      .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
    (t := .prod (CryptoGames.Ratchet.LibsignalInst.Costed.slotReplyTy (Pt := Pt) ℓ)
      (.prod (.tbl slTy) (.tbl slTy)))
    (.bind (querySlotEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (.var .zero))
      (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero))))))
  let encLBr := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT) (Γ :=
      .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
    (t := .prod (CryptoGames.Ratchet.LibsignalInst.Costed.slotReplyTy (Pt := Pt) ℓ)
      (.prod (.tbl slTy) (.tbl slTy)))
    (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
      (.bind (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 false (fsQ q)
          (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
        (.ret (.pair (.inl (.fst (.var .zero)))
          (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
            (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
            (.snd (.var (.succ (.succ (.succ .zero))))))))))
  let C_encExt : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (slotOtccaCodec ℓ Pt).R StT) :=
    slotDynLiftC hw0 C encT encExtBr
  let C_encL : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (slotOtccaCodec ℓ Pt).R StT) :=
    slotDynLiftC hw0 C encT encLBr
  -- Unfold `C_encR`: static `slotKeyOfC` + `sampleIdealComp` + dead `false` branch!
  let Γ_srD : List (Ty (atomicSig ℓ Pt)) := saltSlotStAT ℓ Pt :: Γ_encD
  let Γ_saltD : List (Ty (atomicSig ℓ Pt)) := BV256 :: Γ_srD
  let Γ_mkD : List (Ty (atomicSig ℓ Pt)) := .prod derivedMsgKeysT (saltSlotStAT ℓ Pt) :: Γ_saltD
  let encRBodyExt := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotSaltEncC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 true (fsQ q)
      (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
  let C_encRBody : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_srD
      (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
    slotDynLiftC hw0 C encT encRBodyExt
  let C_encR : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_encD (.prod (slotOtccaCodec ℓ Pt).R StT) :=
    .bind (.ret (.tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
      (.bind C_encRBody
        (.ret (.pair (.inl (.fst (.var .zero)))
          (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
            (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
              (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))))))
  have hCencEq : C_enc =
      .ite (.eqN (.fst (.fst (.var .zero))) (.nat (m / 2 + 1)))
        C_encExt
        (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
            (.not (.lt (.nat (m / 2)) (.fst (.fst (.var .zero))))))
          C_encR C_encL) :=
    (slotDynLift_ite_qFree hw0 C encT _ _ _ rfl).trans
      (congrArg (Comp.ite (.eqN (.fst (.fst (.var .zero))) (.nat (m / 2 + 1))) C_encExt)
        ((slotDynLift_ite_qFree hw0 C encT _ _ _ rfl).trans
          (congrArg (fun x => Comp.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
              (.not (.lt (.nat (m / 2)) (.fst (.fst (.var .zero)))))) x C_encL)
            ((slotDynLift_bind hw0 C encT _ _).trans
              (congrArg₂ Comp.bind
                (slotDynLift_ret_qFree hw0 C encT _ rfl)
                ((slotDynLift_bind hw0 C encT _ _).trans
                  (congrArg (Comp.bind C_encRBody)
                    (slotDynLift_ret_qFree hw0 C encT _ rfl))))))))
  -- Decompose `C_encRBody` (`slotSaltEncC true (fsQ q)`)
  let saltE_D : Expr (atomicFsOps ℓ Pt C encT) Γ_srD BV256 :=
    .letE (.fst (.var (.succ .zero)))
      ((Expr.wkTop1 (Γ := saltSlotStAT ℓ Pt :: .prod slotAdT PlainT :: StT :: [(slotOtccaCodec ℓ Pt).Q])
        (saltOfSlotAdExpr ℓ Pt C encT (.var .zero))).renameM (wkBotVar _))
  let keyExt := compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (slotKeyOfC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1 (fsQ q)
      (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
  let keyC_D : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_saltD (.prod derivedMsgKeysT (saltSlotStAT ℓ Pt)) :=
    slotDynLiftC hw0 C encT keyExt
  let idealWkC : Comp (atomicFsOps ℓ Pt C encT) I_pad (slotAdT :: Γ_mkD) wireSaltCtT :=
    slotLiftC hw0 C encT (compWkTop1 (Γ := Γ_mkD) (sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)))
  let idealArgD : Expr (atomicFsOps ℓ Pt C encT) Γ_mkD slotAdT :=
    .fst (.var (.succ (.succ (.succ .zero))))
  let idealRetD : Expr (atomicFsOps ℓ Pt C encT) (wireSaltCtT :: Γ_mkD)
      (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
    .pair (.some (.var .zero))
      (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.var .zero)))
        (.snd (.snd (.var (.succ .zero)))))
  let idealBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD
      (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
    .bind (.bind (.ret idealArgD) idealWkC) (.ret idealRetD)
  let deadRealExt := compilePureExpr (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
    (Γ := .prod (.base .msgKey) slTy :: .base .salt :: slTy ::
      .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
    (.pair (.some (encKE C clampedProtoSignalCodec ℓ encT defaultIdOf 1
        (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero)))))
        (.snd (.var (.succ (.succ (.succ .zero)))))))
      (.pair (.some (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
          (encKE C clampedProtoSignalCodec ℓ encT defaultIdOf 1
            (.fst (.var .zero)) (.fst (.var (.succ (.succ (.succ .zero)))))
            (.snd (.var (.succ (.succ (.succ .zero))))))))
        (.snd (.snd (.var .zero)))))
  let deadRealBrD : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_mkD
      (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt)) :=
    slotDynLiftC hw0 C encT (.ret deadRealExt)
  have hEncRBodyEq : C_encRBody =
      .ite (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true))
        (.ret (.pair .none (.var .zero)))
        (.bind (.ret saltE_D)
          (.bind keyC_D (.ite (.bool true) idealBrD deadRealBrD))) := by
    have hSaltEq : slotDynLiftC hw0 C encT
          (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
            (.ret (saltOfE C clampedProtoSignalCodec ℓ encT defaultIdOf 1
              (Γ := slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
              (.fst (.var (.succ .zero)))))) = .ret saltE_D :=
      slotDynLift_ret_qFree hw0 C encT _ rfl
    have hIdEq : slotDynLiftC hw0 C encT
          (compilePureComp (slotSwMacroBundleExt (Pt := Pt) ℓ C encT)
            (sampleSlotIdealC C clampedProtoSignalCodec ℓ encT defaultIdOf 1 1
              (Γ := .prod (.base .msgKey) slTy :: .base .salt :: slTy ::
                .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
              (.fst (.var (.succ (.succ (.succ .zero))))))) =
        .bind (.ret idealArgD) idealWkC := by
      refine (slotDynLift_bind hw0 C encT _ _).trans
        (congrArg₂ Comp.bind (slotDynLift_ret_qFree hw0 C encT _ rfl) ?_)
      dsimp only [slotDynLiftC, sampleSlotIdealC, slotSwMacroBundleExt, slotSwMacroBundle,
        slotOtccaIface, Iface.withSamp, CryptoGames.OTCCA.Costed.otccaIface,
        CryptoGames.OTCCA.Costed.idealSamplers, ReductionDsl.Samplers.sum, Sum.elim,
        slotAdTy, lctTy, swBaseTy, mapTy, compilePureComp, compWkTop1, L, f]
      rw [← reSampC_elimDynComp, elimDynComp_renameM, elimDynComp_liftStaticC]
      change slotLiftC hw0 C encT (((sampleIdealComp ℓ Pt C encT _).renameM _).renameM _) = idealWkC
      dsimp only [idealWkC, compWkTop1, slotAdT]
      refine congrArg (slotLiftC hw0 C encT) ?_
      refine (Computational.Proofs.WordRAM.Session.FsSimSlotOps.comp_renameM_comp _ _ _).trans ?_
      congr 1; funext _ v; cases v with | zero => rfl | succ w => cases w
    exact (slotDynLift_ite_qFree hw0 C encT _ _ _ rfl).trans
      (congrArg₂ (Comp.ite _)
        (slotDynLift_ret_qFree hw0 C encT _ rfl)
        ((slotDynLift_bind hw0 C encT _ _).trans
          (congrArg₂ Comp.bind hSaltEq
            ((slotDynLift_bind hw0 C encT _ _).trans
              (congrArg (Comp.bind keyC_D)
                ((slotDynLift_ite_qFree hw0 C encT _ _ _ rfl).trans
                  (congrArg (fun x => Comp.ite (.bool true) x deadRealBrD)
                    ((slotDynLift_bind hw0 C encT _ _).trans
                      (congrArg₂ Comp.bind hIdEq
                        (slotDynLift_ret_qFree hw0 C encT _ rfl))))))))))
  -- Sub-arm static instantiation equations via 1-node constructor injectivity on `hInstAt`!
  have hSubInst : ∀ idA idB : IdentityKey,
      instDynComp L idA idB encExtBr =
        slotCompileC C ℓ encT (idsOf idA idB)
          (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
          (.bind (querySlotEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (.var .zero))
            (.ret (.pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))))) ∧
      instDynComp L idA idB encLBr =
        slotCompileC C ℓ encT (idsOf idA idB)
          (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
          (.bind (.ret (.tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))))
            (.bind (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q)
                (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q))
              (.ret (.pair (.inl (.fst (.var .zero)))
                (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                  (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                  (.snd (.var (.succ (.succ (.succ .zero)))))))))) ∧
      instDynComp L idA idB decArmExt =
        slotCompileC C ℓ encT (idsOf idA idB)
          (slotRedDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
            (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))
            (Γ := Γ_q)) ∧
      instDynComp L idA idB keyExt =
        slotCompileC C ℓ encT (idsOf idA idB)
          (slotKeyOfC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (fsQ q)
            (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)) := by
    intro idA idB
    have hH := wireExtExplicit_inst_hdl hℓ hm_le C encT idA idB
    have hEncDec :
        instDynComp L idA idB encArmExt =
          slotCompileC C ℓ encT (idsOf idA idB)
            (slotRedEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
              (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q) (Γ := Γ))
              (fun {Γ} => slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true (fsQ q) (Γ := Γ))
              (Γ := Γ_q)) ∧
        instDynComp L idA idB decArmExt =
          slotCompileC C ℓ encT (idsOf idA idB)
            (slotRedDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 (m / 2)
              (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
              (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))
              (Γ := Γ_q)) := comp_caseSum_inj hH
    obtain ⟨hExtB, hInB⟩ := comp_ite_inj hEncDec.1
    obtain ⟨hRB, hLB⟩ := comp_ite_inj hInB
    obtain ⟨_, hRB2⟩ := comp_bind_inj hRB
    obtain ⟨hER, _⟩ := comp_bind_inj hRB2
    obtain ⟨_, hElse⟩ := comp_ite_inj hER
    obtain ⟨_, hKeyBind⟩ := comp_bind_inj hElse
    obtain ⟨hKey, _⟩ := comp_bind_inj hKeyBind
    exact ⟨hExtB, hLB, hEncDec.2, hKey⟩
  -- Assemble `CompXBSum` on `C_encRBody` & `C_encR`!
  obtain ⟨X_wkD, hWkSumD, hWkLeD⟩ := compXBSum_slot_sampleIdealComp hWin hw0 hLaw hPtFixed
    hℓ hWRAM C encT (qep := qep) (q := q) (Γ := Γ_mkD)
  let P_idD : Env Γ_mkD → Prop := fun ρ' =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl (envTl ρ')))).1 ∧
    ValFitsW w (aEnc ℓ Pt) slotAdT (envHd (envTl (envTl (envTl ρ')))).1
  have hId1D := compXBSum_bind_of_finite hfin (.ret idealArgD _ fun _ => le_refl 0) hWkSumD P_idD
    (fun _ a => SlotAdBound (sessSendMaxSlot ℓ) a ∧ ValFitsW w (aEnc ℓ Pt) slotAdT a)
    (fun _ => 1210000 * ℓ + 2 ^ 30)
    (fun ρ' hp a ha => by
      cases mem_gsupp_pure ha
      dsimp only [P_idD, Γ_mkD, Γ_saltD, Γ_srD, Γ_encD, Γ_core] at ρ' hp ⊢
      cases ρ' with | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with
      | cons _ r3 => cases r3 with | cons _ _ => exact hp)
    (fun ρ' _ a ha => hWkLeD (.cons a ρ') ha.1 ha.2)
  have hId2D := compXBSum_bind_of_finite hfin hId1D.1 (.ret idealRetD _ fun _ => le_refl 0) P_idD
    (fun _ _ => True) (fun _ => 0) (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_refl 0)
  have hDeadSum : CompXBSum A E EC deadRealBrD (exactX A E EC deadRealBrD) :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin deadRealBrD)
  let X_iteTrue : Env Γ_mkD → ℕ := fun ρ' =>
    if (Expr.bool (O := atomicFsOps ℓ Pt C encT) true).eval ρ' then
      bindSumBound I_pad A (.bind (.ret idealArgD) idealWkC)
        (bindSumBound I_pad A (.ret idealArgD) (fun _ => 0) X_wkD P_idD
          (fun _ => 1210000 * ℓ + 2 ^ 30))
        (fun _ => 0) P_idD (fun _ => 0) ρ'
    else exactX A E EC deadRealBrD ρ'
  have hIteTrueSum : CompXBSum A E EC (.ite (.bool true) idealBrD deadRealBrD) X_iteTrue :=
    .ite _ _ _ _ _ X_iteTrue hId2D.1 hDeadSum fun ρ' => by
      change 0 + X_iteTrue ρ' ≤ X_iteTrue ρ'; rw [Nat.zero_add]
  have hKeySum : CompXBSum A E EC keyC_D (exactX A E EC keyC_D) :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin keyC_D)
  have hMaxKey : maxLIdsC (reSampC f keyExt) = 0 :=
    slotWire_maxLIds_key (q := q) hw0 C encT
  let P_saltD : Env Γ_saltD → Prop := fun ρ1 =>
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl (envTl ρ1))).1 ∧
    ValFitsW w (aEnc ℓ Pt) slotAdT (envHd (envTl (envTl ρ1))).1
  have hAfterSalt := compXBSum_bind_of_finite hfin hKeySum hIteTrueSum P_saltD
    (fun _ _ => True) (fun _ => 1210000 * ℓ + 2 ^ 30)
    (fun _ _ _ _ => trivial)
    (fun ρ1 hp kv _ => by
      dsimp only [X_iteTrue, Expr.eval]; simp only [↓reduceIte]
      have hp' : P_idD (.cons kv ρ1) := hp
      rw [hId2D.2 (.cons kv ρ1) hp', hId1D.2 (.cons kv ρ1) hp']
      omega)
  let P_srD : Env Γ_srD → Prop := fun ρ0 =>
    ∃ bound < fsQ q, SaltSlotOK bound (envHd ρ0) ∧
    ValFitsW w (aEnc ℓ Pt) (saltSlotStAT ℓ Pt) (envHd ρ0) ∧
    ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd (envTl ρ0)) ∧
    ValFitsW w (aEnc ℓ Pt) StT (envHd (envTl (envTl ρ0))) ∧
    ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q (envHd (envTl (envTl (envTl ρ0)))) ∧
    SlotAdBound (sessSendMaxSlot ℓ) (envHd (envTl ρ0)).1
  have hSaltBind := compXBSum_bind_of_finite hfin (.ret saltE_D _ fun _ => le_refl 0)
    hAfterSalt.1 P_srD
    (fun ρ0 s0 => ValFitsW w (aEnc ℓ Pt) BV256 s0 ∧ P_saltD (.cons s0 ρ0))
    (fun _ => fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30))
    (fun ρ0 hp s0 hs0 => by
      cases mem_gsupp_pure hs0
      obtain ⟨_, _, _, _, hamF, _, _, hadB⟩ := hp
      exact ⟨Computational.Proofs.WordRAM.Session.FsSimSlotBase.valFitsW_bv256 hWin.1 _, hadB, hamF.1⟩)
    (fun ρ0 hp s0 ⟨hs0F, hps⟩ => by
      rw [hAfterSalt.2 (.cons s0 ρ0) hps]
      obtain ⟨bound, hbnd, hsOK, hsrF, hamF, hstF, hqvF, _⟩ := hp
      dsimp only [Γ_srD, Γ_encD, Γ_core] at ρ0 hsrF hamF hstF hqvF ⊢
      cases ρ0 with | cons sr r1 => cases r1 with | cons am r2 => cases r2 with
      | cons st r3 => cases r3 with | cons qv r4 => cases r4 with | cons ids r5 => cases r5 with
      | nil =>
        let ρ_k : Env [BV256, saltSlotStAT ℓ Pt, .prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q] :=
          .cons s0 (.cons sr (.cons am (.cons st (.cons qv .nil))))
        have htrK0 := exactX_slotDynLift_le (n_red := n_red) hw0 hLaw C encT ids.1 ids.2
          keyExt hMaxKey ρ_k
        have hEqK := congrArg (fun x => exactX A E EC (slotLiftC hw0 C encT x) ρ_k)
          (hSubInst ids.1 ids.2).2.2.2
        have htrK := htrK0.trans hEqK.le
        have hKeyOK := slotLiftC_slotKeyOfC_ok (Pt := Pt) (ℓ := ℓ) (n := n_red) hWin hw0 hℓ hWRAM
          C encT (idsOf ids.1 ids.2) (fsQ q) bound hqR32 (by omega)
          (Γ := .prod (slotAdTy Pt ℓ) (.base .plain) :: .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
        have hkx := (exactX_le_dynX_slot (n := n_red) hw0 C encT _ ρ_k).trans
          (hKeyOK.dyn ρ_k hsOK ⟨hs0F, hsrF, hamF, hstF, hqvF, trivial⟩)
        exact (Nat.add_le_add_right (htrK.trans hkx) _).trans (by omega))
  let X_encRBody : Env Γ_srD → ℕ := fun ρ0 =>
    if (Expr.caseOpt (.fst (.var .zero)) (.bool false) (.bool true) :
        Expr (atomicFsOps ℓ Pt C encT) Γ_srD .bool).eval ρ0
    then 0
    else bindSumBound I_pad A (.ret saltE_D) (fun _ => 0)
      (bindSumBound I_pad A keyC_D (exactX A E EC keyC_D) X_iteTrue P_saltD
        (fun _ => 1210000 * ℓ + 2 ^ 30))
      P_srD (fun _ => fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30)) ρ0
  have hEncRBodySum : CompXBSum A E EC C_encRBody X_encRBody := by
    rw [hEncRBodyEq]
    refine .ite _ _ _ _ _ X_encRBody (.ret _ _ fun _ => le_refl 0) hSaltBind.1 fun ρ0 => ?_
    have hex0 : exprExtra E (.caseOpt (.fst (.var .zero)) (.bool false) (.bool true) :
        Expr (atomicFsOps ℓ Pt C encT) Γ_srD .bool) ρ0 = 0 := by
      dsimp only [Γ_srD] at ρ0 ⊢
      cases ρ0 with | cons sr _ =>
        dsimp only [exprExtra, Expr.eval]; simp only [Env.get_cons_zero]
        cases sr.1 <;> rfl
    rw [hex0, Nat.zero_add]
  let P_encD : Env Γ_encD → Prop := fun ρ =>
    (∃ bound < fsQ q, ∀ i, SaltSlotOK bound ((envHd (envTl ρ)).2 i)) ∧
    ValFitsW w (aEnc ℓ Pt) (.prod slotAdT PlainT) (envHd ρ) ∧
    ValFitsW w (aEnc ℓ Pt) StT (envHd (envTl ρ)) ∧
    ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q (envHd (envTl (envTl ρ))) ∧
    SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1
  let retEncR : Expr (atomicFsOps ℓ Pt C encT)
      (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt) :: Γ_srD)
      (.prod (slotOtccaCodec ℓ Pt).R StT) :=
    .pair (.inl (.fst (.var .zero)))
      (.pair (.fst (.var (.succ (.succ (.succ .zero)))))
        (.tset (.snd (.var (.succ (.succ (.succ .zero)))))
          (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero))))
  have hEncR_mid := compXBSum_bind_of_finite hfin hEncRBodySum
    (.ret retEncR (fun _ => 0) fun _ => le_refl 0) P_srD (fun _ _ => True) (fun _ => 0)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_refl 0)
  let getSrE : Expr (atomicFsOps ℓ Pt C encT) Γ_encD (saltSlotStAT ℓ Pt) :=
    .tget (.snd (.var (.succ .zero))) (.fst (.fst (.var .zero)))
  have hEncR_all := compXBSum_bind_of_finite hfin
    (.ret getSrE (fun _ => 0) fun _ => le_refl 0)
    hEncR_mid.1 P_encD
    (fun ρ sr => P_srD (.cons sr ρ))
    (fun _ => fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30))
    (fun ρ ⟨⟨bound, hbnd, hR⟩, hamF, hstF, hqvF, hadB⟩ sr hsr => by
      cases mem_gsupp_pure hsr
      dsimp only [P_srD, Γ_srD, Γ_encD, Γ_core] at ρ hR hamF hstF hqvF hadB ⊢
      cases ρ with | cons am r1 => cases r1 with | cons st r2 => cases r2 with
      | cons qv r3 => cases r3 with | cons ids _ =>
        exact ⟨bound, hbnd, hR am.1.1, hstF.2 am.1.1 hamF.1.1, hamF, hstF, hqvF, hadB⟩)
    (fun ρ _ sr hsr => by
      rw [hEncR_mid.2 (.cons sr ρ) hsr]
      dsimp only [X_encRBody]
      split_ifs
      · omega
      · rw [hSaltBind.2 (.cons sr ρ) hsr]; omega)
  have hEncExtSum : CompXBSum A E EC C_encExt (exactX A E EC C_encExt) :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin C_encExt)
  have hEncLSum : CompXBSum A E EC C_encL (exactX A E EC C_encL) :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin C_encL)
  let X_encInner : Env Γ_encD → ℕ := fun ρ =>
    if (Expr.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
        (.not (.lt (.nat (m / 2)) (.fst (.fst (.var .zero))))) :
        Expr (atomicFsOps ℓ Pt C encT) Γ_encD .bool).eval ρ then
      bindSumBound I_pad A (.ret getSrE)
        (fun _ => 0)
        (bindSumBound I_pad A C_encRBody X_encRBody (fun _ => 0) P_srD (fun _ => 0))
        P_encD (fun _ => fsQ q * 2 ^ 16 + 18 + (1210000 * ℓ + 2 ^ 30)) ρ
    else exactX A E EC C_encL ρ
  have hEncInnerSum : CompXBSum A E EC
      (.ite (.and (.not (.lt (.fst (.fst (.var .zero))) (.nat 1)))
          (.not (.lt (.nat (m / 2)) (.fst (.fst (.var .zero)))))) C_encR C_encL)
      X_encInner :=
    .ite _ _ _ _ _ X_encInner hEncR_all.1 hEncLSum fun ρ => by
      change 0 + X_encInner ρ ≤ X_encInner ρ; rw [Nat.zero_add]
  let X_encD : Env Γ_encD → ℕ := fun ρ =>
    if (Expr.eqN (.fst (.fst (.var .zero))) (.nat (m / 2 + 1)) :
        Expr (atomicFsOps ℓ Pt C encT) Γ_encD .bool).eval ρ then
      exactX A E EC C_encExt ρ
    else X_encInner ρ
  have hCencSum : CompXBSum A E EC C_enc X_encD := by
    rw [hCencEq]
    exact .ite _ _ _ _ _ X_encD hEncExtSum hEncInnerSum fun ρ => by
      change 0 + X_encD ρ ≤ X_encD ρ; rw [Nat.zero_add]
  have hCdecSum : CompXBSum A E EC C_dec (exactX A E EC C_dec) :=
    compXBSum_of_compXB (compXB_exactX A E EC hfin C_dec)
  let C_core : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ_core (.prod (slotOtccaCodec ℓ Pt).R StT) :=
    .caseSum (.var (.succ .zero)) C_enc C_dec
  let X_core : Env Γ_core → ℕ := fun ρ =>
    match envHd (envTl ρ) with
    | .inl am => X_encD (.cons am ρ)
    | .inr ac => exactX A E EC C_dec (.cons ac ρ)
  have hCoreSum : CompXBSum A E EC C_core X_core := by
    refine .caseSum (.var (.succ .zero)) C_enc C_dec X_encD (exactX A E EC C_dec) X_core
      hCencSum hCdecSum fun ρ => ?_
    dsimp only [X_core, Γ_core] at ρ ⊢
    cases ρ with | cons st r1 => cases r1 with | cons qv _ =>
      dsimp only [exprExtra, Expr.eval, envHd, envTl]
      simp only [Env.get_cons_zero, Env.get_cons_succ]
      cases qv <;> simp only [Sum.elim_inl, Sum.elim_inr, Nat.zero_add, le_rfl]
  have hHdlEq : R_dyn.handle = dynHandleWrap C_core :=
    fsLiftRest1_elimDynRed_handle hw0 C encT R_ext
  have hLayH : LayoutOK (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst (compReq E EC R_dyn.handle) := by
    rw [hHdlEq]
    have hArms := slotSw_four_dyn_arms_nodes (ℓ := ℓ) (q := q) (m := m) hw0 C encT
    exact mkSlotHandleLayoutOK hWin C encT C_enc C_dec hArms.2.2.1 hArms.2.2.2
  refine ⟨⟨mkSlotLayoutOK hWin hPtFixed hℓ hWRAM C encT _ hNodesI, hLayH,
      mkSlotLayoutOK hWin hPtFixed hℓ hWRAM C encT _ hNodesF⟩,
    hQueries, ?_⟩
  let XS : Env [R_dyn.σ, (slotOtccaCodec ℓ Pt).Q] → ℕ := fun ρ =>
    X_core (.cons (envHd ρ).1 (.cons (envHd (envTl ρ)) (.cons (envHd ρ).2 .nil)))
  have hXSSum : CompXBSum A E EC R_dyn.handle XS := by
    rw [hHdlEq]
    have hRenSum := hCoreSum.renameM (ren3 (Γ := [StT.prod (IdsT ℓ Pt), (slotOtccaCodec ℓ Pt).Q]))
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
          have henv : envRen ren3 (.cons ((Expr.fst .v2 :
              Expr (atomicFsOps ℓ Pt C encT) _ StT).eval ρ3) ρ3) =
              .cons (ρ3.get (.succ (.succ .zero))).1
                (.cons (ρ3.get .zero) (.cons (ρ3.get (.succ .zero)) .nil)) := by
            cases ρ3 with | cons _ r1 => cases r1 with | cons _ r2 => cases r2 with | cons _ _ => rfl
          rw [henv, Nat.zero_add]⟩)
    have h2 : CompXBSum A E EC
        (.bind (.ret .v2)
          (.bind (.ret (.fst .v2))
            (.bind (C_core.renameM ren3) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
        (fun ρ2 => X_core (.cons (ρ2.get (.succ .zero)).1
          (.cons (ρ2.get (.succ (.succ .zero))) (.cons (ρ2.get .zero) .nil)))) :=
      .bind _ _ (fun _ => 0) _ _ (.ret _ _ fun _ => le_refl 0) h3
        (fun ρ2 => ⟨Nat.zero_le _, fun x hx => by cases mem_gsupp_pure hx; rw [Nat.zero_add]; rfl⟩)
    refine .bind _ _ (fun _ => 0) _ XS (.ret _ _ fun _ => le_refl 0) h2
      (fun ρ1 => ⟨Nat.zero_le _, fun x hx => by
        cases mem_gsupp_pure hx
        cases ρ1 with | cons _ r1 => cases r1 with | cons _ _ => rw [Nat.zero_add]; rfl⟩)
  have hQok_to_Qin : ∀ t : (SlotG Pt ℓ).Domain,
      sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red →
      slotQueryFit ℓ n_red t ∧ natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
    fun t ⟨⟨hqf, h60, _⟩, _⟩ => ⟨hqf, slotNatFit60_to_natFieldsFit hWin.1 t h60⟩
  -- Bound `XS ≤ fsSlotActualXS ℓ n_red q`!
  have hXS_le : ∀ xIn k t s, k < fsQ q →
      (sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red) →
      DynReach xIn (k + 1) s →
      XS (.cons s (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ≤ fsSlotActualXS ℓ n_red q := by
    intro ⟨⟨idA, idB⟩, ⟨⟩⟩ k t ⟨st, ids⟩ hk ht ⟨hids, _, hstFit, hWR, _⟩
    dsimp only at hids; subst hids
    have hQin := hQok_to_Qin t ht
    have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    let b0 := fsQ q - (k + 1)
    have hb32 : b0 + 1 < 2 ^ 32 := by dsimp only [b0]; omega
    obtain ⟨hInstExt, hInstL, hInstDec, _⟩ := hSubInst idA idB
    rcases t with ⟨a, pm⟩ | ⟨a, c⟩
    · have hadB := slotQueryFit_enc_bound a pm hQin.1
      have hamLen : (BitCodec.encode (slotAdOfV (ℓ := ℓ) (slotAdV (ℓ := ℓ) a), pm)).length ≤
          sessSendMaxSlot ℓ := by
        rw [slotAdOfV_slotAdV]
        have h1 := encode_sum_inl_len
          (α := (ℕ × (CryptoGames.SM.Construction.Header Pt ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) × Plain ℓ)
          (β := (ℕ × (CryptoGames.SM.Construction.Header Pt ×
            CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart)) ×
            LibsignalCiphertextWithSalt32) (a, pm)
        have hqf0 : slotQueryFit ℓ n_red (.inl (a, pm)) := hQin.1
        dsimp only [slotQueryFit] at hqf0; omega
      change X_encD (.cons (slotAdV a, pm)
          (.cons st (.cons (.inl (slotAdV a, pm)) (.cons (idA, idB) .nil)))) ≤
        fsSlotActualXS ℓ n_red q
      dsimp only [X_encD]
      split_ifs with heqK
      · -- `C_encExt` (`querySlotEncC`)
        let ρ_s : Env [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q] :=
          .cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) .nil))
        have hMaxExt : maxLIdsC (reSampC f encExtBr) = 0 :=
          maxLIdsC_reSampC_slotSw_b hw0 C encT _
        have htr0 := exactX_slotDynLift_le (n_red := n_red) hw0 hLaw C encT idA idB
          encExtBr hMaxExt ρ_s
        have hEqE := congrArg (fun x => exactX A E EC (slotLiftC hw0 C encT x) ρ_s) hInstExt
        have htr := htr0.trans hEqE.le
        let PExt : Env [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q] → Prop :=
          fun ρ => (BitCodec.encode (slotAdOfV (ℓ := ℓ) (envHd ρ).1, (envHd ρ).2)).length ≤ sessSendMaxSlot ℓ
        have hqOK := slotLiftC_querySlotEncC_ok (n := n_red) (P := PExt) hWin hw0 hℓ C encT
          (x := .var .zero) rfl
          (fun ρ hp _ => by cases ρ with | cons _ _ => exact ⟨trivial, rfl, hp⟩)
        let retExtE : Expr (atomicFsOps ℓ Pt C encT)
            (.opt wireSaltCtT :: [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q])
            (.prod (slotOtccaCodec ℓ Pt).R StT) :=
          .pair (.inl (.var .zero)) (.var (.succ (.succ .zero)))
        have hRetExtOK := SessOK.ret (w := w) (enc := aEnc ℓ Pt) A
          (slotSiteD ℓ Pt C encT w hw0 n_red)
          (e := retExtE)
          (P := fun ρ' : Env (.opt wireSaltCtT :: [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q]) =>
            PExt (envTl ρ') ∧
            (BitCodec.encode ((envHd ρ').map wireSaltCtOfV)).length ≤ fsSlotAnsCap ℓ .enc)
          (Q := fun _ _ => True) (B := 0)
          (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
        have hExtOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n_red) PExt
            (slotLiftC hw0 C encT (.bind (.bind (.ret (.var .zero))
                (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))
              (.ret retExtE)))
            (fun _ _ => True) (10000 * ℓ + 2 ^ 30) :=
          sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ (.ret retExtE))
            ((SessOK.bind (Qb := fun _ _ => True) hqOK hRetExtOK).conseq
              (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))
        have hstat := sessOK_exactX_le hw0 C encT hExtOK ρ_s hamLen ⟨hqvFit, hstFit, hqvFit, trivial⟩
        exact htr.trans (hstat.trans (slotWire_encExt_le_actualXS ℓ n_red q))
      · dsimp only [X_encInner]
        split_ifs with hRange
        · -- `C_encR` (`slotSaltEncC true`)
          let ρ_e : Env Γ_encD :=
            .cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) (.cons (idA, idB) .nil)))
          have hp_e : P_encD ρ_e := ⟨⟨b0, Nat.sub_lt (Nat.zero_lt_of_lt hk) (Nat.succ_pos k),
            hWR.2⟩, hqvFit, hstFit, hqvFit, hadB⟩
          rw [hEncR_all.2 ρ_e hp_e]
          exact slotWire_encR_le_actualXS ℓ n_red q
        · -- `C_encL` (`slotSaltEncC false`)
          let ρ_s : Env [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q] :=
            .cons (slotAdV a, pm) (.cons st (.cons (.inl (slotAdV a, pm)) .nil))
          have hMaxL : maxLIdsC (reSampC f encLBr) = 0 :=
            slotWire_maxLIds_encL (q := q) hw0 C encT
          have htr0 := exactX_slotDynLift_le (n_red := n_red) hw0 hLaw C encT idA idB
            encLBr hMaxL ρ_s
          have hEqL := congrArg (fun x => exactX A E EC (slotLiftC hw0 C encT x) ρ_s) hInstL
          have htr := htr0.trans hEqL.le
          let PL : Env [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q] → Prop :=
            fun ρ => (∀ i, SaltSlotOK b0 ((envHd (envTl ρ)).1 i)) ∧
              SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).1
          have hMidL := (slotLiftC_slotSaltEncC_false_ok (Pt := Pt) (ℓ := ℓ) (n := n_red)
            hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB) (fsQ q) b0 hqR32 hb32
            (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)).conseq
            (P' := fun ρ' : Env (saltSlotStAT ℓ Pt :: [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q]) =>
              PL (envTl ρ') ∧ SaltSlotOK b0 (envHd ρ'))
            (fun _ h => ⟨h.2, h.1.2⟩) (fun _ _ _ _ => trivial) le_rfl
          let getSlE : Expr (atomicFsOps ℓ Pt C encT)
              [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q] (saltSlotStAT ℓ Pt) :=
            .tget (.fst (.var (.succ .zero))) (.fst (.fst (.var .zero)))
          let retLE : Expr (atomicFsOps ℓ Pt C encT)
              (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt) :: saltSlotStAT ℓ Pt ::
                [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q])
              (.prod (slotOtccaCodec ℓ Pt).R StT) :=
            .pair (.inl (.fst (.var .zero)))
              (.pair (.tset (.fst (.var (.succ (.succ (.succ .zero)))))
                (.fst (.fst (.var (.succ (.succ .zero))))) (.snd (.var .zero)))
                (.snd (.var (.succ (.succ (.succ .zero))))))
          have hGetSlOK := SessOK.ret (w := w) (enc := aEnc ℓ Pt) A
            (slotSiteD ℓ Pt C encT w hw0 n_red)
            (e := getSlE) (P := PL) (Q := fun _ x => SaltSlotOK b0 x) (B := 0)
            (fun _ _ _ => ⟨trivial, trivial⟩)
            (fun ρ hp _ => by cases ρ with | cons _ r1 => cases r1 with | cons _ _ => exact hp.1 _)
            (fun _ _ _ => le_refl 0)
          have hRetLOK := SessOK.ret (w := w) (enc := aEnc ℓ Pt) A
            (slotSiteD ℓ Pt C encT w hw0 n_red)
            (e := retLE)
            (P := fun ρ'' : Env (.prod (.opt wireSaltCtT) (saltSlotStAT ℓ Pt) :: saltSlotStAT ℓ Pt ::
                [.prod slotAdT PlainT, StT, (slotOtccaCodec ℓ Pt).Q]) =>
              (PL (envTl (envTl ρ'')) ∧ SaltSlotOK b0 (envHd (envTl ρ''))) ∧ True)
            (Q := fun _ _ => True) (B := 0)
            (fun _ _ _ => ⟨trivial, ⟨⟨trivial, trivial, trivial⟩, trivial⟩⟩)
            (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)
          have hLOK : SessOK w (aEnc ℓ Pt) A (slotSiteD ℓ Pt C encT w hw0 n_red) PL
              (slotLiftC hw0 C encT (.bind (.ret getSlE)
                (.bind (slotCompileC C ℓ encT (idsOf idA idB)
                    (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false (fsQ q)
                      (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)))
                  (.ret retLE))))
              (fun _ _ => True) (fsQ q * 2 ^ 16 + 40000 * ℓ + 2 ^ 29) :=
            sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT (.ret getSlE) _)
              ((SessOK.bind (Qb := fun _ _ => True) hGetSlOK
                (sessOK_of_cm_eq hw0 C encT (slotLiftC_bind_eq hw0 C encT _ (.ret retLE))
                  (SessOK.bind (Qb := fun _ _ => True) hMidL hRetLOK))).conseq
                (fun _ h => h) (fun _ _ _ _ => trivial) (by omega))
          have hstat := sessOK_exactX_le hw0 C encT hLOK ρ_s ⟨hWR.1, hadB⟩ ⟨hqvFit, hstFit, hqvFit, trivial⟩
          exact htr.trans (hstat.trans (slotWire_encL_le_actualXS ℓ n_red q))
    · -- `C_dec` (`slotRedDecC` with `capFs ℓ n_red`!)
      have hbd := slotPairFit_dec_bounds a c ht.1
      dsimp only [XS, X_core, slotOtccaCodec, envHd, envTl]
      let ac := (slotAdV (ℓ := ℓ) (Pt := Pt) a, wireSaltCtV (ℓ := ℓ) (Pt := Pt) c)
      let ρ_d : Env [.prod slotAdT wireSaltCtT, StT, (slotOtccaCodec ℓ Pt).Q] :=
        .cons ac (.cons st (.cons (.inr ac) .nil))
      have hMaxD : maxLIdsC (reSampC f decArmExt) = 0 :=
        slotWire_maxLIds_decArm (q := q) (m := m) hw0 C encT
      have htr0 := exactX_slotDynLift_le (n_red := n_red) hw0 hLaw C encT idA idB
        decArmExt hMaxD ρ_d
      have hEqD := congrArg (fun x => exactX A E EC (slotLiftC hw0 C encT x) ρ_d) hInstDec
      have htr := htr0.trans hEqD.le
      have hDecL := slotLiftC_slotSaltDecC_cap_ok (Pt := Pt) (ℓ := ℓ) (n := n_red)
        hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB)
        (capFs ℓ n_red) (capFs_le_sessQueryMaxSlot ℓ n_red)
        true false (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
      have hDecR := slotLiftC_slotSaltDecC_cap_ok (Pt := Pt) (ℓ := ℓ) (n := n_red)
        hWin hw0 hPtLe hPtEq hℓ hWRAM C encT (idsOf idA idB)
        (capFs ℓ n_red) (capFs_le_sessQueryMaxSlot ℓ n_red)
        false true (fsQ q) b0 hqR32 hb32 (Γ := .prod (.tbl slTy) (.tbl slTy) :: Γ_q)
      have hDecOK := slotLiftC_slotRedDecC_cap_ok (slTy := slTy) (srTy := slTy)
        hWin hw0 hℓ C encT (idsOf idA idB) (capFs ℓ n_red) (m / 2) hk32
        (SaltSlotOK b0) (SaltSlotOK (b0 + 1)) (SaltSlotOK b0) (SaltSlotOK (b0 + 1))
        (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
        (fun _ h => saltSlotOK_mono (Nat.le_succ _) h)
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false (fsQ q) (Γ := Γ))
        (fun {Γ} => slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true (fsQ q) (Γ := Γ))
        (BL := 340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)
        (BR := 340 * capFs ℓ n_red + 3000 * ℓ + fsQ q * 2 ^ 16 + 2 ^ 28)
        (Γ := Γ_q) hDecL hDecR
      have hstat := sessOK_exactX_le hw0 C encT hDecOK ρ_d ⟨hWR.1, hWR.2, hbd.1, hbd.2.1, hbd.2.2⟩
        ⟨hqvFit, hstFit, hqvFit, trivial⟩
      exact htr.trans (hstat.trans (slotWire_dec_le_actualXS ℓ n_red q))
  -- Helper: `SlotWireReach` preservation on static `RL0.handle` using `SlotRespOK`!
  have hWR_step := dynFsSlotWireRed_active_hWR_step (n_red := n_red) (qep := qep) (q := q) (m := m)
    hWin hPtFixed hℓ hq32 hWRAM C encT hm_le
  obtain ⟨hQOutI, hQOutS, hQOutF⟩ :=
    dynFsSlotWireRed_active_qout (n_red := n_red) (q := q) (m := m) hw0 hℓ C encT hm_le
  -- 3. Package `DynReach`, `hInitReach`, `hRtime`, `hFits*`, `hQOut*`!
  refine ⟨DynReach, XI, XS, XF, hXISum, hXI_le, hXSSum, hXS_le, hXFSum, hXF_le,
    fun xIn v hv => ?_,
    fun xIn k t s hk ht hR v hv => ?_,
    fun xIn hxIn => ?_,
    fun xIn k t s hk ht hR => ?_,
    fun _ _ s b _ hR => ?_,
    fun xIn => ?_,
    fun xIn k t s _ ht hR => ?_,
    fun _ _ s b _ _ => ?_⟩
  · -- `hInitReach`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩
    let RT := slotWire_atomic_runtime (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed
      C idA idB encT hℓ hq32 hWRAM hm_le
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynInitWrap hw0 C encT _ idA idB hv
    have hv0' := mem_gsupp_slotDynLift_fsCov (n_red := n_red) hw0 C encT idA idB R_ext.init
      (hInstInit idA idB) (.cons () .nil) v0 hv0
    have hR0 := RT.choose_spec.1 v0 hv0'
    dsimp only [fsSlotWireRedAtomic, compilePureRed, slotWireRedProg, emptySaltSlotStE,
      compilePureComp, compilePureExpr, reSampC, liftC, qFree, ↓reduceIte, Comp.inlR, wireEval] at hv0'
    cases mem_gsupp_pure hv0'
    exact ⟨rfl, le_rfl,
      ⟨fun _ _ => ⟨trivial, Nat.two_pow_pos w, fun _ h => nomatch h⟩,
       fun _ _ => ⟨trivial, Nat.two_pow_pos w, fun _ h => nomatch h⟩⟩,
      ⟨fun _ => ⟨trivial, by change 0 ≤ fsQ q - fsQ q; omega⟩,
       fun _ => ⟨trivial, by change 0 ≤ fsQ q - fsQ q; omega⟩⟩, hR0⟩
  · -- `hRtime`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; rcases s with ⟨st, ids⟩
    obtain ⟨hids, _, hstFit, hWR, hRTst⟩ := hR; rcases hids with rfl
    have hQin := hQok_to_Qin t ht
    have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    let RT := slotWire_atomic_runtime (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed
      C idA idB encT hℓ hq32 hWRAM hm_le
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT R_ext] at hv
    obtain ⟨v0, hv0, rfl⟩ := mem_gsupp_dynHandleWrap hw0 C encT _ st ((slotOtccaCodec ℓ Pt).qenc t) idA idB hv
    have hv0' := mem_gsupp_slotDynLift_fsCov (n_red := n_red) hw0 C encT idA idB R_ext.handle
      (hInstHdl idA idB) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) v0 hv0
    have hv0_adv := mem_gsupp_slotDynLift_at (n_red := n_red) hw0 C encT idA idB R_ext.handle
      (hInstHdl idA idB) (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) v0 hv0
    obtain ⟨hResp, htime, hRT'⟩ := RT.choose_spec.2.2 k t st hk hQin hRTst v0 hv0'
    have hStatFS := RT.choose_spec.2.1 k t st hQin hRTst
    have hv0Fit := compFitsW_val w (aEnc ℓ Pt) A _
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) ⟨hstFit, hqvFit, trivial⟩ hStatFS v0 hv0'
    have hWR' := hWR_step idA idB k t st v0 hk ht.1 ⟨hstFit, hqvFit, trivial⟩ hWR hv0_adv hResp
    exact ⟨htime, postStep_of_slotRespOK hLaw hℓ t v0.1 hResp,
      ⟨rfl, Nat.le_of_lt hk, hv0Fit.2, hWR', hRT'⟩⟩
  · -- `hFitsI`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; have _ := hxIn
    rw [fsLiftRest1_elimDynRed_init hw0 C encT R_ext]
    exact compFitsW_dynInitWrap hWin.1 hw0 C encT (slotDynLiftC hw0 C encT R_ext.init) idA idB
      (compFitsW_wireInit (ℓ := ℓ) (n_red := n_red) (q := q) (m := m) hw0 C encT idA idB)
  · -- `hFitsS`
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; rcases s with ⟨st, ids⟩
    obtain ⟨hids, _, hstFit, _, hRTst⟩ := hR; rcases hids with rfl
    have hQin := hQok_to_Qin t ht
    have hqvFit := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
    let RT := slotWire_atomic_runtime (n_red := n_red) (qep := qep) (q := q) hWin hLaw hPtFixed
      C idA idB encT hℓ hq32 hWRAM hm_le
    have hStatFS := RT.choose_spec.2.1 k t st hQin hRTst
    rw [fsLiftRest1_elimDynRed_handle hw0 C encT R_ext]
    refine compFitsW_dynHandleWrap hWin.1 hw0 C encT (slotDynLiftC hw0 C encT R_ext.handle)
      st ((slotOtccaCodec ℓ Pt).qenc t) idA idB hstFit hqvFit ?_
    exact compFitsW_slotDynLift_fsCov hWin hw0 C encT idA idB R_ext.handle (hInstHdl idA idB)
      (.cons st (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)) hStatFS
  · -- `hFitsF`
    rcases s with ⟨st, ids⟩; obtain ⟨_, _, hstFit, _, _⟩ := hR
    rw [fsLiftRest1_elimDynRed_finish hw0 C encT R_ext]
    exact compFitsW_dynFinishWrap hWin.1 hw0 C encT (slotDynLiftC hw0 C encT R_ext.finish)
      st b ids.1 ids.2 hstFit trivial
      (compFitsW_wireFinish (ℓ := ℓ) (n_red := n_red) (q := q) (m := m) hw0 C encT st b ids.1 ids.2)
  · -- `hQOutI`
    exact hQOutI xIn
  · -- `hQOutS`
    have _ := k
    rcases xIn with ⟨⟨idA, idB⟩, ⟨⟩⟩; rcases s with ⟨st, ids⟩
    obtain ⟨hids, _, _, _, _⟩ := hR; rcases hids with rfl
    exact hQOutS idA idB t st ht
  · -- `hQOutF`
    exact hQOutF s b

attribute [local semireducible] compFitsW compQFit

end WireActiveBundle

end RuntimeBundles

/-! ## §4. Unified `SlotG → SlotG` Closer & Exported `SessAdv1Spec` Theorems -/

section MainSpecs

private theorem shortAnsNonemptyAt_slotSum {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) := by
  rintro (pq | (am | ac))
  · obtain ⟨a, ha⟩ := hNEPrim pq
    exact ⟨a, (shortAnsAt_sum_inl_iff (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) bPrim (sessSlotAnsCap ℓ) pq a).2 ha⟩
  · refine ⟨(none : Option LibsignalCiphertextWithSalt32),
      (shortAnsAt_sum_inr_iff (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) bPrim (sessSlotAnsCap ℓ) (.inl am) none).2 ?_⟩
    dsimp only [ShortAnsAt, sessSlotAnsCap]
    rw [slotG_sigma_split (.inl am) none, List.length_append, encode_option_none_len]; omega
  · refine ⟨(none : Option (Plain ℓ)),
      (shortAnsAt_sum_inr_iff (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) bPrim (sessSlotAnsCap ℓ) (.inr ac) none).2 ?_⟩
    dsimp only [ShortAnsAt, sessSlotAnsCap]
    rw [slotG_sigma_split (.inr ac) none, List.length_append, encode_option_none_len]; omega

private theorem fsSlot_total_time_le {ℓ w n_red qep q cI cS cF rI rS rF lI lS lF : ℕ}
    {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hcI : cI ≤ 2 ^ 28 + 2 ^ 20 * fsQ q)
    (hcS : cS ≤ 2 ^ 28 + 2 ^ 20 * fsQ q)
    (hcF : cF ≤ 2 ^ 28 + 2 ^ 20 * fsQ q) :
    let hw0 := pos_of_ramWordWindow hWin
    let cc := dynFsSlotCC ℓ Pt w hw0 n_red q
    let pcI := initPCN cc (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst rI (fsSlotActualXI q) lI
      (dynInTy .unit) .unit
    let pcS := handlePCN cc (fsFB ℓ n_red) fsDst rS (fsSlotActualXS ℓ n_red q) lS
      (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).R
    let pcF := finishPCN cc (fsFB ℓ n_red) fsDst rF fsSlotActualXF lF .bool .bool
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
    dynOneStageGameCodecCode, fsOtherTD, fsOtherTS,
    sessQueryMaxSlot, LinkSlices.sessQueryMaxSlot, fsSlotActualXI, fsSlotActualXS, fsSlotActualXF,
    sessPhaseTimeSlot, ratchetFsAdapterBudgetN]
  have hq2 : fsQ q * fsQ q ≤ (q + 3) ^ 2 := by nlinarith
  have hqn : fsQ q * n_red ≤ fsQ q * (n_red + 1) := by nlinarith
  have hqell : fsQ q * ℓ ≤ (q + 2) * (ℓ + 1) := by nlinarith
  norm_num at hcI hcS hcF ⊢
  nlinarith [Nat.zero_le (Nat.log 2 (qep + 1))]

private theorem compQFit_mono_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {Q₁ Q₂ : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hImp : ∀ g x, Q₁ g x → Q₂ g x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A Q₁ cm ρ → compQFit A Q₂ cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .query g ex, ρ, h => hImp g (ex.eval ρ) h
  | _, _, .bind c k, ρ, h =>
      ⟨compQFit_mono_local A hImp c ρ h.1,
       fun x hx => compQFit_mono_local A hImp k (.cons x ρ) (h.2 x hx)⟩
  | _, _, .ite _ c d, ρ, h => by
      dsimp only [compQFit] at h ⊢
      split_ifs with hb <;> simp only [hb, ↓reduceIte] at h
      · exact compQFit_mono_local A hImp c ρ h
      · exact compQFit_mono_local A hImp d ρ h
  | _, _, .caseOpt ex n s, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases hex : ex.eval ρ <;> simp only [hex] at h
      · exact compQFit_mono_local A hImp n ρ h
      · exact compQFit_mono_local A hImp s (.cons _ ρ) h
  | _, _, .caseSum ex l r, ρ, h => by
      dsimp only [compQFit] at h ⊢
      cases hex : ex.eval ρ <;> simp only [hex] at h
      · exact compQFit_mono_local A hImp l (.cons _ ρ) h
      · exact compQFit_mono_local A hImp r (.cons _ ρ) h
  | _, _, .iter _ _ body, ρ, h =>
      fun i hi a ha => compQFit_mono_local A hImp body (.cons a ρ) (h i hi a ha)
  | _, _, .findM _ _ p, ρ, h | _, _, .anyM _ _ p, ρ, h | _, _, .mapM _ _ p, ρ, h
  | _, _, .consumeFirstM _ _ p _, ρ, h =>
      fun x hx => compQFit_mono_local A hImp p (.cons x ρ) (h x hx)
  | _, _, .foldM _ _ _ fn, ρ, h =>
      fun i hi x hx acc hacc =>
        compQFit_mono_local A hImp fn (.cons x (.cons acc ρ)) (h i hi x hx acc hacc)

private theorem queriesIn_isLeft_of_fsPadSmallTag {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [Zero Pt] (hw0 : 0 < w) (C : Crypto) (encT : Pt → PublicKey) :
    ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicFsOps ℓ Pt C encT)
        (fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)) Γ' t'),
      QueriesIn (fun g => fsPadSmallTag g = true) cm →
      QueriesIn (fun g => Sum.isLeft g = true) cm := by
  intro Γ' t' cm h
  induction cm with
  | ret _ | sample _ _ => trivial
  | query g _ => exact fsPadSmallTag_isLeft h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem slot_genCanonC_of {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ) :
    let hw0 := pos_of_ramWordWindow hWin
    let hI := slotOtccaWireSurjR ℓ Pt w hw0
    let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
    let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
    let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
    let e := WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) I_R hI)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
    let E := slotE ℓ Pt C encT w
    let sc := fsAdvSampCode (J := I_R) ℓ Pt C encT (SlotG Pt ℓ) w hw0
    let qc := slotOtccaQC ℓ Pt C encT w hw0 n_red
    let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) sc qc concreteCompMapCfmCode
    let P_short := ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim (sessSlotAnsCap ℓ) ∘ e.toQ)
    let qBuf := stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
      (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red)
    ∀ {Q_tgt : ∀ g : I_pad.Tag, (I_pad.dom g).denote → Prop}
      (_hQTgt : ∀ g₀ x₀, Q_tgt (.inl (.inr (.inr g₀))) x₀ →
        sessSlotQPred ℓ n_red (hI.toQ g₀ x₀) ∧
        (BitCodec.encode (hI.toQ g₀ x₀)).length ≤ sessQueryMaxSlot ℓ n_red)
      {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      {cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'} {X' : Env Γ' → ℕ},
      CompXBSum A E EC cm X' → CompOps fsOpB cm →
      QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) cm →
      GenCanonC P_short Q_tgt qBuf w (aEnc ℓ Pt) A 35
        (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X' cm := by
  intro hw0 hI I_R _ _ I_pad e A E sc qc EC P_short qBuf Q_tgt hQTgt Γ' t' cm X' hXSum hOps hQL
  let _ := EC
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hWRAM
  have hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀) := fits_fsSlotAnsCap hWin hℓ hWRAM
  have hExprOK : ∀ {Γ₁ : List (Ty (atomicSig ℓ Pt))} {t₁ : Ty (atomicSig ℓ Pt)}
      (ex : Expr (atomicFsOps ℓ Pt C encT) Γ₁ t₁), ExprOps fsOpB ex →
      Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none (aEnc ℓ Pt) 35
        (compileExpr w E ex) (exprLen E ex) (exprReq E ex) (exprExtra E ex) ex := fun ex hex =>
    (compileExpr_fsEMF97_okT (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (B := 35)
      hWin.1 (by decide : 28 ≤ 35) (by have := hWin.2; omega) ex hex).toGenOK
  have hscOK : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := atomicFsOps ℓ Pt C encT) w RAMMacros.none (aEnc ℓ Pt) A 35 sc := by
    rw [← sEnc_eq_aEnc]; exact fsAdvSampCode_ok35 ℓ Pt C encT (SlotG Pt ℓ) hWin.1 A rfl
  have hqcCanon := slotOtccaQC_canonOn (n := n_red) C encT hw0 hWin.1 hWin.2 hLaw hPtEq
    hcapP hcapS P_short Q_tgt qBuf
    (fun g x hL hQ => stageQBufOKWhere_of_fsPad (C := C) (encT := encT)
      (n_out := sessQueryMaxSlot ℓ n_red) (SlotG Pt ℓ) hI (sessSlotQPred ℓ n_red) g x hL
      (by rcases g with ((_ | ⟨_, hs⟩ | g₀) | _)
          · exact trivial
          · exact nomatch hs
          · exact hQTgt g₀ x hQ
          · exact trivial))
  exact asmCompileComp_canonSum_on E sc qc hExprOK hscOK hqcCanon le_rfl hXSum hOps hQL

private theorem slot_qOk_props {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (t : (SlotG Pt ℓ).Domain)
    (ht : sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red) :
    InOK w (fsHB ℓ n_red) (BitCodec.encode t) ∧
    ValFitsW w (aEnc ℓ Pt) (slotOtccaCodec ℓ Pt).Q ((slotOtccaCodec ℓ Pt).qenc t) ∧
    66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n_red := by
  have hIn : InOK w (fsHB ℓ n_red) (BitCodec.encode t) :=
    inOK_of_len_le_slot hWin hℓ hWRAM (BitCodec.encode t) ht.2
  have hQin : slotQueryFit ℓ n_red t ∧
      natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc t :=
    ⟨ht.1.1, slotNatFit60_to_natFieldsFit hWin.1 t ht.1.2.1⟩
  have hv := valFitsW_slotQenc hWin hℓ hWRAM t hQin.1 hQin.2
  have htd : 66 * (BitCodec.encode t).length + w + 4120 ≤ fsOtherTD ℓ n_red := by
    have hlen := ht.2; have hw192 := hWin.2
    dsimp only [fsOtherTD, sessQueryMaxSlot, LinkSlices.sessQueryMaxSlot] at hlen ⊢; omega
  exact ⟨hIn, hv, htd⟩

/-- Generic `SessAdv1Spec` assembler over an **opaque** `T_orig : OracleRAMTransducer`,
so `compileRedB` / `slotE` / `slotEC` are never unfolded during phase-spec wiring. -/
private theorem sessAdv1Spec_of_slot2slot_phases_closed {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    (hℓ : ℓ < 10 ^ 6)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (T_orig : OracleRAMTransducer)
    (hStat : SessStaticOK T_orig)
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
        { qPrim := 32, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
      let Q_fin : PhaseQSpec :=
        { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }
      let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
        sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
      let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
        outBits.length ≤ sessSlotAnsCap ℓ t ∧
        BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
          BitCodec.encode t ++ outBits
      ∀ xIn : (IdentityKey × IdentityKey) × Unit,
        (MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
           T_orig.initP tInitTight Q_init.qTotal (bankSz w)
           (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) (fun s => ∀ a ∈ s, a < bankSz w)
           (fun _ snap₀ => Inv xIn (fsQ q) snap₀)
           (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
         MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
           (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
             (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
           T_orig.initP tInitTight (ansBudgetSum bPrim (sessSlotAnsCap ℓ))
           (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim (sessSlotAnsCap ℓ)
           T_orig.initP tInitTight Q_init
           (RAMSnapshot.empty T_orig.r) (BitCodec.encode xIn)) ∧
        (∀ k snap, Inv xIn (k + 1) snap →
          ∀ t : (SlotG Pt ℓ).Domain, Q_ok t →
            MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
              T_orig.handleP tStepTight Q_step.qTotal (bankSz w)
              (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun outBits snap' => PostStep t outBits ∧ Inv xIn k snap')
              snap (BitCodec.encode t) ∧
            MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
              (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
                (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
              T_orig.handleP tStepTight (ansBudgetSum bPrim (sessSlotAnsCap ℓ))
              snap (BitCodec.encode t) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim (sessSlotAnsCap ℓ)
              T_orig.handleP tStepTight Q_step snap (BitCodec.encode t)) ∧
        (∀ k snap, Inv xIn k snap →
          ∀ b : Bool,
            MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
              T_orig.finishP tFinTight Q_fin.qTotal (bankSz w)
              (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) (fun s => ∀ a ∈ s, a < bankSz w)
              (fun _ _ => True) snap (BitCodec.encode b) ∧
            MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
              (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
                (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
              T_orig.finishP tFinTight (ansBudgetSum bPrim (sessSlotAnsCap ℓ))
              snap (BitCodec.encode b) ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim (sessSlotAnsCap ℓ)
              T_orig.finishP tFinTight Q_fin snap (BitCodec.encode b))) :
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl T_orig
      (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True) bPrim := by
  rcases T_orig with ⟨r0, initP, handleP, finishP, tInit, tStep, tFin, tStepK⟩
  dsimp only at hr htStepK htI htS0 htF hStat hPhAll ⊢
  subst hr; subst htStepK
  let Q_init : PhaseQSpec :=
    { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
  let Q_step : PhaseQSpec :=
    { qPrim := 32, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
  let Q_fin : PhaseQSpec :=
    { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }
  have htS : ∀ gq : (SlotG Pt ℓ).Domain, sessSlotQPred ℓ n_red gq →
      (BitCodec.encode gq).length ≤ sessQueryMaxSlot ℓ n_red →
      tStepTight ≤ stepFuel w tStep [] (gameOf (SlotG Pt ℓ)) gq := by
    intro _ _ _; dsimp only [stepFuel]; exact htS0
  have hQBufEq :
      stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
        (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red) =
      stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
        (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red) := by
    funext rawLen bs
    rcases bs with _ | ⟨b, _⟩
    · rfl
    · cases b <;> rfl
  have castQBuf : ∀ {p : MainSecurity.RAMProgram numRegs} {t : ℕ} {snap : RAMSnapshot numRegs}
      {bs : List Bool},
      MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
        (stageQBufOKWhereLocal (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
          (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
        p t (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) snap bs →
      MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
        (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
          (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
        p t (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) snap bs :=
    fun h => hQBufEq ▸ h
  have hQPrimSum : Q_init.qPrim + fsQ q * Q_step.qPrim + Q_fin.qPrim ≤
      ratchetFsAdapterBudgetN (fsQ q) (qep + 1) := by
    change 0 + fsQ q * 32 + 0 ≤ ratchetFsAdapterBudgetN (fsQ q) (qep + 1)
    unfold ratchetFsAdapterBudgetN; omega
  have hQGameSum : Q_init.qGame + fsQ q * Q_step.qGame + Q_fin.qGame ≤ fsQ q := by
    change 0 + fsQ q * 1 + 0 ≤ fsQ q; omega
  have hPhasesSpec :
      ∀ x : (IdentityKey × IdentityKey) × Unit, (BitCodec.encode x).length ≤ 4096 →
        (MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w initP tInitTight
           Q_init.qTotal (bankSz w) (ansBudgetSum bPrim (sessSlotAnsCap ℓ))
           (fun s => ∀ a ∈ s, a < bankSz w)
           (fun aBits snap₀ =>
             BitCodec.encode ((nativeWire ()).decodeOut aBits) = [] ∧ Inv x (fsQ q) snap₀)
           (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
         MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
           (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
             (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
           initP tInitTight (ansBudgetSum bPrim (sessSlotAnsCap ℓ))
           (RAMSnapshot.empty numRegs) (BitCodec.encode x) ∧
         StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim (sessSlotAnsCap ℓ)
           initP tInitTight Q_init (RAMSnapshot.empty numRegs) (BitCodec.encode x)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv x (fuel + 1) snap →
          ∀ gq : (SlotG Pt ℓ).Domain, sessSlotQPred ℓ n_red gq →
            (BitCodec.encode gq).length ≤ sessQueryMaxSlot ℓ n_red →
              MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w handleP
                tStepTight Q_step.qTotal (bankSz w) (ansBudgetSum bPrim (sessSlotAnsCap ℓ))
                (fun s => ∀ a ∈ s, a < bankSz w)
                (fun outBits snap' =>
                  outBits.length ≤ sessSlotAnsCap ℓ gq ∧
                  BitCodec.encode (⟨gq, (gameOf (SlotG Pt ℓ)).decR gq outBits⟩ :
                      Σ q', (SlotG Pt ℓ).Range q') =
                    BitCodec.encode gq ++ outBits ∧
                  True ∧ Inv x fuel snap')
                snap (BitCodec.encode gq) ∧
              MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
                (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
                  (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
                handleP tStepTight (ansBudgetSum bPrim (sessSlotAnsCap ℓ))
                snap (BitCodec.encode gq) ∧
              StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim
                (sessSlotAnsCap ℓ) handleP tStepTight Q_step snap (BitCodec.encode gq)) ∧
        (∀ (fuel : ℕ) (snap : RAMSnapshot numRegs), Inv x fuel snap →
          ∀ b : Bool,
            MainSecurity.RAMPhaseHaltsStepAt (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w finishP
              tFinTight Q_fin.qTotal (bankSz w) (ansBudgetSum bPrim (sessSlotAnsCap ℓ))
              (fun s => ∀ a ∈ s, a < bankSz w) (fun _ _ => True) snap [b] ∧
            MainSecurity.RAMPhaseCanonQueriesWhere (sessPrimSpec ℓ Pt + SlotG Pt ℓ) w
              (stageQBufOKWhere (sessPrimSpec ℓ Pt) (SlotG Pt ℓ)
                (sessQueryMaxSlot ℓ n_red) (sessSlotQPred ℓ n_red))
              finishP tFinTight (ansBudgetSum bPrim (sessSlotAnsCap ℓ)) snap [b] ∧
            StagePhaseQBound (sessPrimSpec ℓ Pt) (SlotG Pt ℓ) w bPrim
              (sessSlotAnsCap ℓ) finishP tFinTight Q_fin snap [b]) := by
    intro x _
    obtain ⟨hPI, hPS, hPF⟩ := hPhAll x
    refine ⟨⟨?_, castQBuf hPI.2.1, hPI.2.2⟩, ?_, ?_⟩
    · exact Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
        (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
        (fun _ _ h => ⟨List.eq_nil_of_length_eq_zero (encode_unit_length _), h⟩) hPI.1
    · intro fuel snap hInv gq hqP hgqLen
      obtain ⟨hS1, hS2, hS3⟩ := hPS fuel snap hInv gq ⟨hqP, hgqLen⟩
      refine ⟨?_, castQBuf hS2, hS3⟩
      exact Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
        (sessPrimSpec ℓ Pt + SlotG Pt ℓ)
        (fun _ _ h => ⟨h.1.1, h.1.2, trivial, h.2⟩) hS1
    · intro fuel snap hInv b
      obtain ⟨hF1, hF2, hF3⟩ := hPF fuel snap hInv b
      exact ⟨hF1, castQBuf hF2, hF3⟩
  exact
    { hr_lo := by dsimp only; decide
      hr_hi := by dsimp only; decide
      hProgBits := hStat.1
      hProgLen := hStat.2
      hQOutSem := sessAdv1Spec_hQOutSem_of_qGame_le
        (ansG_in := sessSlotAnsCap ℓ) (ansG_out := sessSlotAnsCap ℓ)
        (ansPredIn := fun _ _ => True)
        (R := ⟨numRegs, initP, handleP, finishP, tInit, tStep, tFin, []⟩) (Inv := Inv)
        htI htS htF hQGameSum
        (fun x hx => by
          obtain ⟨hPI, hPS, hPF⟩ := hPhasesSpec x hx
          exact ⟨⟨Computational.Proofs.WordRAM.Session.SessionTouchedClose.ramPhaseHaltsStepAt_mono_post_sess
              (sessPrimSpec ℓ Pt + SlotG Pt ℓ) (fun _ _ h => h.2) hPI.1, hPI.2.2⟩,
            fun fuel snap hInv gq hqP hgq =>
              ⟨(hPS fuel snap hInv gq hqP hgq).1, (hPS fuel snap hInv gq hqP hgq).2.2⟩,
            fun fuel snap hInv b =>
              ⟨(hPF fuel snap hInv b).1, (hPF fuel snap hInv b).2.2⟩⟩)
      hPhases := ⟨tInitTight, tStepTight, tFinTight, Q_init, Q_step, Q_fin, Inv,
        htI, htS, htF, hTimeSum, hQPrimSum,
        by dsimp only [Q_init]; decide,
        by dsimp only [Q_step]; decide,
        by dsimp only [Q_fin]; decide,
        le_rfl, le_rfl, le_rfl,
        fsSlot_wPrimExtra_sum_le (n_red := n_red) (qep := qep) (q := q) hℓ,
        hPhasesSpec⟩ }

/-- Unified `SessAdv1Spec` closer shared by `slotSaltRed m` and `slotWireRed m`. -/
private theorem dynFsSlotToSlot_sessAdv1Spec_of_bundle {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hWRAM : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red)
    (C : Crypto) (encT : Pt → PublicKey)
    (primImpl : QueryImpl (sessPrimSpec ℓ Pt) ProbComp)
    {bPrim : (sessPrimSpec ℓ Pt).Domain → ℕ}
    (hbPrim : ∀ pq, bPrim pq ≤ sessAllPrimCap ℓ pq.1)
    (hNEPrim : ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) bPrim)
    (R_dyn : CostedReduction (atomicFsOps ℓ Pt C encT)
      (slotPadI ℓ Pt C encT w (pos_of_ramWordWindow hWin)) (SlotG Pt ℓ) (slotOtccaCodec ℓ Pt)
      (dynInTy .unit) .unit .bool .bool)
    (hStat : SessStaticOK (compileRedB 35 w (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) R_dyn
      (nativeRC (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w (pos_of_ramWordWindow hWin) n_red) R_dyn
        (dynFsSlotCC ℓ Pt w (pos_of_ramWordWindow hWin) n_red q)
        (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))))
    (hQSmall : QueriesIn (fun g => fsPadSmallTag g = true) R_dyn.init ∧
      QueriesIn (fun g => fsPadSmallTag g = true) R_dyn.handle ∧
      QueriesIn (fun g => fsPadSmallTag g = true) R_dyn.finish)
    (hROps : RedOps fsOpB R_dyn)
    (hGenAll :
      let hw0 := pos_of_ramWordWindow hWin
      let hI := slotOtccaWireSurjR ℓ Pt w hw0
      let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
      let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
      let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
      let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
      let e := WireSurjIso.WireIso.ofSurj (fsPadSurj ℓ Pt C encT (SlotG Pt ℓ) I_R hI)
      RedGenOK1HTSum (ShortAnsAt (wireSpec I_pad) (ansBudgetSum bPrim (sessSlotAnsCap ℓ) ∘ e.toQ))
        35 w RAMMacros.none (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n_red)
        (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red) R_dyn)
    (hBundle : SlotRuntimeBundle ℓ w n_red q Pt (pos_of_ramWordWindow hWin) C encT R_dyn) :
    let hw0 := pos_of_ramWordWindow hWin
    let T_orig := compileRedB 35 w (slotE ℓ Pt C encT w)
      (slotEC ℓ Pt C encT w hw0 n_red) R_dyn
      (nativeRC (slotE ℓ Pt C encT w) (slotEC ℓ Pt C encT w hw0 n_red) R_dyn
        (dynFsSlotCC ℓ Pt w hw0 n_red q)
        (fsFB ℓ n_red) (fsHB ℓ n_red) fsDst
        (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q) (fsOtherXMax ℓ n_red q))
    SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
      w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
      (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
      primImpl T_orig
      (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True) bPrim := by
  intro hw0 T_orig
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  let C_max := 2 ^ 28 + 2 ^ 20 * fsQ q
  let B := Hmax (fsHB ℓ n_red) (fsSlotTightDelta ℓ n_red q C_max) (fsQ q) + fsOtherTS ℓ q
  obtain ⟨hWH, hBank⟩ := fsSlotTight_bank_and_fits (C_max := C_max) hWin hℓ hWRAM le_rfl
  let hI := slotOtccaWireSurjR ℓ Pt w hw0
  let I_R := slotOtccaTargetIfaceR ℓ Pt w hw0
  let _ := padDomCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let _ := padPairCodec ℓ Pt C encT (SlotG Pt ℓ) I_R hI
  let I_pad := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) I_R
  let A := fsSlotPadA ℓ Pt C encT w hw0 n_red
  let E := slotE ℓ Pt C encT w
  let sc := fsAdvSampCode (J := I_R) ℓ Pt C encT (SlotG Pt ℓ) w hw0
  let qc := slotOtccaQC ℓ Pt C encT w hw0 n_red
  let EC := asmExtCodeC (O := atomicFsOps ℓ Pt C encT) sc qc concreteCompMapCfmCode
  let Q_ok : (SlotG Pt ℓ).Domain → Prop := fun t =>
    sessSlotQPred ℓ n_red t ∧ (BitCodec.encode t).length ≤ sessQueryMaxSlot ℓ n_red
  obtain ⟨⟨hcI, hcS, hcF⟩, ⟨hLI, hLS, hLF⟩, ⟨hqPI, hqGI, hqPS, hqGS, hqPF, hqGF⟩,
    Reach, XI, XS, XF, hXISum, hXI_le, hXSSum, hXS_le, hXFSum, hXF_le,
    hInitReach, hRtime, hFitsI, hFitsS, hFitsF, hQOutI, hQOutS, hQOutF⟩ := hBundle
  have hQLeft : QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) R_dyn.init ∧
      QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) R_dyn.handle ∧
      QueriesIn (fun g : I_pad.Tag => Sum.isLeft g = true) R_dyn.finish :=
    ⟨queriesIn_isLeft_of_fsPadSmallTag hw0 C encT _ hQSmall.1,
     queriesIn_isLeft_of_fsPadSmallTag hw0 C encT _ hQSmall.2.1,
     queriesIn_isLeft_of_fsPadSmallTag hw0 C encT _ hQSmall.2.2⟩
  have hbPrim' : ∀ pq : (sessPrimSpec ℓ Pt).Domain,
      bPrim pq ≤ Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1 :=
    fun pq => (hbPrim pq).trans_eq (sessAllPrimCap_eq_alt ℓ pq.1)
  have hPA_out := shortAnsAt_to_fsSlotPadA (n := n_red) C encT hw0
    (ansG_out := sessSlotAnsCap ℓ) hbPrim' (fun g₀ _ => by cases g₀ <;> exact Nat.le_refl _)
  let Q_init : PhaseQSpec :=
    { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXI q / 1536 }
  let Q_step : PhaseQSpec :=
    { qPrim := 32, qGame := 1, bPrimWords := 512, wPrimExtra := fsSlotActualXS ℓ n_red q / 1536 }
  let Q_fin : PhaseQSpec :=
    { qPrim := 0, qGame := 0, bPrimWords := 512, wPrimExtra := fsSlotActualXF / 1536 }
  let PostStep : (SlotG Pt ℓ).Domain → List Bool → Prop := fun t outBits =>
    outBits.length ≤ sessSlotAnsCap ℓ t ∧
    BitCodec.encode (⟨t, (gameOf (SlotG Pt ℓ)).decR t outBits⟩ : Σ q', (SlotG Pt ℓ).Range q') =
      BitCodec.encode t ++ outBits
  have castQ : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {t' : Ty (atomicSig ℓ Pt)}
      {cm : Comp (atomicFsOps ℓ Pt C encT) I_pad Γ' t'} {f₁ f₂ : I_pad.Tag → ℕ} {k : ℕ},
      cm.queries f₁ (fun _ => 0) ≤ k → (∀ g, f₁ g = f₂ g) → cm.queries f₂ (fun _ => 0) ≤ k := by
    intro _ _ _ f₁ f₂ _ h hf; rw [← funext hf]; exact h
  obtain ⟨⟨hr, htStepK, htI, htS0, htF⟩, Inv, hPhAll⟩ :=
    dynFsSlot1_phases_closed (ℓ := ℓ) (w := w) (n := n_red) (q := q)
      (C_max := C_max) (B := B) (SlotG Pt ℓ) hWin hLaw (lawful_slotG_domain Pt ℓ hLaw) hPtFixed C encT
      hI le_rfl hWH hBank
      A E qc R_dyn bPrim (sessSlotAnsCap ℓ) (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
      (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) PostStep
      (shortAnsNonemptyAt_slotSum hNEPrim)
      (fun _ h => h) (fun _ _ => le_rfl)
      (mul_1536_wtStageExtra_le_slotOtccaQC_XQ (n := n_red) C encT hWin.1 hw0 hbPrim')
      hQSmall hQLeft hcI hcS hcF sc hLI hLS hLF
      (Reach := Reach) (Q_ok := Q_ok) (slot_qOk_props hWin hℓ hWRAM)
      XI hXISum hXI_le XS hXSSum hXS_le XF hXFSum hXF_le
      (hGenAll.init hXISum) (hGenAll.handle hXSSum) (hGenAll.finish hXFSum)
      (slot_genCanonC_of hWin hLaw hPtEq hℓ hWRAM C encT bPrim (fun _ _ h => h.2) hXISum hROps.1 hQLeft.1)
      (slot_genCanonC_of hWin hLaw hPtEq hℓ hWRAM C encT bPrim (fun _ _ h => h.2) hXSSum hROps.2.1 hQLeft.2.1)
      (slot_genCanonC_of hWin hLaw hPtEq hℓ hWRAM C encT bPrim (fun _ _ h => h.2) hXFSum hROps.2.2 hQLeft.2.2)
      (fun g x y h hsa => hPA_out g x y h.1 hsa)
      hRtime hInitReach hFitsI hFitsS hFitsF
      (fun xIn => compQFit_mono_local A
        (by rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hM⟩
            · exact ⟨hL, trivial⟩
            · exact nomatch hs
            · exact ⟨hL, hM⟩
            · exact ⟨hL, trivial⟩) _ _ (hQOutI xIn))
      (fun xIn k t s hk ht hR => compQFit_mono_local A
        (by rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hM⟩
            · exact ⟨hL, trivial⟩
            · exact nomatch hs
            · exact ⟨hL, hM⟩
            · exact ⟨hL, trivial⟩) _ _ (hQOutS xIn k t s hk ht hR))
      (fun xIn k s b hk hR => compQFit_mono_local A
        (by rintro ((_ | ⟨_, hs⟩ | _) | _) _ ⟨hL, hM⟩
            · exact ⟨hL, trivial⟩
            · exact nomatch hs
            · exact ⟨hL, hM⟩
            · exact ⟨hL, trivial⟩) _ _ (hQOutF xIn k s b hk hR))
      Q_init Q_step Q_fin
      ⟨rfl, Or.inl le_rfl,
        castQ hqPI (by rintro ((_ | _) | _) <;> rfl),
        castQ hqGI (by rintro ((_ | (_ | _)) | _) <;> rfl)⟩
      ⟨rfl, Or.inl le_rfl,
        castQ hqPS (by rintro ((_ | _) | _) <;> rfl),
        castQ hqGS (by rintro ((_ | (_ | _)) | _) <;> rfl)⟩
      ⟨rfl, Or.inl le_rfl,
        castQ hqPF (by rintro ((_ | _) | _) <;> rfl),
        castQ hqGF (by rintro ((_ | (_ | _)) | _) <;> rfl)⟩
  exact sessAdv1Spec_of_slot2slot_phases_closed hℓ primImpl T_orig hStat _ _ _
    hr htStepK htI htS0 htF (fsSlot_total_time_le (Pt := Pt) hWin hℓ hcI hcS hcF) Inv hPhAll

/-- **Unconditional `SessAdv1Spec` at custom `bPrim` for `#22` Slice `s2` `D.fs.slotSaltRed`**
across all `m < 2 * (fsQ q + maxForwardJumps + 2)` (zero `Fits w (qep + 1)` binder). -/
theorem dynFsSlotSaltRed_sessAdv1Spec_at {ℓ w n_red qep q : ℕ} {Pt : Type}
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
    ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.slotSaltRed m)
        (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True)
        bPrim := by
  have _ := hnMin
  intro m hm
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hStat := (dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hWRAM hPtLe).2.2.2.1 m hm
  obtain ⟨hQSmall, _⟩ := fsLiftRest1_reSampR_small_and_ops (fsSampFn ℓ Pt w hw0) _
    (dynFsSlotSaltRed_fsPreSmall (Pt := Pt) C encT)
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hWRAM
  have hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀) := fits_fsSlotAnsCap hWin hℓ hWRAM
  have hbPrim' : ∀ pq : (sessPrimSpec ℓ Pt).Domain,
      bPrim pq ≤ Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1 :=
    fun pq => (hbPrim pq).trans_eq (sessAllPrimCap_eq_alt ℓ pq.1)
  have hPA_out := shortAnsAt_to_fsSlotPadA (n := n_red) C encT hw0
    (ansG_out := sessSlotAnsCap ℓ) hbPrim' (fun g₀ _ => by cases g₀ <;> exact Nat.le_refl _)
  have hGenAll := dynSlotSaltRed_genHTSum (n := n_red) (q := q) C encT hw0 hWin.1 hWin.2
    hLaw hPtEq hcapP hcapS m _
    (fun o x r h => hPA_out (.inl (.inl o)) x r rfl h)
    (fun g₀ x r h => hPA_out (.inl (.inr (.inr g₀))) x r rfl h)
  have hBundle : SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
    by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · exact dynFsSlotSaltRed_active_bundle hWin hLaw hPtFixed hℓ hq32 hWRAM C encT hm_le
    · have hcond : ¬ (ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)) := fun h => hm_le h.2
      have hEq : dynFsSlotSaltRed (Pt := Pt) ℓ C encT (fsQ q) m =
          elimDynRed (pureOpLiftFs ℓ Pt C encT) (liftStaticRed
            ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩) := by
        dsimp only [dynFsSlotSaltRed, dynFsSlotSaltRedExt]
        simp only [hcond, ↓reduceIte]; rfl
      rw [hEq]
      exact dynFsSlotFallback_runtime_bundle hWin hLaw hPtFixed hℓ hWRAM C encT
  exact dynFsSlotToSlot_sessAdv1Spec_of_bundle hWin hLaw hPtFixed hℓ hWRAM C encT primImpl
    hbPrim hNEPrim _ hStat ⟨hQSmall.init, hQSmall.handle, hQSmall.finish⟩
    (dynFsSlotSaltRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m)
    hGenAll hBundle

/-- **Unconditional `SessAdv1Spec` at `bPrim := sessAllPrimCap` for `#22` Slice `s2` `D.fs.slotSaltRed`**
(matching `SessionRedsPhaseSpecs.slotSaltRed` verbatim with zero `Fits w (qep + 1)` binder). -/
theorem dynFsSlotSaltRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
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
    ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.slotSaltRed m)
        (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True)
        (fun pq => sessAllPrimCap ℓ pq.1) := by
  obtain ⟨k, hk, hkeq⟩ := hPtFixed
  exact dynFsSlotSaltRed_sessAdv1Spec_at hWin hLaw ⟨k, hk, hkeq⟩ hnMin hℓ hq32 hWRAM
    C K Dh encPt encT decT lam primImpl (fun _ => le_rfl)
    (shortAnsNonemptyAt_sessAllPrimCap fun p => (hkeq p).le.trans hk)
    hop2PrgParams hop2PrfParams xSFig8

/-- **Unconditional `SessAdv1Spec` at custom `bPrim` for `#22` Slice `s2` `D.fs.slotWireRed`**
across all `m < 2 * (fsQ q + maxForwardJumps + 2)` (zero `Fits w (qep + 1)` binder). -/
theorem dynFsSlotWireRed_sessAdv1Spec_at {ℓ w n_red qep q : ℕ} {Pt : Type}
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
    ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.slotWireRed m)
        (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True)
        bPrim := by
  have _ := hnMin
  intro m hm
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hPtLe, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hStat := (dynFsCompiledReds_static C encT w hw0 n_red qep q hWin hℓ hWRAM hPtLe).2.2.2.2.2.1 m hm
  obtain ⟨hQSmall, _⟩ := fsLiftRest1_reSampR_small_and_ops (fsSampFn ℓ Pt w hw0) _
    (dynFsSlotWireRed_fsPreSmall (Pt := Pt) C encT)
  have hcapP : ∀ sOp, Fits w (fsPrimAnsCap ℓ n_red sOp) := fits_fsPrimAnsCap hWin hℓ hWRAM
  have hcapS : ∀ g₀, Fits w (fsSlotAnsCap ℓ g₀) := fits_fsSlotAnsCap hWin hℓ hWRAM
  have hbPrim' : ∀ pq : (sessPrimSpec ℓ Pt).Domain,
      bPrim pq ≤ Computational.Proofs.WordRAM.Session.SessionAllPrimCap.sessAllPrimCap ℓ pq.1 :=
    fun pq => (hbPrim pq).trans_eq (sessAllPrimCap_eq_alt ℓ pq.1)
  have hPA_out := shortAnsAt_to_fsSlotPadA (n := n_red) C encT hw0
    (ansG_out := sessSlotAnsCap ℓ) hbPrim' (fun g₀ _ => by cases g₀ <;> exact Nat.le_refl _)
  have hGenAll := dynSlotWireRed_genHTSum (n := n_red) (q := q) C encT hw0 hWin.1 hWin.2
    hLaw hPtEq hcapP hcapS m _
    (fun o x r h => hPA_out (.inl (.inl o)) x r rfl h)
    (fun g₀ x r h => hPA_out (.inl (.inr (.inr g₀))) x r rfl h)
  have hBundle : SlotRuntimeBundle ℓ w n_red q Pt hw0 C encT
      (fsLiftRest1 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
        (reSampR (fsSampFn ℓ Pt w hw0) (dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m))) := by
    by_cases hm_le : m ≤ 2 * (fsQ q + maxForwardJumps + 1)
    · exact dynFsSlotWireRed_active_bundle hWin hLaw hPtFixed hℓ hq32 hWRAM C encT hm_le
    · have hcond : ¬ (ℓ < 10 ^ 6 ∧ m ≤ 2 * (fsQ q + maxForwardJumps + 1)) := fun h => hm_le h.2
      have hEq : dynFsSlotWireRed (Pt := Pt) ℓ C encT (fsQ q) m =
          elimDynRed (pureOpLiftFs ℓ Pt C encT) (liftStaticRed
            ⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩) := by
        dsimp only [dynFsSlotWireRed, dynFsSlotWireRedExt]
        simp only [hcond, ↓reduceIte]; rfl
      rw [hEq]
      exact dynFsSlotFallback_runtime_bundle hWin hLaw hPtFixed hℓ hWRAM C encT
  exact dynFsSlotToSlot_sessAdv1Spec_of_bundle hWin hLaw hPtFixed hℓ hWRAM C encT primImpl
    hbPrim hNEPrim _ hStat ⟨hQSmall.init, hQSmall.handle, hQSmall.finish⟩
    (dynFsSlotWireRedR_ops (Pt := Pt) ℓ C encT hw0 (fsQ q) m)
    hGenAll hBundle

/-- **Unconditional `SessAdv1Spec` at `bPrim := sessAllPrimCap` for `#22` Slice `s2` `D.fs.slotWireRed`**
(matching `SessionRedsPhaseSpecs.slotWireRed` verbatim with zero `Fits w (qep + 1)` binder). -/
theorem dynFsSlotWireRed_sessAdv1Spec {ℓ w n_red qep q : ℕ} {Pt : Type}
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
    ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
      SessAdv1Spec ℓ Pt (SlotG Pt ℓ) (SlotG Pt ℓ)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        (sessSlotAnsCap ℓ) (sessQueryMaxSlot ℓ n_red)
        ((IdentityKey × IdentityKey) × Unit) Unit () .unitAIn
        w n_red (fsQ q) (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1))
        (sessPhaseTimeSlot ℓ q (fsQ q) (ratchetFsAdapterBudgetN (fsQ q) (qep + 1)) n_red)
        primImpl
        ((dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
          n_red qep q hop2PrgParams hop2PrfParams xSFig8).fs.slotWireRed m)
        (sessSlotQPred ℓ n_red) (sessSlotQPred ℓ n_red) (fun _ _ => True)
        (fun pq => sessAllPrimCap ℓ pq.1) := by
  obtain ⟨k, hk, hkeq⟩ := hPtFixed
  exact dynFsSlotWireRed_sessAdv1Spec_at hWin hLaw ⟨k, hk, hkeq⟩ hnMin hℓ hq32 hWRAM
    C K Dh encPt encT decT lam primImpl (fun _ => le_rfl)
    (shortAnsNonemptyAt_sessAllPrimCap fun p => (hkeq p).le.trans hk)
    hop2PrgParams hop2PrfParams xSFig8

end MainSpecs

end Computational.Proofs.WordRAM.Session.BankedSessionSpecsS2Adv1SlotSW
