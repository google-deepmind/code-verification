/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.ChainFromPhases  -- proof-setup: allow-public-import ChainHaltsWithinWhere appears in exported Hop2 phase/chain halting theorems
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import SpkLiftCtx, SpkFlatInputTy2048, SessBaseRedParams, and SessCoinBaseRedParams appear in exported Hop2 kit definitions
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeCompile
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.InlineTblBnd
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.MacroExt
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.AtomicT1
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LiftCompileSessPt
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap
import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakUSim
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.WireBijIso
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inline-`.ptEq` Compiler Equality Kit & Runtime Reducers for `hop2PrgRedK` / `hop2PrfRedK` (`Session/SpkHop2PtEqKit`)

**Not trusted.** Implements the exact `CompCompile` propositional equality trick turning every
lifted `Comp.query gPtEq e` (`Pt × Pt → Bool`) into `Comp.ret (.op oPtEq e)` evaluated in-RAM via
`Templates.BlobEqW.codeBlobEq` (`0` `RAMInstr.query` instructions emitted for `.ptEq`):

1. **`hop2ExtCode` & `ptBlobEqSpec` (`§1`)**:
   * Extends `sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)` at `oPtEq := .inl (.inl (.inr .ptEq))`
     with `codeBlobEq w` (`len = la + 48`, `req = opReq ra`, `opX = blobEqExtra w |p₁| |p₂|`).
   * Under `LawfulBitCodec Pt`, `(p₁ == p₂) = decide (BitCodec.encode p₁ = BitCodec.encode p₂)` yields
     `ptBlobEqSpec`, `ExtOKOn (hop2OkOpB · = true)`, `OpTableOKSize … 1600 1600 (sessPureOpSz ℓ Pt w)`
     (`blobEqExtra ≤ 191 ≤ 3200`), `ExtR 16`, `ExtL C_L`, and `ExtWOp N (sessPureOpW ℓ Pt)`.
2. **`withInlinePtEqEC`, `unqueryPtEqC` / `unqueryPtEqR`, & Propositional `OracleRAMTransducer` Equality (`§2`)**:
   * Overrides `EC₀.query`, `EC₀.queryLen`, and `EC₀.queryReq` solely on `ptEqTag?` with `codeBlobEq w`,
     `(· + 48)`, and `opReq`, matching `compileComp w hop2ExtCode _ (.ret (.op oPtEq e))` identically.
   * Compensates the `+1` `Comp.cost` shift (`(.query g e).cost = e.cost + 2` vs
     `(.ret (.op oPtEq e)).cost = e.cost + 3`) in `hop2NativeRC`, proving **propositional equality**
     (`=`) between `compileSessBaseAdv` / `compileSessCoinBase` on `R` and `compileRedB 35` on
     `unqueryPtEqR ptEqTag? (reSampR f R_base)` at `nativeRC`.
3. **Zero-Duplication `DynKit` & `SpkLiftCtx` Reuse + `dynPatchInitOnlyRed` Transfer (`§3`)**:
   * Because `(hop2PtPrfDynKit …).W = (sessBasePtPrfTightDynKit …).W` and
     `(hop2CoinDynKit …).W = (sessCoinBaseTightDynKit …).W` definitionally (`rfl`), every `noPtEqC`
     sub-computation reuses `spkPtPrfLiftCtx` / `spkCoinLiftCtx` unchanged; `ok_unquery_ptEq` handles
     the `.ptEq` scan in `hop2LookupE` in 15 lines.
4. **Linear Non-`ptEq` `wOpSamp` `PrgEq` / `AdvEq`, `descBits < 2 ^ 48`, `ChainHaltsWithinWhere`, & `BoundHoles` (`§4`)**:
   * Proves `compileHop2Prf_runAdv` (`AdvEq`) and `compileHop2Prg_runCoin` (`PrgEq`) bounded by
     non-`ptEq` `wOpSamp` queries (`0` weight on `.ptEq`), plus `< 2 ^ 48` `descBits`,
     `ChainHaltsWithinWhere`, and `SessBaseAdvBoundHoles` / `SessCoinBaseBoundHoles` (`AdvRedOK` /
     `CoinRedOK`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes SessAdv)
open CryptoVerification.E2E.Abstract (sessionCostSum)
open CryptoVerification.E2E.RAM (AdvRedOK CoinRedOK PtPrfG SessG SessPrimArgs advCls advWire
  coinCls coinWire gameOf runAdv runCoin sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec CanonBitCodec Fits GameWireCodec LawfulBitCodec OracleRAMTransducer
  RAMCfg RAMHandleChainHaltsWithin RAMMacros RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow
  TransducerWireSpec ramLiftCoins ramLoad ramProgramBits writeWords)
open MainSecurity.RAMBound (ramBudget ramQueryIOK ramTime ramTime0 ramTimeK unifBridge)
open ReductionDsl (AtomicGroupOp AtomicPureOp AtomicUnifBase BV256 Comp CostedReduction Env Expr
  GameCodec Iface Ops PtT Sig Ty Var atomicBaseSamplers atomicPureOps atomicSessionOps atomicSig
  bits coinOnlyIface e2eSessionCodec extractPtPrfBaseIface isGameQuery)
open SessionPrim (sessPrimImpl sessPrimSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (AnsOK OpQTbl PostLe SampQTbl TEmbed WireBij liftC
  liftC_cost_le liftE liftRed postC_get qFree simulateQ_anyML simulateQ_consumeFirstML
  simulateQ_findML simulateQ_foldML simulateQ_iterM simulateQ_liftRed_eval simulateQ_mapML
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTbl sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes wideSum)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps
  compSize_le_two_dslCompSize compilePhase_caps_op dslCompSize redOpW)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR bits_le_of_lt_two_pow compReq_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compileComp compLen
  compReq genC_bind)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn genC_queryAt)
open Computational.Proofs.WordRAM.Compile.CompFoldM (genC_foldM)
open Computational.Proofs.WordRAM.Compile.CompGen (genC_caseOpt genC_caseSum genC_ite genC_sample)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret)
open Computational.Proofs.WordRAM.Compile.CompIter (genC_iter)
open Computational.Proofs.WordRAM.Compile.CompLoops (genC_anyM genC_findM)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode blockAt_cons_right blockAt_whole
  frameDiscipline_mono)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compilePhase phaseFuel
  phaseOK_of_genOKC phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ DesSerOKG
  RedGenOK1 RedHolesRB compileRedB compileRedB_eval_eqR_stateful_q compileRedB_time_phase_le
  dsl_phase_cost_le_totalCost phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK compileExpr exprExtra
  exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (CompMapCfmCode CompMapCfmOK QueryCode
  QueryL QueryR QueryW SampCode SampCodeOK SampR asmExtCodeC asmExtLC asmExtRC asmExtWC
  concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_R concreteCompMapCfmCode_W
  concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_OK atomicSpqrStateSplitTbl_bnd0
  atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extL withInlineE_extR
  withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline FrameRepr
  Repr ValFitsW compSize exprFitsW gsupp numRegs regFp regHp wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono queriesIn_liftC)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compOpW compSz)
open Computational.Proofs.WordRAM.Compile.MacroExt (opReq)
open Computational.Proofs.WordRAM.Compile.Phase (DesOK DesPre Hmax InOK InvN LayoutOK
  Repr_valFitsW desStore_facts desStore_spec det_post finLoadCode finLoadCode_exec finLoadCode_safe
  fits_mono loadCfg pairLoadCode ramLoad_eq regLen regOut regSt regX serPreCode serPreCode_exec
  stStoreCode writeWords_input_ge writeWords_input_lt)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap)
open Computational.Proofs.WordRAM.Compile.Prims (AgreeOn Repr_stable Repr_transfer SafeAll exec
  execs straight_spec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC cost_reSampC reSampC
  reSampI reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (BlobEqSpec blobEqExtra
  blobEqExtra_le_min codeBlobEq encode_eq_iff_of_lawful genW_blobEq gen_blobEq)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_ok35' atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.ChainFromPhases (chainHaltsWhere_of_phasesR)
open Computational.Proofs.WordRAM.Form1.ChainHaltsWhere (ChainHaltsWithinWhere
  chainHaltsWithin_iff_where_short)
open Computational.Proofs.WordRAM.Form1.PhaseHaltsWhere (shortAns)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim run_simulateQ_cntSim_query_bind
  simBound_of_isQueryBoundP simulateQ_capQ_eq_of_simBound)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (flatTimeConst sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec)
open Computational.Proofs.WordRAM.Session.AtomicT1 (DynKit HioD)
open Computational.Proofs.WordRAM.Session.DynIdBase (pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynPatchInitOnlyRed
  redOps_dynPatchInitOnlyRed valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessPureOpSz sessPureOpW)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (postC_sessTbl_le_one)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos wOpSamp)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extL sumInl_extR sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ compileJ_eval_wire)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (ansOK_sessCoinPt_simCoin
  ansOK_sessPt_simAdv coinEmb compileRedB_reSampR dropSamplePtC dropSamplePtC_cost isSamplePt
  liftRed_totalQueries_wBaseQ_eq liftSessBaseRed liftSessBaseRed_eval liftSessBaseRed_totalCost
  liftSessBaseRed_totalQueries liftSessCoinBaseRed liftSessCoinBaseRed_eval
  liftSessCoinBaseRed_totalQueries noSamplePt_sessCoinPt_liftC
  noSamplePt_sessPt_liftC ptStbl ptStblC reSampEC sessBaseIface sessBaseReSampFn
  sessBaseReSampWireBij sessBaseWireBij sessCoinBaseIface sessCoinBaseReSampFn
  sessCoinBaseReSampWireBij sessCoinBaseWireBij sessCoinPtIface sessPtIface sessTblC wBaseQ
  withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq PrgEq advCoin)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok
  pureOkOpB sessOkOpB sessSpqrExtCode sessSpqrExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseAdvBoundHoles SessBaseAdvSimHoles
  SessBaseRedParams SessCoinBaseBoundHoles SessCoinBaseRedParams SessCoinBaseSimHoles
  coin_prim_domain compileSessBaseAdv compileSessCoinBase
  extractPtPrfBaseWireBij extractPtPrfBase_fwdU
  postLe_sessTblC ptPrf_primAdd_domain)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB SerNatOKP blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  desSerOKG_handleN desSerOK_initN finishPCN gen_of_exprGen_asmOn handlePCN initPCN nativeRC
  preReSampAtomicSampCode reSampEC_sessBase_eq reSampEC_sessCoinBase_eq serHaltNat_spec
  sessLiftOpPred sessionRAMTimeMax_fits_headroom)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (flatPtCodecCode_desOK_of_fits
  flatPtCodecCode_serNatOKP nativeWire_decodeOut)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps (
  reSamp_liftSessCoinBaseRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (
  reSamp_liftSessBaseRedPt_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (inOK_of_len_le sessClass_allGameQueries
  sessClass_queryBound sessGameCodecCode smRBits smRMaxFlatConst smRSerCode_serNatOKP smR_decR)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkFlatInputTy2048 SpkLiftCtx isPtEqOp
  noPtEqE sessBasePtPrfAnsPredTight sessBasePtPrfCapTight sessBasePtPrfQueryCodeTight
  sessBasePtPrfQueryCodeTight_ok sessBasePtPrfTightDynKit sessBasePtPrf_gsuppFiniteAll_tight
  sessBasePtPrf_himpl_tight sessCoinBaseAnsPredTight sessCoinBaseCapTight
  sessCoinBaseQueryCodeTight sessCoinBaseQueryCodeTight_ok sessCoinBaseTightDynKit
  sessCoinBase_gsuppFiniteAll_tight sessCoinBase_himpl_tight sessSpqr1600_opTableOKSize
  spkCoinLiftCtx spkOpCapTight spkPtPrfLiftCtx spkPureOnlyE wk1Comp_eq_renameM)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_dropSamplePtC_eq
  compNodes_le_size compNodes_liftC_le compQFit_true compReq_reSampC exprNodes_inlOps
  exprNodes_inrOps nativeRC_reSampR_eq smQDesCode_desOK_sharp spkSessDelta spkSessDst spkSessFB
  spkSessHB spkSessRespCap spkSessTD spkSessTS spkSessXF spkSessXI spkSessXS)
open Computational.Proofs.WordRAM.Session.WireBijIso.WireIso (ofBij ofBij_bridge)

namespace Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit

/-! ## §1. Inline `.grp .ptEq` `ExtCode` (`hop2ExtCode`) & `BlobEqSpec` Properties -/

section Hop2ExtCode

/-- The `AtomicGroupOp.ptEq` operator tag in `atomicSessionOps`. -/
@[expose] def oPtEq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op :=
  .inl (.inl (.inr .ptEq))

/-- Post-`unqueryPtEqC` operator predicate: `sessLiftOpPred pureOkOpB` (`atomicPureOps` covered by
`compMFTbl ∪ atomicSpqrStateSplitTbl`) OR `.grp .ptEq`! -/
@[expose] def hop2PostOpPred {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) : Prop :=
  sessLiftOpPred (fun p => pureOkOpB p = true) o ∨ o = oPtEq

/-- `BlobEqSpec` for `oPtEq` (`Pt × Pt → Bool`) under `LawfulBitCodec Pt`. -/
@[expose] def ptBlobEqSpec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hLaw : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    BlobEqSpec (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (aEnc ℓ Pt) oPtEq where
  b₁ := .pt
  b₂ := .pt
  hdom := rfl
  hcod := rfl
  eval_eq x y := by
    change decide (x = y) = decide (BitCodec.encode x = BitCodec.encode y)
    by_cases h : x = y
    · subst h; simp
    · have hne : BitCodec.encode x ≠ BitCodec.encode y :=
        fun he => h ((encode_eq_iff_of_lawful hLaw x y).mp he)
      simp [h, hne]

/-- Macro-free `ExtCode` for `hop2PrgRedK` and `hop2PrfRedK`: extends `sessSpqrExtCode …
(atomicSpqrStateSplitTbl ℓ Pt w)` solely on `oPtEq = .inl (.inl (.inr .ptEq))` with `codeBlobEq w`
(requiring **no** `LawfulBitCodec Pt` argument in the code definition). -/
@[expose] def hop2ExtCode {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) :=
  let E₀ := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
  { E₀ with
    op := fun o ga la =>
      if isPtEqOp o then codeBlobEq w ga la else E₀.op o ga la
    opLen := fun o la =>
      if isPtEqOp o then la + 48 else E₀.opLen o la
    opReq := fun o ra =>
      if isPtEqOp o then opReq ra else E₀.opReq o ra
    opX := fun o =>
      match o with
      | .inl (.inl (.inr .ptEq)) => fun v =>
        blobEqExtra w (BitCodec.encode v.1).length (BitCodec.encode v.2).length
      | o' => E₀.opX o' }

theorem hop2ExtCode_extOKOn_false {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hB : 28 ≤ B) :
    ExtOKOn (fun _ => False) w RAMMacros.none (aEnc ℓ Pt) B
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have h0 := sessSpqrExtCode_extOKOn_false (M := RAMMacros.none) (enc := aEnc ℓ Pt)
    (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    (w := w) (atomicSpqrStateSplitTbl ℓ Pt w) hB
  exact
    { findB_ok := h0.findB_ok
      anyB_ok := h0.anyB_ok
      mapB_ok := h0.mapB_ok
      foldrB_ok := h0.foldrB_ok
      op_ok := fun _ _ _ _ _ _ h _ => h.elim }

/-- Expressions generated by `unqueryPtEqC` on a `sessLiftOpPred pureOkOpB` computation: either
a pure expression (`ExprOps (sessLiftOpPred pureOkOpB)`), or a top-level `.op oPtEq ea` with a
pure argument `ea`. -/
@[expose] def ExprPureOrTopPtEq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) : Prop :=
  ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e ∨
    ∃ (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod PtT PtT))
      (ht : t = .bool),
      e = ht ▸ .op oPtEq ea ∧
      ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) ea

private theorem hop2ExtCode_eq_spqr_on_pure {ℓ : ℕ} (w : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e →
      let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
      let E₀ := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
      compileExpr w E e = compileExpr w E₀ e ∧ exprLen E e = exprLen E₀ e ∧
      exprReq E e = exprReq E₀ e ∧ exprExtra E e = exprExtra E₀ e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | op o a ih =>
      rintro ⟨ho, ha⟩; obtain ⟨h1, h2, h3, h4⟩ := ih ha
      rcases o with ((((p | _) | _) | _) | _)
      · dsimp only [compileExpr, exprLen, exprReq, exprExtra]; rw [h1, h2, h3, h4]; exact ⟨rfl, rfl, rfl, rfl⟩
      all_goals exact ho.elim
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      intro ha; obtain ⟨h1, h2, h3, h4⟩ := ih ha
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]; rw [h1, h2, h3, h4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      rintro ⟨ha, hb⟩; obtain ⟨a1, a2, a3, a4⟩ := iha ha; obtain ⟨b1, b2, b3, b4⟩ := ihb hb
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]; rw [a1, a2, a3, a4, b1, b2, b3, b4]; exact ⟨rfl, rfl, rfl, rfl⟩
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | tset a b c iha ihb ihc | foldrB _ a b c iha ihb ihc =>
      rintro ⟨ha, hb, hc⟩; obtain ⟨a1, a2, a3, a4⟩ := iha ha; obtain ⟨b1, b2, b3, b4⟩ := ihb hb; obtain ⟨c1, c2, c3, c4⟩ := ihc hc
      dsimp only [compileExpr, exprLen, exprReq, exprExtra]; rw [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem compileExpr_hop2ExtCode_pure {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hw64 : 64 ≤ w) (hw35 : 23 * w + 30 ≤ 128 * 35)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e) :
    GenOK w RAMMacros.none (aEnc ℓ Pt) 35
      (compileExpr w (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprLen (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprExtra (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e) e := by
  obtain ⟨h1, h2, h3, h4⟩ := hop2ExtCode_eq_spqr_on_pure w e he
  rw [h1, h2, h3, h4]
  exact compileExpr_sessSpqrExtCode_ok hw64 (by decide) hw35 (atomicSpqrStateSplitTbl ℓ Pt w)
    (atomicSpqrStateSplitTbl_OK ℓ Pt w 35 hw64)
    (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w) e he

theorem compileExpr_hop2ExtCode_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (hLaw : LawfulBitCodec Pt) (hw64 : 64 ≤ w) (hw35 : 23 * w + 30 ≤ 128 * 35)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprPureOrTopPtEq e) :
    GenOK w RAMMacros.none (aEnc ℓ Pt) 35
      (compileExpr w (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprLen (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e)
      (exprExtra (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) e) e := by
  rcases he with hpure | ⟨ea, rfl, rfl, ha⟩
  · exact compileExpr_hop2ExtCode_pure hw64 hw35 e hpure
  · exact gen_blobEq oPtEq (ptBlobEqSpec hLaw) ea _ _ _ _
      (compileExpr_hop2ExtCode_pure hw64 hw35 ea ha)

/-- `OpTableOKSize` at `(1600, 1600, sessPureOpSz ℓ Pt w)` for `hop2ExtCode` (`64 ≤ w` and
`|encode p| ≤ 768`): on `.ptEq`, `blobEqExtra ≤ 35 + 13 * (768 / 64) = 191 ≤ 3200 = 1600 * 2`. -/
theorem hop2ExtCode_opTableOKSize {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    OpTableOKSize (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w).opX
      hop2PostOpPred 1600 1600 (sessPureOpSz ℓ Pt w) := by
  have hBase := sessSpqr1600_opTableOKSize (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw64
  intro o ho x
  rcases ho with hp | rfl
  · have hEq : (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w).opX o x =
        (sessSpqrExtCode C K Dh encPt encT decT lam w
          (atomicSpqrStateSplitTbl ℓ Pt w)).opX o x := by
      rcases o with ((((p | _) | _) | _) | _)
      · rfl
      all_goals exact hp.elim
    rw [hEq]
    exact hBase o hp x
  · change blobEqExtra w (BitCodec.encode x.1).length (BitCodec.encode x.2).length ≤
      1600 * 2 + 1600 * 0
    have h1 := blobEqExtra_le_min w (BitCodec.encode x.1).length (BitCodec.encode x.2).length
    have hmin : min (BitCodec.encode x.1).length (BitCodec.encode x.2).length ≤ 768 :=
      (Nat.min_le_left _ _).trans (hPt768 x.1)
    have hdiv : min (BitCodec.encode x.1).length (BitCodec.encode x.2).length / w ≤ 12 := by
      have h64 : min (BitCodec.encode x.1).length (BitCodec.encode x.2).length / w ≤
          min (BitCodec.encode x.1).length (BitCodec.encode x.2).length / 64 :=
        Nat.div_le_div_left hw64 (by decide)
      omega
    omega

private theorem compMFTbl_orElse_spqr_bndN {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hwN : w ≤ N) :
    TblBnd ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))
      (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v)
      7 4225 N (compOpW ℓ Pt) :=
  TblBnd.orElse
    ((compMFTbl_bnd ℓ Pt w hw64 (N := N) (by omega) hwN).mono
      (fun _ _ => Nat.add_le_add
        (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600))
        (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 1600)))
      le_rfl (by decide : 4221 ≤ 4225) (fun _ => le_rfl))
    ((atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 hwN (compSz ℓ Pt w) (fun _ => le_rfl)).mono
      (fun _ _ => le_rfl) le_rfl (by decide : 4221 ≤ 4225) (fun _ => Nat.zero_le _))

/-- Tight `ExtR 16` bound for `hop2ExtCode` (`64 ≤ w`), keeping `compReq ≤ 160 * R.size < 2 ^ 33 ≪
2 ^ 36 = spkSessHB 0` even at `n = 0`. -/
theorem hop2ExtCode_extR16 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ExtR 16 (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have hLb : ExtR 16 (loopBase (atomicPureOps ℓ Pt)) :=
    { findB := fun _ ra rb => by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
      anyB := fun _ ra rb => by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
      mapB := fun _ ra rb => by show max 5 (max ra (rb + 4)) ≤ _; omega
      foldrB := fun _ ra rb rc => by show max 5 (max rb (max (ra + 1) (rc + 4))) ≤ _; omega
      op := fun _ ra => by show ra ≤ _; omega }
  have h0 : ExtR 16
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
    sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR
      (withInlineE_extR _ _ hLb (compMFTbl_orElse_spqr_bndN hw64 (Nat.le_refl w))
        (by decide : 7 ≤ 16)))))
  refine
    { findB := h0.findB
      anyB := h0.anyB
      mapB := h0.mapB
      foldrB := h0.foldrB
      op := fun o ra => ?_ }
  dsimp only [hop2ExtCode]
  split_ifs
  · dsimp only [opReq]; omega
  · exact h0.op o ra

theorem hop2ExtCode_extL {ℓ w C_L : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (hC : 4225 ≤ C_L)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ExtL C_L (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w) := by
  have h0 : ExtL C_L
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
    sumInl_extL (sumInl_extL (sumInl_extL (sumInl_extL
      (withInlineE_extL _ _ (loopBase_extL (atomicPureOps ℓ Pt) (by omega))
        (compMFTbl_orElse_spqr_bndN hw64 (Nat.le_refl w)) hC))))
  refine
    { findB := h0.findB
      anyB := h0.anyB
      mapB := h0.mapB
      foldrB := h0.foldrB
      op := fun o la => ?_ }
  dsimp only [hop2ExtCode]
  split_ifs
  · omega
  · exact h0.op o la

end Hop2ExtCode

/-! ## §2. `withInlinePtEqEC`, `unqueryPtEqC` / `unqueryPtEqR`, & Propositional `OracleRAMTransducer` Equality -/

section UnqueryCompilerEq

/-- Type-valued witness that an oracle tag `g` has domain `Pt × Pt` and codomain `Bool`. -/
structure PtEqTagWit {ℓ : ℕ} {Pt : Type} (dom cod : Ty (atomicSig ℓ Pt)) : Type where
  dom_eq : dom = .prod PtT PtT
  cod_eq : cod = .bool

/-- Cast-clean `.ret (.op oPtEq e)` constructor reducing definitionally on `⟨rfl, rfl⟩`. -/
@[expose] def mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ tc :=
  match td, tc, hp, e with
  | _, _, ⟨rfl, rfl⟩, e' => .ret (.op oPtEq e')

private theorem compileComp_mkPtEqRet {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    compileComp w E EC (mkPtEqRet (J := J) hp e) =
      codeBlobEq w (compileExpr w E e) (exprLen E e) ∧
    compileComp.compLen E EC (mkPtEqRet (J := J) hp e) = exprLen E e + 48 ∧
    compReq E EC (mkPtEqRet (J := J) hp e) = opReq (exprReq E e) := by
  rcases hp with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

private theorem reSampC_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (f : SampFn J) {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    reSampC f (mkPtEqRet (J := J) hp e) = mkPtEqRet (J := reSampI J f) hp e := by
  rcases hp with ⟨rfl, rfl⟩; rfl

private theorem cost_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    (mkPtEqRet (J := J) hp e).cost = e.cost + 3 := by
  rcases hp with ⟨rfl, rfl⟩; rfl

private theorem queriesIn_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    QueriesIn U (mkPtEqRet (J := J) hp e) := by
  rcases hp with ⟨rfl, rfl⟩; trivial

private theorem compOps_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {P : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop}
    (hPt : P oPtEq) {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td}
    (he : ExprOps P e) :
    CompOps P (mkPtEqRet (J := J) hp e) := by
  rcases hp with ⟨rfl, rfl⟩; exact ⟨hPt, he⟩

private theorem compNodes_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    compNodes (mkPtEqRet (J := J) hp e) = exprNodes e + 2 := by
  rcases hp with ⟨rfl, rfl⟩
  change 1 + (1 + exprNodes e) = exprNodes e + 2
  omega

private theorem compOpW_mkPtEqRet {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW (sessPureOpW ℓ Pt)
        (mkPtEqRet (J := J) hp e) =
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.exprOpW (sessPureOpW ℓ Pt) e := by
  rcases hp with ⟨rfl, rfl⟩
  exact Nat.zero_add _

private theorem queries_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (wTag : J.Tag → ℕ) (wSamp : J.smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) :
    (mkPtEqRet (J := J) hp e).queries wTag wSamp = 0 := by
  rcases hp with ⟨rfl, rfl⟩; rfl

private theorem eval_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td) (ρ : Env Γ) :
    (mkPtEqRet (J := J) hp e).eval ρ =
      pure (hp.cod_eq.symm ▸ decide ((hp.dom_eq ▸ e.eval ρ).1 = (hp.dom_eq ▸ e.eval ρ).2)) := by
  rcases hp with ⟨rfl, rfl⟩; rfl

/-- Tag classifier identifying `.inl ⟨.inl (.inl (.inr .ptEq)), _⟩` on `sessBaseIface` (and
`reSampI (sessBaseIface …) f`, which shares `.Tag`, `.dom`, and `.cod` definitionally). -/
@[expose] def ptEqTagBase? {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) →
      Option (PtEqTagWit
        ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g)
        ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).cod g))
  | .inl ⟨.inl (.inl (.inr .ptEq)), _⟩ => some ⟨rfl, rfl⟩
  | _ => none

/-- Tag classifier identifying `.inl ⟨.inl (.inl (.inr .ptEq)), _⟩` on `sessCoinBaseIface` (and
`reSampI (sessCoinBaseIface …) f`). -/
@[expose] def ptEqTagCoin? {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) →
      Option (PtEqTagWit
        ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).dom g)
        ((sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).cod g))
  | .inl ⟨.inl (.inl (.inr .ptEq)), _⟩ => some ⟨rfl, rfl⟩
  | _ => none

/-- Override `EC₀ : ExtCodeC AOps J` on `ptEqTag?` tags with `codeBlobEq w`, `(· + 48)`, and
`opReq` — matching `hop2ExtCode.op oPtEq`, `hop2ExtCode.opLen oPtEq`, and `hop2ExtCode.opReq oPtEq`
instruction-for-instruction! -/
@[expose] def withInlinePtEqEC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (w : ℕ)
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J) :
    ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J :=
  { EC₀ with
    query := fun g ge le =>
      match ptEqTag? g with
      | some _ => codeBlobEq w ge le
      | none => EC₀.query g ge le
    queryLen := fun g le =>
      match ptEqTag? g with
      | some _ => le + 48
      | none => EC₀.queryLen g le
    queryReq := fun g re =>
      match ptEqTag? g with
      | some _ => opReq re
      | none => EC₀.queryReq g re }

/-- Replace every `Comp.query g e` matching `ptEqTag? g` with `Comp.ret (.op oPtEq e)`. -/
@[expose] def unqueryPtEqC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (unqueryPtEqC ptEqTag? c) (unqueryPtEqC ptEqTag? k)
  | _, _, .ite b c d => .ite b (unqueryPtEqC ptEqTag? c) (unqueryPtEqC ptEqTag? d)
  | _, _, .caseOpt b c d => .caseOpt b (unqueryPtEqC ptEqTag? c) (unqueryPtEqC ptEqTag? d)
  | _, _, .caseSum b c d => .caseSum b (unqueryPtEqC ptEqTag? c) (unqueryPtEqC ptEqTag? d)
  | _, _, .sample s e => .sample s e
  | _, _, .query g e =>
    match ptEqTag? g with
    | some hp => mkPtEqRet hp e
    | none => .query g e
  | _, _, .iter n e b => .iter n e (unqueryPtEqC ptEqTag? b)
  | _, _, .findM n e b => .findM n e (unqueryPtEqC ptEqTag? b)
  | _, _, .anyM n e b => .anyM n e (unqueryPtEqC ptEqTag? b)
  | _, _, .mapM n e b => .mapM n e (unqueryPtEqC ptEqTag? b)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (unqueryPtEqC ptEqTag? p) mk
  | _, _, .foldM K l z f => .foldM K l z (unqueryPtEqC ptEqTag? f)

/-- Reduction-level `unqueryPtEqC` across `init`, `handle`, and `finish`. -/
@[expose] def unqueryPtEqR {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out) :
    CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out where
  σ := R.σ
  init := unqueryPtEqC ptEqTag? R.init
  handle := unqueryPtEqC ptEqTag? R.handle
  finish := unqueryPtEqC ptEqTag? R.finish

/-- **Exact generator, code-length, and frame-requirement equalities** between
`(withInlinePtEqEC w ptEqTag? EC₀, cm)` and `(EC₀, unqueryPtEqC ptEqTag? cm)`. -/
theorem compileComp_withInlinePtEqEC_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    compileComp w E (withInlinePtEqEC w ptEqTag? EC₀) cm =
      compileComp w E EC₀ (unqueryPtEqC ptEqTag? cm) ∧
    compLen E (withInlinePtEqEC w ptEqTag? EC₀) cm =
      compLen E EC₀ (unqueryPtEqC ptEqTag? cm) ∧
    compReq E (withInlinePtEqEC w ptEqTag? EC₀) cm =
      compReq E EC₀ (unqueryPtEqC ptEqTag? cm) := by
  induction cm with
  | ret _ | sample _ _ => exact ⟨rfl, rfl, rfl⟩
  | query g e =>
    dsimp only [compLen, unqueryPtEqC]
    cases h : ptEqTag? g with
    | none => dsimp only [compileComp, compileComp.compLen, compReq, withInlinePtEqEC]; rw [h]; exact ⟨rfl, rfl, rfl⟩
    | some hp =>
      dsimp only [compileComp, compileComp.compLen, compReq, withInlinePtEqEC]; rw [h]
      have hc := compileComp_mkPtEqRet (w := w) EC₀ hp e; exact ⟨hc.1.symm, hc.2.1.symm, hc.2.2.symm⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    have h1L : compileComp.compLen _ (withInlinePtEqEC w ptEqTag? EC₀) _ = _ := ih1.2.1
    have h2L : compileComp.compLen _ (withInlinePtEqEC w ptEqTag? EC₀) _ = _ := ih2.2.1
    dsimp only [compileComp, compLen, compileComp.compLen, compReq, unqueryPtEqC]
    rw [ih1.1, h1L, ih1.2.2, ih2.1, h2L, ih2.2.2]; exact ⟨rfl, rfl, rfl⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    have hL : compileComp.compLen _ (withInlinePtEqEC w ptEqTag? EC₀) _ = _ := ih.2.1
    dsimp only [compileComp, compLen, compileComp.compLen, compReq, unqueryPtEqC]
    rw [ih.1, hL, ih.2.2]; exact ⟨rfl, rfl, rfl⟩

/-- `reSampC f` commutes propositionally with `unqueryPtEqC` (since `reSampC` transforms `.sample`
while `unqueryPtEqC` transforms `.query`). -/
theorem reSampC_unqueryPtEqC_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (f : SampFn J)
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    reSampC f (unqueryPtEqC ptEqTag? cm) = unqueryPtEqC (J := reSampI J f) ptEqTag? (reSampC f cm) := by
  induction cm with
  | query g e => dsimp only [unqueryPtEqC, reSampC]; cases ptEqTag? g with | none => rfl | some hp => exact reSampC_mkPtEqRet f hp e
  | sample s a => dsimp only [unqueryPtEqC, reSampC]
  | _ => simp_all [unqueryPtEqC, reSampC]

/-- Every `.query g e` matching `ptEqTag?` has `J.qCost g = 2` (`(.query g e).cost = e.cost + 2`),
whereas `(.ret (.op oPtEq e)).cost = e.cost + 3`, giving `cm.cost ≤ (unqueryPtEqC cm).cost ≤
3 * cm.cost`. -/
theorem cost_unqueryPtEqC_bounds {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (hqCost : ∀ g hp, ptEqTag? g = some hp → J.qCost g = 2)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    cm.cost ≤ (unqueryPtEqC ptEqTag? cm).cost ∧
      (unqueryPtEqC ptEqTag? cm).cost ≤ 3 * cm.cost := by
  have hmul : ∀ n a b, a ≤ b → b ≤ 3 * a → n * a ≤ n * b ∧ n * b ≤ 3 * (n * a) := fun n a b h1 h2 =>
    ⟨Nat.mul_le_mul_left n h1, (Nat.mul_le_mul_left n h2).trans (by rw [← Nat.mul_assoc, Nat.mul_comm n 3, Nat.mul_assoc])⟩
  induction cm with
  | ret _ | sample _ _ | bind _ _ _ _ | ite _ _ _ _ _ | caseOpt _ _ _ _ _ | caseSum _ _ _ _ _ =>
    dsimp only [unqueryPtEqC, Comp.cost]; omega
  | query g e =>
    dsimp only [unqueryPtEqC]; cases h : ptEqTag? g with
    | none => dsimp only [Comp.cost]; omega
    | some hp => have := hqCost g hp h; rw [cost_mkPtEqRet hp e]; dsimp only [Comp.cost]; omega
  | iter n _ body ih | findM n _ body ih | anyM n _ body ih | mapM n _ body ih | foldM n _ _ body ih =>
    have := hmul n (body.cost + 1) ((unqueryPtEqC ptEqTag? body).cost + 1) (by omega) (by omega)
    dsimp only [unqueryPtEqC, Comp.cost]; omega
  | consumeFirstM K _ p mk ih =>
    have := hmul K (p.cost + mk.cost + 1) ((unqueryPtEqC ptEqTag? p).cost + mk.cost + 1) (by omega) (by omega)
    dsimp only [unqueryPtEqC, Comp.cost]; omega

/-- `RedCode` wrapper matching `nativeRC` on `unqueryPtEqR` instruction-for-instruction AND
fuel-for-fuel (`35 * R_base.cost + (35 * (R_uq.cost - R_base.cost) + x) = 35 * R_uq.cost + x`). -/
@[expose] def hop2NativeRC {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (R_base : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd
      rIn aIn aOut out)
    (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF : ℕ) : RedCode :=
  let R_uq := unqueryPtEqR ptEqTag? R_base
  let rc₀ := nativeRC E EC₀ R_uq cc FB HB dst xI xS xF
  { init := { rc₀.init with xMax := 35 * (R_uq.init.cost - R_base.init.cost) + xI }
    step := { rc₀.step with xMax := 35 * (R_uq.handle.cost - R_base.handle.cost) + xS }
    fin := { rc₀.fin with xMax := 35 * (R_uq.finish.cost - R_base.finish.cost) + xF } }

/-- **Propositional `OracleRAMTransducer` equality (`=`)** between compiling `R_base` under
`withInlinePtEqEC` + `hop2NativeRC` and compiling `unqueryPtEqR ptEqTag? R_base` under `EC₀` +
`nativeRC`! -/
theorem compileRedB_withInlinePtEqEC_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (hqCost : ∀ g hp, ptEqTag? g = some hp → J.qCost g = 2)
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    (R_base : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd
      rIn aIn aOut out)
    (cc : CodecCode (atomicSig ℓ Pt)) (FB HB dst xI xS xF : ℕ) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    compileRedB 35 w E (withInlinePtEqEC w ptEqTag? EC₀) R_base
        (hop2NativeRC E EC₀ ptEqTag? R_base cc FB HB dst xI xS xF) =
      compileRedB 35 w E EC₀ (unqueryPtEqR ptEqTag? R_base)
        (nativeRC E EC₀ (unqueryPtEqR ptEqTag? R_base) cc FB HB dst xI xS xF) := by
  have hI := (compileComp_withInlinePtEqEC_eq (w := w) ptEqTag? EC₀ R_base.init).1
  have hS := (compileComp_withInlinePtEqEC_eq (w := w) ptEqTag? EC₀ R_base.handle).1
  have hF := (compileComp_withInlinePtEqEC_eq (w := w) ptEqTag? EC₀ R_base.finish).1
  have hcI := (cost_unqueryPtEqC_bounds ptEqTag? hqCost R_base.init).1
  have hcS := (cost_unqueryPtEqC_bounds ptEqTag? hqCost R_base.handle).1
  have hcF := (cost_unqueryPtEqC_bounds ptEqTag? hqCost R_base.finish).1
  dsimp only [compileRedB, mkTransducer, compilePhase, hop2NativeRC, phaseFuel, nativeRC,
    initPCN, handlePCN, finishPCN, unqueryPtEqR]
  rw [hI, hS, hF]
  congr 1 <;> omega

/-- Concrete `SessBaseRedParams` for `hop2PrfRedK` (and `dynHop2PrfRedKTier1`) at `B = 35`. -/
@[expose] def mkHop2PtPrfParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ) {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) :=
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let R_base := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) R
  { B := 35
    E := E
    EC := withInlinePtEqEC w ptEqTagBase? EC₀
    rc := hop2NativeRC E EC₀ ptEqTagBase? R_base cc spkSessFB (spkSessHB n) spkSessDst
      (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) }

/-- Concrete `SessCoinBaseRedParams` for `hop2PrgRedK` (and `dynHop2PrgRedKTier1`) at `B = 35`. -/
@[expose] def mkHop2CoinParamsTight (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n q : ℕ) {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
    concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let R_base := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  { B := 35
    E := E
    EC := withInlinePtEqEC w ptEqTagCoin? EC₀
    rc := hop2NativeRC E EC₀ ptEqTagCoin? R_base cc spkSessFB (spkSessHB n) spkSessDst
      (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) }

theorem ptEqTagBase?_qCost {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    ∀ (g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag) (hp : _),
      ptEqTagBase? g = some hp →
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).qCost g = 2 := by
  rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg
  · cases hg
  · cases hg
  · cases o <;> cases hg; rfl
  · cases hg
  · cases hg
  · cases hg

theorem ptEqTagCoin?_qCost {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ (g : (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).Tag) (hp : _),
      ptEqTagCoin? g = some hp →
      (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam).qCost g = 2 := by
  rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg
  · cases hg
  · cases hg
  · cases o <;> cases hg; rfl
  · cases hg
  · cases hg
  · cases hg

private theorem compileRedB_hop2_reSamp_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} {rIn : Ty (atomicSig ℓ Pt)}
    (hw0 : 0 < w) (f : SampFn J)
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (hqCost : ∀ g hp, ptEqTag? g = some hp → J.qCost g = 2)
    (EC₀ : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J)
    (R_base : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J
      (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let R_uq := unqueryPtEqR (J := reSampI J f) ptEqTag? (reSampR f R_base)
    compileRedB 35 w E (withInlinePtEqEC w ptEqTag? EC₀) R_base
        (hop2NativeRC E EC₀ ptEqTag? R_base cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) =
      compileRedB 35 w E (reSampEC f EC₀) R_uq
        (nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) := by
  intro E cc R_uq
  have hReEq : reSampR f (unqueryPtEqR ptEqTag? R_base) = R_uq := by
    dsimp only [R_uq, reSampR, unqueryPtEqR]; rw [reSampC_unqueryPtEqC_eq, reSampC_unqueryPtEqC_eq, reSampC_unqueryPtEqC_eq]
  rw [compileRedB_withInlinePtEqEC_eq (w := w) ptEqTag? hqCost EC₀ R_base cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n),
    ← compileRedB_reSampR f 35 w E EC₀ (unqueryPtEqR ptEqTag? R_base), ← nativeRC_reSampR_eq f E EC₀, hReEq]

/-- **Exact `=` transducer identity for `compileSessBaseAdv` on `mkHop2PtPrfParamsTight`**. -/
theorem compileSessBaseAdv_hop2_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
      concreteCompMapCfmCode
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R))
    compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
        (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
      compileRedB 35 w E (reSampEC f EC₀) R_uq
        (nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) :=
  compileRedB_hop2_reSamp_eq hw0 _ ptEqTagBase? ptEqTagBase?_qCost _ _

/-- **Exact `=` transducer identity for `compileSessCoinBase` on `mkHop2CoinParamsTight`**. -/
theorem compileSessCoinBase_hop2_eq {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote]
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
      concreteCompMapCfmCode
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
    compileSessCoinBase w
        (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R =
      compileRedB 35 w E (reSampEC f EC₀) R_uq
        (nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst
          (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) :=
  compileRedB_hop2_reSamp_eq hw0 _ ptEqTagCoin? ptEqTagCoin?_qCost _ _

/-! ### Static AST preservation across `unqueryPtEqC` / `unqueryPtEqR` -/

theorem queriesIn_unqueryPtEqC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    QueriesIn (fun g => (ptEqTag? g).isNone = true) (unqueryPtEqC ptEqTag? cm) := by
  induction cm with
  | ret _ | sample _ _ => trivial
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases h : ptEqTag? g with
    | none => simp [QueriesIn, h]
    | some hp => exact queriesIn_mkPtEqRet hp e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1, ih2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    exact ih

/-- Expression-predicate lift across `Comp` constructors. -/
@[expose] def CompPE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {J : Iface S T}
    (PE : ∀ {Γ' : List (Ty S)} {t' : Ty S}, Expr O Γ' t' → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O J Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => PE e
  | _, _, .bind c k => CompPE PE c ∧ CompPE PE k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    PE b ∧ CompPE PE c ∧ CompPE PE d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    PE e ∧ CompPE PE b
  | _, _, .consumeFirstM _ l p mk => PE l ∧ CompPE PE p ∧ PE mk
  | _, _, .foldM _ l z f => PE l ∧ PE z ∧ CompPE PE f

private theorem exprPureOrTopPtEq_of_pure {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t}
    (he : ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e) :
    ExprPureOrTopPtEq e :=
  Or.inl he

private theorem compPE_mkPtEqRet {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    {e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td}
    (he : ExprOps (sessLiftOpPred (fun p => pureOkOpB p = true)) e) :
    CompPE ExprPureOrTopPtEq (mkPtEqRet (J := J) hp e) := by
  rcases hp with ⟨rfl, rfl⟩
  exact Or.inr ⟨e, rfl, rfl, he⟩

theorem compPE_unqueryPtEqC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t}
    (hcm : CompOps (sessLiftOpPred (fun p => pureOkOpB p = true)) cm) :
    CompPE ExprPureOrTopPtEq (unqueryPtEqC ptEqTag? cm) := by
  induction cm with
  | ret _ | sample _ _ => exact exprPureOrTopPtEq_of_pure hcm
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => exact exprPureOrTopPtEq_of_pure hcm
    | some hp => exact compPE_mkPtEqRet hp hcm
  | bind _ _ ih1 ih2 => exact ⟨ih1 hcm.1, ih2 hcm.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨exprPureOrTopPtEq_of_pure hcm.1, ih1 hcm.2.1, ih2 hcm.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    exact ⟨exprPureOrTopPtEq_of_pure hcm.1, ih hcm.2⟩
  | consumeFirstM _ _ _ _ ih =>
    exact ⟨exprPureOrTopPtEq_of_pure hcm.1, ih hcm.2.1, exprPureOrTopPtEq_of_pure hcm.2.2⟩
  | foldM _ _ _ _ ih =>
    exact ⟨exprPureOrTopPtEq_of_pure hcm.1, exprPureOrTopPtEq_of_pure hcm.2.1, ih hcm.2.2⟩

private theorem asmCompileComp_of_exprPE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {PE : ∀ {Γ' : List (Ty S)} {t' : Ty S}, Expr O Γ' t' → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) (U : I.Tag → Prop)
    (hExpr : ∀ {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t'), PE e →
      GenOK w M enc B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e)
    (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeOKOn (O := O) w M enc A B U qc)
    (hmc : CompMapCfmOK (O := O) w M enc A B mc)
    (hB : 28 ≤ B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → Nat}
    (hX : CompXB A E (asmExtCodeC sc qc mc) cm X) (hO : CompPE PE cm) (hU : QueriesIn U cm) :
    GenOKC w M enc A B (compileComp w E (asmExtCodeC sc qc mc) cm)
      (compLen E (asmExtCodeC sc qc mc) cm) (compReq E (asmExtCodeC sc qc mc) cm) X cm := by
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExpr e hO
    refine ⟨hl, time, fun ρ => ?_, fun p offs dst room o hr hblk =>
      CompOKG_ret e (ok p offs dst room o hr hblk)⟩
    have := hb ρ; have := h ρ
    simp only [Comp.cost, Nat.mul_add, Nat.mul_one]
    omega
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    exact genC_bind c k (ihc hO.1 hU.1) (ihk hO.2 hU.2) h (by omega)
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    exact (genC_ite b c d (hExpr b hO.1) (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2) (by omega)).mono_X h
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    exact (genC_caseOpt e n s (hExpr e hO.1) (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2)
      (by omega)).mono_X h
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    exact (genC_caseSum e l r (hExpr e hO.1) (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2)
      (by omega)).mono_X h
  | sample s e X h =>
    intro hO _
    exact (genC_sample s e hsc (hExpr e hO)).mono_X h
  | query g e X h =>
    intro hO hU
    exact (genC_queryAt g e (hqc g hU) (hExpr e hO)).mono_X h
  | iter n e body Xb Y X _ hY h ihb =>
    intro hO hU
    exact (genC_iter n e body Y (hExpr e hO.1) (ihb hO.2 hU) hY (by omega)).mono_X h
  | findM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genC_findM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | anyM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genC_anyM K l p (hExpr l hO.1) (ihp hO.2 hU) (by omega)).mono_X h
  | mapM K l f Xf X _ h ihf =>
    intro hO hU
    exact (hmc.mapM_ok K l f _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihf hO.2 hU)).mono_X h
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hO hU
    exact (hmc.consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ (hExpr l hO.1) (ihp hO.2.1 hU)
      (hExpr mk hO.2.2)).mono_X h
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hO hU
    exact (genC_foldM K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (ihf hO.2.2 hU) hY
      (by omega)).mono_X h

theorem compOps_unqueryPtEqC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {P : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop}
    (hPt : P oPtEq)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t}
    (hcm : CompOps P cm) :
    CompOps P (unqueryPtEqC ptEqTag? cm) := by
  induction cm with
  | ret _ | sample _ _ => exact hcm
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => exact hcm
    | some hp => exact compOps_mkPtEqRet hPt hp hcm
  | bind _ _ ih1 ih2 => exact ⟨ih1 hcm.1, ih2 hcm.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨hcm.1, ih1 hcm.2.1, ih2 hcm.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    exact ⟨hcm.1, ih hcm.2⟩
  | consumeFirstM _ _ _ _ ih =>
    exact ⟨hcm.1, ih hcm.2.1, hcm.2.2⟩
  | foldM _ _ _ _ ih =>
    exact ⟨hcm.1, hcm.2.1, ih hcm.2.2⟩

theorem redOps_unqueryPtEqR {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out}
    (hR : RedOps (sessLiftOpPred (fun p => pureOkOpB p = true)) R) :
    RedOps hop2PostOpPred (unqueryPtEqR ptEqTag? R) :=
  have h1 : RedOps hop2PostOpPred R :=
    ⟨CompOps.mono (fun _ => Or.inl) R.init hR.1,
     CompOps.mono (fun _ => Or.inl) R.handle hR.2.1,
     CompOps.mono (fun _ => Or.inl) R.finish hR.2.2⟩
  ⟨compOps_unqueryPtEqC ptEqTag? (Or.inr rfl) h1.1,
   compOps_unqueryPtEqC ptEqTag? (Or.inr rfl) h1.2.1,
   compOps_unqueryPtEqC ptEqTag? (Or.inr rfl) h1.2.2⟩

theorem compNodes_unqueryPtEqC_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    compNodes (unqueryPtEqC ptEqTag? cm) ≤ 2 * compNodes cm := by
  induction cm with
  | ret _ | sample _ _ => dsimp only [unqueryPtEqC, compNodes]; omega
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => dsimp only [compNodes]; omega
    | some hp => rw [compNodes_mkPtEqRet hp e]; dsimp only [compNodes]; omega
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [unqueryPtEqC, compNodes]; omega
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [unqueryPtEqC, compNodes]; omega

theorem compOpW_unqueryPtEqC_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) :
    Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW (sessPureOpW ℓ Pt)
        (unqueryPtEqC ptEqTag? cm) =
      Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW (sessPureOpW ℓ Pt) cm := by
  induction cm with
  | ret _ | sample _ _ => rfl
  | query g e =>
    dsimp only [unqueryPtEqC]
    cases ptEqTag? g with
    | none => rfl
    | some hp => exact compOpW_mkPtEqRet hp e
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    dsimp only [unqueryPtEqC, Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW]
    rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [unqueryPtEqC, Computational.Proofs.WordRAM.Compile.CodeSizeDepth.compOpW]
    rw [ih]

private theorem preReSampAtomicSampCode_R16 {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {ι : Type}
    {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (hJ : J.smp = atomicBaseSamplers ℓ Pt) (w : ℕ) (hw0 : 0 < w) :
    SampR 16 (preReSampAtomicSampCode hJ w hw0) := by
  rcases J with ⟨_, _, _, _, _, _, _, _, smp⟩
  dsimp only at hJ; subst hJ
  exact ⟨fun _ => by change 1 + 2 ≤ 16; decide⟩

private theorem sessBasePtPrfQueryCodeTight_R16 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 16 (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | ⟨⟩)
    · exact nomatch h
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · dsimp only [sessBasePtPrfQueryCodeTight]
      by_cases ho : Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'; simp only [show Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
        change 1 + 2 ≤ 16; decide
    · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | (change 1 + 2 ≤ 16; decide)
    · change 1 + 2 ≤ 16; decide

private theorem sessCoinBaseQueryCodeTight_R16 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) :
    QueryR 16 (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) where
  req_le g := by
    rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o, h⟩ | (⟨s, hs⟩ | g₀)
    · exact nomatch h
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · change 1 + 2 ≤ 16; decide
    · dsimp only [sessCoinBaseQueryCodeTight]
      by_cases ho : Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat o = true
      · simp only [ho, ↓reduceDIte]; change 1 + 2 ≤ 16; decide
      · have ho' : o = .spqrChainAddEpoch := by cases o <;> first | rfl | exact absurd rfl ho
        subst ho'; simp only [show Computational.Proofs.WordRAM.Native.SessQuerySer.spqrOpFlat .spqrChainAddEpoch = false from rfl, Bool.false_eq_true, ↓reduceDIte]
        change 1 + 2 ≤ 16; decide
    · rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Bool.noConfusion hs | (change 1 + 2 ≤ 16; decide)
    · exact nomatch g₀

private theorem sessTbl_post_exprNodes_local {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 := by
  rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) h
  · exact nomatch h
  all_goals
    dsimp only [sessTbl, ReductionDsl.OpQuerySess.OpQTbl.sum,
      ReductionDsl.OpQuerySess.fig8Tbl, ReductionDsl.OpQuerySess.fsTbl,
      ReductionDsl.OpQuerySess.ptEncTbl, ReductionDsl.OpQuerySess.symTbl,
      ReductionDsl.OpQuerySess.grpTbl, ReductionDsl.OpQuerySess.ptDecTbl,
      ReductionDsl.OpQuerySess.curveTbl, ReductionDsl.OpQuerySess.spqrTbl,
      Option.map, Option.get, Expr.inlOps, Expr.inrOps, exprNodes]; omega

private theorem hop2_compReq_le_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T')
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (hTbl : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4)
    (stbl : SampQTbl (withAtomicSmp I₀) T')
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (QC : QueryCode (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (hQR : QueryR 16 QC)
    (ptEqTag? : (g : (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)).Tag) →
      Option (PtEqTagWit ((withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)).dom g)
        ((withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)).cod g)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I₀) Γ t)
    (hno : LiftCompileSessPt.noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl cm) = true) :
    let hw0 : 0 < w := by omega
    compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) QC concreteCompMapCfmCode))
      (unqueryPtEqC (J := reSampI _ f) ptEqTag?
        (reSampC f (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno))) ≤ 1024 * cm.size := by
  intro hw0; rw [← reSampC_unqueryPtEqC_eq, compReq_reSampC]
  have h1 := compReq_le_nodes (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
    (asmExtCodeC (preReSampAtomicSampCode rfl w hw0) QC concreteCompMapCfmCode)
    (by decide : 4 ≤ 16) (hop2ExtCode_extR16 hw64)
    (asmExtRC _ _ concreteCompMapCfmCode (by decide) (preReSampAtomicSampCode_R16 rfl w hw0) hQR (concreteCompMapCfmCode_R (by decide : 7 ≤ 16)))
    (unqueryPtEqC ptEqTag? (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno))
  have h2 := compNodes_unqueryPtEqC_le ptEqTag? (dropSamplePtC (liftC (withAtomicSmp I₀) Emb tbl stbl cm) hno)
  rw [compNodes_dropSamplePtC_eq (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) _ hno] at h2
  have h3 := compNodes_liftC_le (withAtomicSmp I₀) Emb tbl stbl hTbl cm
  have h4 := compNodes_le_size cm
  exact h1.trans ((Nat.mul_le_mul_left 16 h2).trans ((Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left 2 h3)).trans (by omega)))

theorem hop2PtPrf_compReq_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) Γ t) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (unqueryPtEqC (J := reSampI _ f) ptEqTagBase?
        (reSampC f (dropSamplePtC
          (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
          (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
            (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
            (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
            (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) cm)
          (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) cm)))) ≤ 1024 * cm.size :=
  hop2_compReq_le_core hw64 (extractPtPrfBaseIface ℓ Pt) _ _
    (sessTbl_post_exprNodes_local _ C K Dh encPt encT decT lam) _ _ _
    (sessBasePtPrfQueryCodeTight_R16 ℓ Pt C K Dh encPt encT decT lam w (by omega)) ptEqTagBase? cm _

theorem hop2Coin_compReq_le {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compReq (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (unqueryPtEqC (J := reSampI _ f) ptEqTagCoin?
        (reSampC f (dropSamplePtC
          (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
          (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
            (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
          (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)))) ≤ 1024 * cm.size :=
  hop2_compReq_le_core hw64 (coinOnlyIface ℓ Pt) _ _
    (sessTbl_post_exprNodes_local _ C K Dh encPt encT decT lam) _ _ _
    (sessCoinBaseQueryCodeTight_R16 ℓ Pt C K Dh encPt encT decT lam w (by omega)) ptEqTagCoin? cm _

private theorem hop2_tight_redGenOK1_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} (J_re : Iface (atomicSig ℓ Pt) (unifSpec + T))
    [qc : BitCodec (Σ g : J_re.Tag, (J_re.dom g).denote)]
    [ac : BitCodec (Σ q' : (Σ g : J_re.Tag, (J_re.dom g).denote), (wireSpec J_re).Range q')]
    (hRand : J_re.smp = Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR ReductionDsl.AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)))
    (A : AnsPred J_re) (QC_re : QueryCode J_re)
    (ptEqTag? : (g : J_re.Tag) → Option (PtEqTagWit (J_re.dom g) (J_re.cod g)))
    (hQC : QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (fun _ => True) QC_re)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re G Cd rIn aIn aOut out)
    (hOpsPure : RedOps (sessLiftOpPred (fun o => pureOkOpB o = true)) R_re) :
    RedGenOK1 (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      35 w RAMMacros.none (aEnc ℓ Pt) A (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (asmExtCodeC (atomicSampCodeR (I := J_re) w (by omega) hRand) QC_re concreteCompMapCfmCode)
      (unqueryPtEqR (J := J_re) ptEqTag? R_re) := by
  have hsamp : SampCodeOK (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := J_re)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (atomicSampCodeR (I := J_re) w (by omega) hRand) := by
    rw [← sEnc_eq_aEnc ℓ Pt]; exact atomicSampCodeR_ok35' (I := J_re) (qc := qc) (ac := ac) A hw64 hRand
  have hQok : QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      w RAMMacros.none (aEnc ℓ Pt) A 35 (fun g => (ptEqTag? g).isNone = true) QC_re :=
    fun g _ => hQC g trivial
  have hExp := fun {Γ' t'} (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ' t') (he : ExprPureOrTopPtEq e) =>
    compileExpr_hop2ExtCode_ok hLaw hw64 (by omega) e he
  exact
    { init := fun hX => asmCompileComp_of_exprPE _ _ _ concreteCompMapCfmCode _ hExp hsamp hQok (concreteCompMapCfmCode_ok le_rfl) (by decide) hX (compPE_unqueryPtEqC ptEqTag? hOpsPure.1) (queriesIn_unqueryPtEqC ptEqTag? R_re.init)
      handle := fun hX => asmCompileComp_of_exprPE _ _ _ concreteCompMapCfmCode _ hExp hsamp hQok (concreteCompMapCfmCode_ok le_rfl) (by decide) hX (compPE_unqueryPtEqC ptEqTag? hOpsPure.2.1) (queriesIn_unqueryPtEqC ptEqTag? R_re.handle)
      finish := fun hX => asmCompileComp_of_exprPE _ _ _ concreteCompMapCfmCode _ hExp hsamp hQok (concreteCompMapCfmCode_ok le_rfl) (by decide) hX (compPE_unqueryPtEqC ptEqTag? hOpsPure.2.2) (queriesIn_unqueryPtEqC ptEqTag? R_re.finish) }

/-- `RedGenOK1` for `unqueryPtEqR ptEqTagBase? (reSampR f (liftSessBaseRed … R))` under
`hop2ExtCode`. -/
theorem hop2PtPrf_tight_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f) _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R))) := by
  intro hw0 f BR
  rw [reSampEC_sessBase_eq w hw0]
  exact hop2_tight_redGenOK1_core hLaw hw64 _hw192
    (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)) f)
    (qc := BR.domCodec) (ac := BR.pairCodec) rfl
    (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam) _ ptEqTagBase?
    (sessBasePtPrfQueryCodeTight_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    _ (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps)

/-- `RedGenOK1` for `unqueryPtEqR ptEqTagCoin? (reSampR f (liftSessCoinBaseRed … R))` under
`hop2ExtCode`. -/
theorem hop2Coin_tight_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (_hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f) _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))) := by
  intro hw0 f BR
  rw [reSampEC_sessCoinBase_eq w hw0]
  exact hop2_tight_redGenOK1_core hLaw hw64 _hw192
    (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
    (qc := BR.domCodec) (ac := BR.pairCodec) rfl
    (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam) _ ptEqTagCoin?
    (sessCoinBaseQueryCodeTight_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    _ (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps)

end UnqueryCompilerEq

/-! ## §3. `hop2*DynKit`, `SpkLiftCtx` `noPtEqC` Reuse, `ok_unquery_ptEq`, & `dynPatchInitOnlyRed` Transfer -/

section Hop2DynKitAndLiftCtx

@[expose] noncomputable def hop2DynKit_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) (unifSpec + T)}
    (hSmp : J.smp = atomicBaseSamplers ℓ Pt) (f : SampFn J)
    (hRand : (reSampI J f).smp = Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR ReductionDsl.AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)))
    (A : AnsPred (reSampI J f)) (hFin : Computational.Proofs.WordRAM.Compile.GsuppFiniteA.GsuppFiniteAll (reSampI J f) A) (QC : QueryCode J)
    (hECeq : reSampEC f (asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (preReSampAtomicSampCode hSmp w (by omega)) QC concreteCompMapCfmCode) =
      asmExtCodeC (atomicSampCodeR (I := reSampI J f) w (by omega) hRand) (reSampQC f QC) concreteCompMapCfmCode) :
    DynKit (I := reSampI J f) w RAMMacros.none (aEnc ℓ Pt) A
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode hSmp w (by omega)) QC concreteCompMapCfmCode)) :=
  DynKit.ofSize (I := reSampI J f) (A := A)
    (hop2ExtCode_extOKOn_false (by decide)) hFin (hop2ExtCode_opTableOKSize hw64 hPt768)
    (fun _ _ => 6) (fun g x => QC.XQ g x + 6) (fun e _ => ExprOps hop2PostOpPred e)
    (fun e ρ he => exprCalls_of_exprOps e ρ he)
    (fun s' _ e ρ _ => by
      rw [hECeq]
      change (atomicSampCodeR (I := reSampI J f) w (by omega) hRand).XS s' (e.eval ρ) + 6 ≤ 6
      have h0 : (atomicSampCodeR (I := reSampI J f) w (by omega) hRand).XS s' (e.eval ρ) = 0 :=
        unifSampCodeR_XS (atomicBaseRand ℓ Pt w (by omega)) hRand s' (e.eval ρ)
      omega)
    (fun _ _ _ _ _ => by rw [hECeq]; exact le_rfl)

/-- Run-local `DynKit` for `hop2PrfRedK` (`hop2ExtCode` + `sessBasePtPrfQueryCodeTight`). Notice its
`SiteD` weight table `.W` is **definitionally identical (`rfl`)** to `sessBasePtPrfTightDynKit.W`! -/
@[expose] noncomputable def hop2PtPrfDynKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    DynKit (I := reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f)
      w RAMMacros.none (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam : AnsPred (reSampI _ f))
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)) :=
  hop2DynKit_core hw64 hPt768 rfl
    (sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w (by omega)) rfl
    (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
    (sessBasePtPrf_gsuppFiniteAll_tight hLaw w (by omega))
    (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w (by omega))
    (reSampEC_sessBase_eq w (by omega) _)

/-- Run-local `DynKit` for `hop2PrgRedK` (`hop2ExtCode` + `sessCoinBaseQueryCodeTight`). Notice its
`SiteD` weight table `.W` is **definitionally identical (`rfl`)** to `sessCoinBaseTightDynKit.W`! -/
@[expose] noncomputable def hop2CoinDynKit (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    DynKit (I := reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f)
      w RAMMacros.none (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam : AnsPred (reSampI _ f))
      (hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode)) :=
  hop2DynKit_core hw64 hPt768 rfl
    (sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w (by omega)) rfl
    (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
    (sessCoinBase_gsuppFiniteAll_tight hLaw w (by omega))
    (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w (by omega))
    (reSampEC_sessCoinBase_eq w (by omega) _)

theorem hop2PtPrfDynKit_W_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    (hop2PtPrfDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hw64).W =
      (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hw64).W :=
  rfl

theorem hop2CoinDynKit_W_eq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    {w : ℕ} (hw64 : 64 ≤ w) :
    (hop2CoinDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hw64).W =
      (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hw64).W :=
  rfl

/-- `true` iff an unlifted `Comp` contains no `.grp .ptEq` operator node. -/
@[expose] def noPtEqC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noPtEqE e
  | _, _, .bind c k => noPtEqC c && noPtEqC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    noPtEqE b && noPtEqC c && noPtEqC d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
    noPtEqE e && noPtEqC b
  | _, _, .consumeFirstM _ l p mk => noPtEqE l && noPtEqC p && noPtEqE mk
  | _, _, .foldM _ l z f => noPtEqE l && noPtEqE z && noPtEqC f

/-- Tag classifier on `ctx.J_rs` matching `.inl ⟨.inl (.inl (.inr .ptEq)), _⟩` whenever `ctx`'s
table maps `.ptEq`'s raw codomain to `.bool` (satisfied definitionally by both `spkCoinLiftCtx`
and `spkPtPrfLiftCtx`). -/
@[expose] def ctxPtEqTag? {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hRaw : ∀ h : (ctx.tbl oPtEq).isSome = true, ((ctx.tbl oPtEq).get h).raw = .bool) :
    (g : ctx.J_rs.Tag) → Option (PtEqTagWit (ctx.J_rs.dom g) (ctx.J_rs.cod g))
  | .inl ⟨.inl (.inl (.inr .ptEq)), h⟩ => some ⟨rfl, hRaw h⟩
  | _ => none

private theorem exprOps_of_noPtEqE {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t),
      noPtEqE e = true → ExprOps (fun o => isPtEqOp o = false) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil =>
      fun _ => trivial
  | _, _, .op _ a => fun h => by
      obtain ⟨hno_o, ha⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨Bool.not_eq_true _ |>.mp (by simpa using hno_o), exprOps_of_noPtEqE a ha⟩
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOps_of_noPtEqE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => fun h =>
      ⟨exprOps_of_noPtEqE a (Bool.and_eq_true_iff.mp h).1,
        exprOps_of_noPtEqE b (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE a h1, exprOps_of_noPtEqE b h2, exprOps_of_noPtEqE c h3⟩

private theorem compOps_of_noPtEqC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t),
      noPtEqC c = true → CompOps (fun o => isPtEqOp o = false) c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOps_of_noPtEqE e
  | _, _, .bind c k => fun h =>
      ⟨compOps_of_noPtEqC c (Bool.and_eq_true_iff.mp h).1,
        compOps_of_noPtEqC k (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE b h1, compOps_of_noPtEqC c h2, compOps_of_noPtEqC d h3⟩
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => fun h =>
      ⟨exprOps_of_noPtEqE e (Bool.and_eq_true_iff.mp h).1,
        compOps_of_noPtEqC b (Bool.and_eq_true_iff.mp h).2⟩
  | _, _, .consumeFirstM _ l p mk => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE l h1, compOps_of_noPtEqC p h2, exprOps_of_noPtEqE mk h3⟩
  | _, _, .foldM _ l z f => fun h => by
      obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      exact ⟨exprOps_of_noPtEqE l h1, exprOps_of_noPtEqE z h2, compOps_of_noPtEqC f h3⟩

private theorem queriesIn_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_true c, queriesIn_true k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true b

private theorem queriesIn_noPtEq_liftC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ T')
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (stbl : SampQTbl I T')
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t)
    (hno : noPtEqC c = true) :
    QueriesIn
      (fun g : (withOpQ I Emb tbl stbl).Tag =>
        match g with
        | .inl ⟨o, _⟩ => isPtEqOp o = false
        | _ => True)
      (liftC I Emb tbl stbl c) :=
  queriesIn_liftC
    (U := fun g : (withOpQ I Emb tbl stbl).Tag =>
      match g with
      | .inl ⟨o, _⟩ => isPtEqOp o = false
      | _ => True)
    (fun _ _ => trivial) c
    (CompOps.mono
      (P := fun o => isPtEqOp o = false)
      (Q := fun o => ∀ (h : (tbl o).isSome = true),
        (match (Sum.inl ⟨o, h⟩ : (withOpQ I Emb tbl stbl).Tag) with
         | .inl ⟨o', _⟩ => isPtEqOp o' = false
         | _ => True))
      (fun _ h _ => h) c (compOps_of_noPtEqC c hno))
    (queriesIn_true c)

private theorem unqueryPtEqC_eq_self_of_queriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      QueriesIn (fun g => (ptEqTag? g).isNone = true) cm →
      unqueryPtEqC ptEqTag? cm = cm
  | _, _, .ret _ | _, _, .sample _ _ => fun _ => rfl
  | _, _, .query g _ => fun h => by
      dsimp only [unqueryPtEqC]
      cases hp : ptEqTag? g with
      | none => rfl
      | some _ => simp [QueriesIn, hp] at h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun ⟨h1, h2⟩ => by
        dsimp only [unqueryPtEqC]
        rw [unqueryPtEqC_eq_self_of_queriesIn ptEqTag? c h1,
          unqueryPtEqC_eq_self_of_queriesIn ptEqTag? k h2]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun h => by
        dsimp only [unqueryPtEqC]
        rw [unqueryPtEqC_eq_self_of_queriesIn ptEqTag? b h]

private theorem queriesIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T}
    {U : J.Tag → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp J) Γ t)
      (hno : LiftCompileSessPt.noSamp isSamplePt cm = true),
      QueriesIn (I := withAtomicSmp J) U cm →
      QueriesIn (I := withBaseSmp J) U (dropSamplePtC cm hno)
  | _, _, .ret _ => fun _ _ => trivial
  | _, _, .sample s _ => by
      rcases s with _ | _ | (_ | _ | _ | _) <;>
        exact fun hno _ => by first | exact Bool.noConfusion hno | exact trivial
  | _, _, .query _ _ => fun _ h => h
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      fun _ h => ⟨queriesIn_dropSamplePtC c _ h.1, queriesIn_dropSamplePtC k _ h.2⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
      fun _ h => queriesIn_dropSamplePtC b _ h

/-- **Zero-effort `noPtEqC` identity**: for ANY `c` with `noPtEqC c = true`, `unqueryPtEqC` on
`ctx.liftReC c` is the identity (`=`), so `ctx.OK P c Q B` transfers with zero rewriting! -/
theorem unqueryPtEqC_liftReC_of_noPtEqC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hRaw : ∀ h : (ctx.tbl oPtEq).isSome = true, ((ctx.tbl oPtEq).get h).raw = .bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp ctx.I₀) Γ t)
    (hno : noPtEqC c = true) :
    unqueryPtEqC (ctxPtEqTag? ctx hRaw) (ctx.liftReC c) = ctx.liftReC c := by
  apply unqueryPtEqC_eq_self_of_queriesIn
  refine (Computational.Proofs.WordRAM.Compile.ReSamp.queriesIn_reSampC ctx.f
    (fun g => (ctxPtEqTag? ctx hRaw g).isNone = true) _).mpr ?_
  apply queriesIn_dropSamplePtC
    (J := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl)
  refine Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn.mono ?_ _
    (queriesIn_noPtEq_liftC (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl c hno)
  rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h
  · exact rfl
  · exact rfl
  · cases o <;> first | exact Bool.noConfusion h | exact rfl
  · exact rfl
  · exact rfl
  · exact rfl

theorem unqueryPtEqC_liftReE_of_noPtEqE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hRaw : ∀ h : (ctx.tbl oPtEq).isSome = true, ((ctx.tbl oPtEq).get h).raw = .bool)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (hno : noPtEqE e = true) :
    unqueryPtEqC (ctxPtEqTag? ctx hRaw) (ctx.liftReE e) = ctx.liftReE e :=
  unqueryPtEqC_liftReC_of_noPtEqC ctx hRaw (.ret e) hno

private theorem dite_true_eq_local {α : Sort _} {b : Bool} (hb : b = true)
    (t : (b = true) → α) (f : ¬(b = true) → α) :
    (if h : b = true then t h else f h) = t hb := by
  subst hb; rfl

/-- `SessOK` for an inline `.ptEq` comparison `unqueryPtEqC … (ctx.liftReE (.op oPtEq ea))` when
`ea` has `noPtEqE ea = true` (`dynX ≤ Ba + 8192`). -/
theorem ok_unquery_ptEq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hSom : (ctx.tbl oPtEq).isSome = true)
    (hRaw : ((ctx.tbl oPtEq).get hSom).raw = .bool)
    (hPost : ∀ Γ', HEq (((ctx.tbl oPtEq).get hSom).postE Γ')
      (.var .zero :
        Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
          (.bool :: .prod PtT PtT :: Γ') .bool))
    (hWfPtEq : ∀ x, ctx.W.f oPtEq x ≤ 8000)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod PtT PtT))
    (hno : noPtEqE ea = true)
    {Ba : ℕ}
    (ha : ctx.OK P (.ret ea) (fun _ _ => True) Ba) :
    SessOK w (aEnc ℓ Pt) ctx.A ctx.W P
      (unqueryPtEqC (ctxPtEqTag? ctx (fun _ => hRaw)) (ctx.liftReE (.op oPtEq ea)))
      (fun _ _ => True)
      (Ba + 8192) := by
  let tag? := ctxPtEqTag? ctx (fun _ => hRaw)
  let J₀ := withOpQ (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl
  have hl : liftE (withAtomicSmp ctx.I₀) ctx.Emb ctx.tbl ctx.stbl (.op oPtEq ea) =
      .bind (liftE _ _ _ _ ea)
        (.bind (.query (I := J₀) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
          (.ret (((ctx.tbl oPtEq).get hSom).postE _))) := by
    dsimp only [liftE]
    exact dite_true_eq_local hSom _ _
  have hle : ctx.liftReE (.op oPtEq ea) =
      .bind (ctx.liftReE ea)
        (.bind (.query (I := ctx.J_rs) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
          (.ret (((ctx.tbl oPtEq).get hSom).postE _))) := by
    have hgen : ∀ (c₁ : Comp _ J₀ Γ .bool)
        (h₁ : LiftCompileSessPt.noSamp (J := J₀) isSamplePt c₁ = true),
        c₁ = .bind (liftE _ _ _ _ ea)
          (.bind (.query (I := J₀) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
            (.ret (((ctx.tbl oPtEq).get hSom).postE _))) →
        ∀ (h_ea : LiftCompileSessPt.noSamp (J := J₀) isSamplePt (liftE _ _ _ _ ea) = true),
          reSampC ctx.f (dropSamplePtC (J := J₀) c₁ h₁) =
            .bind (reSampC ctx.f (dropSamplePtC (J := J₀) (liftE _ _ _ _ ea) h_ea))
              (.bind (.query (I := ctx.J_rs) (Sum.inl ⟨oPtEq, hSom⟩) (.var .zero))
                (.ret (((ctx.tbl oPtEq).get hSom).postE _))) := by
      intro c₁ h₁ heq h_ea
      subst heq
      rfl
    exact hgen _ _ hl _
  rw [hle]
  dsimp only [unqueryPtEqC, tag?, ctxPtEqTag?]
  rw [unqueryPtEqC_liftReE_of_noPtEqE ctx (fun _ => hRaw) ea hno]
  have hFitOp : Fits w (80 * w) :=
    (by have := ctx.hw192; omega : 80 * w < 2 ^ 64).trans_le
      (Nat.pow_le_pow_right (by decide) ctx.hw64)
  have hio : ∀ v, Computational.Proofs.WordRAM.Compile.Interface.opFitsK * w *
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).ioW oPtEq v + 1) = 80 * w :=
    fun _ => by
      simp [Computational.Proofs.WordRAM.Compile.Interface.opFitsK, Ops.ioW, oPtEq,
        atomicSessionOps, ReductionDsl.atomicFig8Ops, ReductionDsl.atomicGroupOps, Ops.sum,
        _root_.ReductionDsl.AtomicGroupOp.dom, _root_.ReductionDsl.AtomicGroupOp.cod,
        PtT, Ty.io, atomicSig, _root_.ReductionDsl.AtomicSort.io]
      omega
  have hTail : ∀ {tc : Ty (atomicSig ℓ Pt)} (hc : tc = .bool)
      (post' : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (tc :: .prod PtT PtT :: Γ) .bool)
      (hp : HEq post'
        (.var .zero :
          Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
            (.bool :: .prod PtT PtT :: Γ) .bool)),
      SessOK w (aEnc ℓ Pt) ctx.A ctx.W (fun _ : Env (.prod PtT PtT :: Γ) => True)
        (.bind (mkPtEqRet ⟨rfl, hc⟩ (.var .zero)) (.ret post'))
        (fun _ _ => True)
        8000 := by
    intro tc hc post' hp
    cases hc
    cases eq_of_heq hp
    exact SessOK.bind (Qb := fun _ _ => True)
      (SessOK.ret (w := w) (enc := aEnc ℓ Pt) ctx.A ctx.W
        (P := fun _ : Env (.prod PtT PtT :: Γ) => True)
        (e := .op oPtEq (.var .zero))
        (Q := fun _ _ => True) (B := 8000)
        (fun ρ' _ _ => by
          cases ρ' with | cons v _ =>
            exact ⟨trivial, trivial, by rw [hio]; exact hFitOp⟩)
        (fun _ _ _ => trivial)
        (fun ρ' _ _ => by
          cases ρ' with | cons v _ =>
            change 0 + ctx.W.f oPtEq v ≤ 8000
            have hw := hWfPtEq v; omega))
      (SessOK.ret (w := w) (enc := aEnc ℓ Pt) ctx.A ctx.W
        (P := fun _ : Env (.bool :: .prod PtT PtT :: Γ) => True ∧ True)
        (e := .var .zero)
        (Q := fun _ _ => True) (B := 0)
        (fun _ _ _ => trivial)
        (fun _ _ _ => trivial)
        (fun _ _ _ => le_rfl))
  exact (SessOK.bind ha
    ((hTail hRaw (((ctx.tbl oPtEq).get hSom).postE Γ) (hPost Γ)).conseq (B' := 8000)
      (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem mkPtEqRet_renameM {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {td tc : Ty (atomicSig ℓ Pt)}
    (hp : PtEqTagWit td tc)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ td)
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (mkPtEqRet (J := J) hp e).renameM ξ = mkPtEqRet (J := J) hp (e.renameM ξ) := by
  rcases hp with ⟨rfl, rfl⟩; rfl

theorem unqueryPtEqC_renameM_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g))) :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t)
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      unqueryPtEqC ptEqTag? (cm.renameM ξ) = (unqueryPtEqC ptEqTag? cm).renameM ξ
  | _, _, _, .ret _, _ | _, _, _, .sample _ _, _ => rfl
  | _, _, _, .query g e, ξ => by
      dsimp only [Comp.renameM, unqueryPtEqC]
      cases ptEqTag? g with
      | none => rfl
      | some hp => exact (mkPtEqRet_renameM hp e ξ).symm
  | _, _, _, .bind c k, ξ | _, _, _, .ite _ c k, ξ | _, _, _, .caseOpt _ c k, ξ
  | _, _, _, .caseSum _ c k, ξ => by
      dsimp only [Comp.renameM, unqueryPtEqC]
      rw [unqueryPtEqC_renameM_eq ptEqTag? c, unqueryPtEqC_renameM_eq ptEqTag? k]
  | _, _, _, .iter _ _ b, ξ | _, _, _, .findM _ _ b, ξ | _, _, _, .anyM _ _ b, ξ
  | _, _, _, .mapM _ _ b, ξ | _, _, _, .consumeFirstM _ _ b _, ξ
  | _, _, _, .foldM _ _ _ b, ξ => by
      dsimp only [Comp.renameM, unqueryPtEqC]
      rw [unqueryPtEqC_renameM_eq ptEqTag? b]

/-- **Unified inline-`.ptEq` `SessOK` context (`Hop2LiftCtx`)**: wraps `SpkLiftCtx` with
`unqueryPtEqC` so every sub-computation of `hop2PrgRedK` and `hop2PrfRedK` (both `noPtEqC = true`
blocks and `.ptEq`-scanning blocks such as `findHonestWireIdxE`, `hop2LookupE`, `hop2DlArmC`,
`hop2IjArmC`, and `hop2StepTrackC`) is proved **once** uniformly across `coinOnlyIface` and
`extractPtPrfBaseIface`! -/
structure Hop2LiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) where
  base : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam
  hSomPtEq : (base.tbl oPtEq).isSome = true
  hRawPtEq : ((base.tbl oPtEq).get hSomPtEq).raw = .bool
  hPostPtEq : ∀ Γ', HEq (((base.tbl oPtEq).get hSomPtEq).postE Γ')
    (.var .zero :
      Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (.bool :: .prod PtT PtT :: Γ') .bool)
  hWfPtEq : ∀ x, base.W.f oPtEq x ≤ 8000

namespace Hop2LiftCtx

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (hctx : Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam)

/-- Tag classifier for `.ptEq` on `hctx.base.J_rs`. -/
@[expose] def ptEqTag? :
    (g : hctx.base.J_rs.Tag) → Option (PtEqTagWit (hctx.base.J_rs.dom g) (hctx.base.J_rs.cod g)) :=
  ctxPtEqTag? hctx.base (fun _ => hctx.hRawPtEq)

/-- Lift and inline `.ptEq` on a computation `c` (`unqueryPtEqC ∘ hctx.base.liftReC`). -/
@[expose] def liftUqC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) hctx.base.J_rs Γ t :=
  unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC c)

/-- Unified `SessOK` predicate on `hctx.liftUqC c`. -/
abbrev OK {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (P : Env Γ → Prop)
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t)
    (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop :=
  SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P (hctx.liftUqC c) Q B

/-- Lift ANY `hctx.base.OK P c Q B` with `noPtEqC c = true` to `hctx.OK P c Q B` (`0` extra cost). -/
theorem of_noPtEqC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hno : noPtEqC c = true) (h : hctx.base.OK P c Q B) :
    hctx.OK P c Q B := by
  dsimp only [OK, liftUqC, ptEqTag?]
  rw [unqueryPtEqC_liftReC_of_noPtEqC hctx.base (fun _ => hctx.hRawPtEq) c hno]
  exact h

/-- `SessOK` for `.ret (.op oPtEq ea)` when `noPtEqE ea = true` (`Ba + 8192`). -/
theorem ok_ptEq {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (ea : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.prod PtT PtT))
    (hno : noPtEqE ea = true) {Ba : ℕ}
    (ha : hctx.base.OK P (.ret ea) (fun _ _ => True) Ba) :
    hctx.OK P (.ret (.op oPtEq ea)) (fun _ _ => True) (Ba + 8192) :=
  ok_unquery_ptEq hctx.base hctx.hSomPtEq hctx.hRawPtEq hctx.hPostPtEq hctx.hWfPtEq ea hno ha

theorem ok_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ a}
    {k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀)
      (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    (hc : hctx.OK P c Qa Bc)
    (hk : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    hctx.OK P (.bind c k) Qb (Bc + Bk) :=
  SessOK.bind hc hk

theorem ok_ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (b : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (hno : noPtEqE b = true) (hpure : spkPureOnlyE b = true)
    {c d : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) b ρ ∧ exprWork hctx.base.W.f b ρ ≤ Bb)
    (hc : hctx.OK (fun ρ => P ρ ∧ b.eval ρ = true) c Q Bbody)
    (hd : hctx.OK (fun ρ => P ρ ∧ b.eval ρ = false) d Q Bbody) :
    hctx.OK P (.ite b c d) Q (Bb + Bbody) := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC (.ite b c d))) Q (Bb + Bbody)
  rw [hctx.base.liftReC_ite_of_qFree b c d (hctx.base.qFree_of_pure b hno hpure)]
  exact SessOK.ite hb hc hd

theorem ok_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.opt a))
    (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true)
    {n : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {s : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀)
      (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork hctx.base.W.f e ρ ≤ Be ∧
        ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : hctx.OK (fun ρ => P ρ ∧ e.eval ρ = none) n Q Bbody)
    (hs : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    hctx.OK P (.caseOpt e n s) Q (Be + Bbody) := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC (.caseOpt e n s))) Q (Be + Bbody)
  rw [hctx.base.liftReC_caseOpt_of_qFree e n s (hctx.base.qFree_of_pure e hno hpure)]
  exact SessOK.caseOpt he hn hs

theorem ok_caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (.sum a b))
    (hno : noPtEqE e = true) (hpure : spkPureOnlyE e = true)
    {l : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀)
      (a :: Γ) t}
    {r : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀)
      (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork hctx.base.W.f e ρ ≤ Be ∧
        (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : hctx.OK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    hctx.OK P (.caseSum e l r) Q (Be + Bbody) := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC (.caseSum e l r))) Q (Be + Bbody)
  rw [hctx.base.liftReC_caseSum_of_qFree e l r (hctx.base.qFree_of_pure e hno hpure)]
  exact SessOK.caseSum he hl hr

theorem ok_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : hctx.OK P cm Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧
        (∀ y, Q ρ y → Q' ρ' y)) :
    hctx.OK P' (cm.renameM ξ) Q' B := by
  change SessOK w (aEnc ℓ Pt) hctx.base.A hctx.base.W P'
    (unqueryPtEqC hctx.ptEqTag? (hctx.base.liftReC (cm.renameM ξ))) Q' B
  rw [hctx.base.liftReC_renameM cm ξ, unqueryPtEqC_renameM_eq hctx.ptEqTag? _ ξ]
  exact SessOK.renameM ξ h hpull

theorem ok_wk1Comp {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : a.denote → Prop} {P' : Env (a :: Γ) → Prop}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp hctx.base.I₀) [a] b)
    {Q : a.denote → b.denote → Prop} {Q' : Env (a :: Γ) → b.denote → Prop} {B : ℕ}
    (h : hctx.OK (fun ρ₀ => P (ρ₀.get .zero)) cm (fun ρ₀ y => Q (ρ₀.get .zero) y) B)
    (hP : ∀ ρ', P' ρ' → P (envHd ρ'))
    (hQ : ∀ ρ' y, P' ρ' → Q (envHd ρ') y → Q' ρ' y) :
    hctx.OK P'
      (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.wk1Comp (Γ := Γ) cm)
      Q' B := by
  rw [wk1Comp_eq_renameM]
  exact hctx.ok_renameM _ h fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hP (.cons x ρ) hp', ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | w; rfl; exact nomatch w),
      fun y hy => hQ (.cons x ρ) y hp' hy⟩

end Hop2LiftCtx

/-- Concrete `Hop2LiftCtx` for `coinOnlyIface ℓ Pt` (`hop2PrgRedK`). -/
@[expose] noncomputable def hop2CoinLiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam where
  base := spkCoinLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  hSomPtEq := rfl
  hRawPtEq := rfl
  hPostPtEq _ := HEq.rfl
  hWfPtEq _ := by change 1600 * 2 + 1600 * 0 ≤ 8000; decide

/-- Concrete `Hop2LiftCtx` for `extractPtPrfBaseIface ℓ Pt` (`hop2PrfRedK`). -/
@[expose] noncomputable def hop2PtPrfLiftCtx (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Hop2LiftCtx ℓ w Pt C K Dh encPt encT decT lam where
  base := spkPtPrfLiftCtx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
  hSomPtEq := rfl
  hRawPtEq := rfl
  hPostPtEq _ := HEq.rfl
  hWfPtEq _ := by change 1600 * 2 + 1600 * 0 ≤ 8000; decide

/-! ### `Hop2BaseRuntimeBounds` / `Hop2CoinRuntimeBounds`, `of_sessOK`, & `dynPatchInitOnlyRed` Transfer -/

/-- Runtime-bound bundle for `hop2PrfRedK` (`unqueryPtEqR ptEqTagBase?` under `hop2PtPrfDynKit`). -/
structure Hop2BaseRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) where
  Reach : rIn.denote → ℕ → R.σ.denote → Prop
  hio : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    HioD (hop2PtPrfDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
      (unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R)))
      (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      (Reach x) x q (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  smR : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R))
    ∀ v ∈ gsupp (reSampI _ f)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      (smRBits t v.1).length ≤ spkSessRespCap ℓ
  fitsInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R))).init (.cons x .nil)
  fitsStep : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R))).handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin : ∀ x k s b, k ≤ q → Reach x k s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R))).finish
      (.cons s (.cons b .nil))
  reachInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R))
    ∀ v ∈ gsupp (reSampI _ f)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_uq.init (.cons x .nil)),
      Reach x q v.2
  reachStep : ∀ x k s, k < q → Reach x (k + 1) s →
    ∀ t, (BitCodec.encode t).length ≤ n →
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) R))
      ∀ v ∈ gsupp (reSampI _ f)
          (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
          (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        Reach x k v.2

/-- Runtime-bound bundle for `hop2PrgRedK` (`unqueryPtEqR ptEqTagCoin?` under `hop2CoinDynKit`). -/
structure Hop2CoinRuntimeBounds {ℓ w : ℕ} (n q : ℕ) {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) where
  Reach : rIn.denote → ℕ → R.σ.denote → Prop
  hio : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    HioD (hop2CoinDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
      (unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)))
      (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n)
      (Reach x) x q (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  smR : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
    ∀ v ∈ gsupp (reSampI _ f)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
      (smRBits t v.1).length ≤ spkSessRespCap ℓ
  fitsInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).init (.cons x .nil)
  fitsStep : ∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).handle
      (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
  fitsFin : ∀ x k s b, k ≤ q → Reach x k s →
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    compFitsW (I := reSampI J f) w (aEnc ℓ Pt)
      (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
      (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).finish
      (.cons s (.cons b .nil))
  reachInit : ∀ x : rIn.denote,
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
    ∀ v ∈ gsupp (reSampI _ f)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (wireEval R_uq.init (.cons x .nil)),
      Reach x q v.2
  reachStep : ∀ x k s, k < q → Reach x (k + 1) s →
    ∀ t, (BitCodec.encode t).length ≤ n →
      let hw0 : 0 < w := pos_of_ramWordWindow hWin
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      let R_uq := unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
      ∀ v ∈ gsupp (reSampI _ f)
          (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
          (wireEval R_uq.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
        Reach x k v.2

/-- Assemble `Hop2BaseRuntimeBounds` directly from `SessOK` on `unqueryPtEqR`'s `init`, `handle`,
and `finish` (note `(hop2PtPrfDynKit …).W = (sessBasePtPrfTightDynKit …).W` definitionally!). -/
def hop2BaseRuntimeBounds_of_sessOK {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote,
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => ρ.get .zero = x)
        (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
          (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) R))).init
        (fun _ v => Reach x q v.2)
        (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
          (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) R))).handle
        (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2)
        (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (unqueryPtEqR (J := reSampI J f) ptEqTagBase?
          (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
            (extractPtPrfBaseIface ℓ Pt) R))).finish
        (fun _ _ => True)
        (spkSessXF ℓ q n)) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin R := by
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
    (extractPtPrfBaseIface ℓ Pt) w hw0
  have hOpsUq := redOps_unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
    (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps)
  have hBoolFit : ∀ b : Bool, ValFitsW w (aEnc ℓ Pt) .bool b := fun _ => trivial
  exact
    { Reach := Reach
      hio := fun x =>
        { sitesInit := sitesOK_of_compOps _ _ _ hOpsUq.1
          dynInit := (hInit x).dyn (.cons x .nil) rfl ⟨hInFit x, trivial⟩
          sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsUq.2.1
          dynStep := fun k t s hk ht hR =>
            (hStep x k t hk ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
              ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
          sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsUq.2.2
          dynFin := fun k s b hk hR =>
            (hFin x k b hk).dyn (.cons s (.cons b .nil)) ⟨hR, rfl⟩
              ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩ }
      smR := fun x k t s hk ht hR v hv =>
        ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).1
      fitsInit := fun x => (hInit x).fits (.cons x .nil) rfl ⟨hInFit x, trivial⟩
      fitsStep := fun x k t s hk ht hR =>
        (hStep x k t hk ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
      fitsFin := fun x k s b hk hR =>
        (hFin x k b hk).fits (.cons s (.cons b .nil)) ⟨hR, rfl⟩
          ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩
      reachInit := fun x v hv => (hInit x).post (.cons x .nil) rfl ⟨hInFit x, trivial⟩ v hv
      reachStep := fun x k s hk hR t ht v hv =>
        ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).2 }

/-- Assemble `Hop2CoinRuntimeBounds` directly from `SessOK` on `unqueryPtEqR`'s `init`, `handle`,
and `finish` (note `(hop2CoinDynKit …).W = (sessCoinBaseTightDynKit …).W` definitionally!). -/
def hop2CoinRuntimeBounds_of_sessOK {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w) {rIn : Ty (atomicSig ℓ Pt)}
    (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (hQFit : ∀ t : (SessG ℓ).Domain, (BitCodec.encode t).length ≤ n →
      ValFitsW w (aEnc ℓ Pt) (e2eSessionCodec ℓ Pt).Q ((e2eSessionCodec ℓ Pt).qenc t))
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (Reach : rIn.denote → ℕ → R.σ.denote → Prop)
    (hReachFit : ∀ x k s, k ≤ q → Reach x k s → ValFitsW w (aEnc ℓ Pt) R.σ s)
    (hInit : ∀ x : rIn.denote,
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => ρ.get .zero = x)
        (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
          (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).init
        (fun _ v => Reach x q v.2)
        (spkSessXI ℓ q n))
    (hStep : ∀ x k t, k < q → (BitCodec.encode t).length ≤ n →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x (k + 1) (ρ.get .zero) ∧
          ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
          (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).handle
        (fun _ v => (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach x k v.2)
        (spkSessXS ℓ q n))
    (hFin : ∀ x k b, k ≤ q →
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun ρ => Reach x k (ρ.get .zero) ∧ ρ.get (.succ .zero) = b)
        (unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
          (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))).finish
        (fun _ _ => True)
        (spkSessXF ℓ q n)) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin R := by
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  have hOpsUq := redOps_unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
    (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps)
  have hBoolFit : ∀ b : Bool, ValFitsW w (aEnc ℓ Pt) .bool b := fun _ => trivial
  exact
    { Reach := Reach
      hio := fun x =>
        { sitesInit := sitesOK_of_compOps _ _ _ hOpsUq.1
          dynInit := (hInit x).dyn (.cons x .nil) rfl ⟨hInFit x, trivial⟩
          sitesStep := fun _ _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsUq.2.1
          dynStep := fun k t s hk ht hR =>
            (hStep x k t hk ht).dyn (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
              ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
          sitesFin := fun _ _ _ _ _ => sitesOK_of_compOps _ _ _ hOpsUq.2.2
          dynFin := fun k s b hk hR =>
            (hFin x k b hk).dyn (.cons s (.cons b .nil)) ⟨hR, rfl⟩
              ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩ }
      smR := fun x k t s hk ht hR v hv =>
        ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).1
      fitsInit := fun x => (hInit x).fits (.cons x .nil) rfl ⟨hInFit x, trivial⟩
      fitsStep := fun x k t s hk ht hR =>
        (hStep x k t hk ht).fits (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩
      fitsFin := fun x k s b hk hR =>
        (hFin x k b hk).fits (.cons s (.cons b .nil)) ⟨hR, rfl⟩
          ⟨hReachFit x k s hk hR, hBoolFit b, trivial⟩
      reachInit := fun x v hv => (hInit x).post (.cons x .nil) rfl ⟨hInFit x, trivial⟩ v hv
      reachStep := fun x k s hk hR t ht v hv =>
        ((hStep x k t hk ht).post (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))
          ⟨hR, rfl⟩ ⟨hReachFit x (k + 1) s hk hR, hQFit t ht, trivial⟩ v hv).2 }

private theorem unqueryPtEqC_lift_of_noPtEqC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι₀ ι' : Type} {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'}
    (I₀ : Iface (atomicSig ℓ Pt) T₀) (Emb : TEmbed T₀ (unifSpec + T'))
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (unifSpec + T'))
    (stbl : SampQTbl (withAtomicSmp I₀) (unifSpec + T'))
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (ptEqTag? : (g : (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).Tag) →
      Option (PtEqTagWit ((reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).dom g)
        ((reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).cod g)))
    (hTag : ∀ g : (withOpQ (withAtomicSmp I₀) Emb tbl stbl).Tag,
      (match g with | .inl ⟨o, _⟩ => isPtEqOp o = false | _ => True) → (ptEqTag? g).isNone = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I₀) Γ t)
    (hnoPt : noPtEqC c = true)
    (hnoSamp : LiftCompileSessPt.noSamp isSamplePt (liftC (withAtomicSmp I₀) Emb tbl stbl c) = true) :
    unqueryPtEqC (J := reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f) ptEqTag?
      (reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) (liftC (withAtomicSmp I₀) Emb tbl stbl c) hnoSamp)) =
      reSampC f (dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) (liftC (withAtomicSmp I₀) Emb tbl stbl c) hnoSamp) :=
  unqueryPtEqC_eq_self_of_queriesIn ptEqTag? _
    ((Computational.Proofs.WordRAM.Compile.ReSamp.queriesIn_reSampC f (fun g => (ptEqTag? g).isNone = true) _).mpr
      (queriesIn_dropSamplePtC (J := withOpQ (withAtomicSmp I₀) Emb tbl stbl) _ hnoSamp
        (Computational.Proofs.WordRAM.Compile.CompCompileOn.QueriesIn.mono
          (I := withOpQ (withAtomicSmp I₀) Emb tbl stbl)
          (fun g hg => hTag g (by cases g with | inl a => exact hg | inr _ => trivial)) _
          (queriesIn_noPtEq_liftC (withAtomicSmp I₀) Emb tbl stbl c hnoPt))))

private theorem hop2_dynPatchInitOnly_core {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι' : Type} {T' : OracleSpec ι'} {J : Iface (atomicSig ℓ Pt) (unifSpec + T')}
    {A : AnsPred J} {E : ExtCode (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)}
    {EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J}
    (K_dyn : DynKit (I := J) w RAMMacros.none (aEnc ℓ Pt) A E EC)
    (W_base : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J) (hW_eq : K_dyn.W = W_base)
    (hPe_eq : ∀ {Γ t}, (K_dyn.Pe (Γ := Γ) (t := t)) = fun e _ => ExprOps hop2PostOpPred e)
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R_dyn : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J (SessG ℓ) (e2eSessionCodec ℓ Pt)
      (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy rIn) .unit .bool .bool)
    (hOpsDynUq : RedOps hop2PostOpPred R_dyn)
    (R_id : IdentityKey → IdentityKey → CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R_dyn.σ)
    (hHdl : ∀ idA idB, HEq (R_id idA idB).handle R_dyn.handle)
    (hFin : ∀ idA idB, HEq (R_id idA idB).finish R_dyn.finish)
    (Reach_id : ∀ (idA idB : IdentityKey), rIn.denote → ℕ → (R_id idA idB).σ.denote → Prop)
    (hHio_id : ∀ idA idB x, HioD K_dyn (R_id idA idB) (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n) (Reach_id idA idB x) x q (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n))
    (hSmR_id : ∀ idA idB x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach_id idA idB x (k + 1) s →
      ∀ v ∈ gsupp J A (wireEval (R_id idA idB).handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), (smRBits t v.1).length ≤ spkSessRespCap ℓ)
    (hFitsS_id : ∀ idA idB x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach_id idA idB x (k + 1) s →
      compFitsW w (aEnc ℓ Pt) A (R_id idA idB).handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)))
    (hFitsF_id : ∀ idA idB x k s b, k ≤ q → Reach_id idA idB x k s →
      compFitsW w (aEnc ℓ Pt) A (R_id idA idB).finish (.cons s (.cons b .nil)))
    (hReachS_id : ∀ idA idB x k s, k < q → Reach_id idA idB x (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n →
      ∀ v ∈ gsupp J A (wireEval (R_id idA idB).handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), Reach_id idA idB x k v.2)
    (hDynInitOK : SessOK (I := J) w (aEnc ℓ Pt) A W_base (fun _ => True) R_dyn.init
      (fun ρ v => Reach_id (ρ.get .zero).1.1 (ρ.get .zero).1.2 (ρ.get .zero).2 q ((hσ (ρ.get .zero).1.1 (ρ.get .zero).1.2).symm ▸ v.2))
      (spkSessXI ℓ q n)) :
    let Reach := fun (p : (Computational.Proofs.WordRAM.Session.DynIdBase.dynInTy rIn).denote) k (s : R_dyn.σ.denote) =>
      Reach_id p.1.1 p.1.2 p.2 k ((hσ p.1.1 p.1.2).symm ▸ s)
    (∀ x, HioD K_dyn R_dyn (fun t : (SessG ℓ).Domain => (BitCodec.encode t).length ≤ n) (Reach x) x q (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)) ∧
    (∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
      ∀ v ∈ gsupp J A (wireEval R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), (smRBits t v.1).length ≤ spkSessRespCap ℓ) ∧
    (∀ x, compFitsW w (aEnc ℓ Pt) A R_dyn.init (.cons x .nil)) ∧
    (∀ x k t s, k < q → (BitCodec.encode t).length ≤ n → Reach x (k + 1) s →
      compFitsW w (aEnc ℓ Pt) A R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) ∧
    (∀ x k s b, k ≤ q → Reach x k s →
      compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) ∧
    (∀ x v, v ∈ gsupp J A (wireEval R_dyn.init (.cons x .nil)) → Reach x q v.2) ∧
    (∀ x k s, k < q → Reach x (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n →
      ∀ v ∈ gsupp J A (wireEval R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), Reach x k v.2) := by
  have hw9 : 9 ≤ w := by have := hWin.1; omega
  have hStepFin : ∀ idA idB x,
      let Reach₁ := fun k (s : R_dyn.σ.denote) => Reach_id idA idB x k ((hσ idA idB).symm ▸ s)
      (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → Reach₁ (k + 1) s →
        dynX A K_dyn.W R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n ∧
        compFitsW w (aEnc ℓ Pt) A R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
        ∀ v ∈ gsupp J A (wireEval R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
          (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ Reach₁ k v.2) ∧
      (∀ k s b, k ≤ q → Reach₁ k s →
        dynX A K_dyn.W R_dyn.finish (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n ∧
        compFitsW w (aEnc ℓ Pt) A R_dyn.finish (.cons s (.cons b .nil))) := by
    intro idA idB x
    have hTrans : ∀ {σ1 σd : Ty (atomicSig ℓ Pt)}
        (hd1 : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J [σ1, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ1))
        (fn1 : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J [σ1, .bool] .bool)
        (hdd : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J [σd, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σd))
        (fnd : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J [σd, .bool] .bool)
        (hσ' : σ1 = σd) (hH : HEq hd1 hdd) (hF : HEq fn1 fnd)
        (ReachId : ℕ → σ1.denote → Prop),
        (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → ReachId (k + 1) s →
          dynX A K_dyn.W hd1 (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n) →
        (∀ k s b, k ≤ q → ReachId k s →
          dynX A K_dyn.W fn1 (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n) →
        (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → ReachId (k + 1) s →
          ∀ v ∈ gsupp J A (wireEval hd1 (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), (smRBits t v.1).length ≤ spkSessRespCap ℓ) →
        (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → ReachId (k + 1) s →
          compFitsW w (aEnc ℓ Pt) A hd1 (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))) →
        (∀ k s b, k ≤ q → ReachId k s →
          compFitsW w (aEnc ℓ Pt) A fn1 (.cons s (.cons b .nil))) →
        (∀ k s, k < q → ReachId (k + 1) s → ∀ t, (BitCodec.encode t).length ≤ n →
          ∀ v ∈ gsupp J A (wireEval hd1 (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))), ReachId k v.2) →
        (∀ k t s, k < q → (BitCodec.encode t).length ≤ n → ReachId (k + 1) (hσ'.symm ▸ s) →
          dynX A K_dyn.W hdd (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ≤ spkSessXS ℓ q n ∧
          compFitsW w (aEnc ℓ Pt) A hdd (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) ∧
          ∀ v ∈ gsupp J A (wireEval hdd (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil))),
            (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ ReachId k (hσ'.symm ▸ v.2)) ∧
        (∀ k s b, k ≤ q → ReachId k (hσ'.symm ▸ s) →
          dynX A K_dyn.W fnd (.cons s (.cons b .nil)) ≤ spkSessXF ℓ q n ∧
          compFitsW w (aEnc ℓ Pt) A fnd (.cons s (.cons b .nil))) := by
      rintro _ _ _ _ _ _ rfl hH hF _ hds hdf hsm hfs hff hrs
      cases hH; cases hF
      exact ⟨fun k t s hk ht hR => ⟨hds k t s hk ht hR, hfs k t s hk ht hR, fun v hv => ⟨hsm k t s hk ht hR v hv, hrs k s hk hR t ht v hv⟩⟩,
        fun k s b hk hR => ⟨hdf k s b hk hR, hff k s b hk hR⟩⟩
    exact hTrans _ _ _ _ (hσ idA idB) (hHdl idA idB) (hFin idA idB) (Reach_id idA idB x)
      (hHio_id idA idB x).dynStep (hHio_id idA idB x).dynFin
      (hSmR_id idA idB x) (hFitsS_id idA idB x) (hFitsF_id idA idB x) (hReachS_id idA idB x)
  refine ⟨fun ⟨⟨idA, idB⟩, x⟩ =>
      { sitesInit := by
          have h := sitesOK_of_compOps (A := A) (P := hop2PostOpPred) R_dyn.init (.cons ((idA, idB), x) .nil) hOpsDynUq.1
          simpa only [SitesOK, hPe_eq] using h
        dynInit := by rw [hW_eq]; exact hDynInitOK.dyn (.cons ((idA, idB), x) .nil) trivial ⟨⟨valFitsW_idsT hw9 idA idB, hInFit x⟩, trivial⟩
        sitesStep := fun _ t s _ _ _ => by
          have h := sitesOK_of_compOps (A := A) (P := hop2PostOpPred) R_dyn.handle (.cons s (.cons ((e2eSessionCodec ℓ Pt).qenc t) .nil)) hOpsDynUq.2.1
          simpa only [SitesOK, hPe_eq] using h
        dynStep := fun k t s hk ht hR => ((hStepFin idA idB x).1 k t s hk ht hR).1
        sitesFin := fun _ s b _ _ => by
          have h := sitesOK_of_compOps (A := A) (P := hop2PostOpPred) R_dyn.finish (.cons s (.cons b .nil)) hOpsDynUq.2.2
          simpa only [SitesOK, hPe_eq] using h
        dynFin := fun k s b hk hR => ((hStepFin idA idB x).2 k s b hk hR).1 },
    fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR v hv => (((hStepFin idA idB x).1 k t s hk ht hR).2.2 v hv).1,
    fun ⟨⟨idA, idB⟩, x⟩ => hDynInitOK.fits (.cons ((idA, idB), x) .nil) trivial ⟨⟨valFitsW_idsT hw9 idA idB, hInFit x⟩, trivial⟩,
    fun ⟨⟨idA, idB⟩, x⟩ k t s hk ht hR => ((hStepFin idA idB x).1 k t s hk ht hR).2.1,
    fun ⟨⟨idA, idB⟩, x⟩ k s b hk hR => ((hStepFin idA idB x).2 k s b hk hR).2,
    fun ⟨⟨idA, idB⟩, x⟩ v hv => hDynInitOK.post (.cons ((idA, idB), x) .nil) trivial ⟨⟨valFitsW_idsT hw9 idA idB, hInFit x⟩, trivial⟩ v hv,
    fun ⟨⟨idA, idB⟩, x⟩ k s hk hR t ht v hv => (((hStepFin idA idB x).1 k t s hk ht hR).2.2 v hv).2⟩

private theorem heq_map_of_eq_rec {α : Type} {P Q : α → Type} (F : ∀ a, P a → Q a)
    {a b : α} (h : a = b) {x : P a} {y : P b} (hxy : h ▸ x = y) : HEq (F a x) (F b y) := by
  subst h; subst hxy; exact HEq.rfl

/-- Transfer `Hop2BaseRuntimeBounds` across `DynIdsCompile.dynPatchInitOnlyRed` given `SessOK` on
`(dynPatchInitOnlyRed …).init` (when `noPtEqC = true`), reusing `hop2_dynPatchInitOnly_core` on
`handle` and `finish`. -/
noncomputable def hop2BaseRuntimeBounds_dynPatchInitOnlyRed {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (hNoPtDynInit : noPtEqC
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init = true)
    (R_id : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hRun : ∀ idA idB, Hop2BaseRuntimeBounds n q hLaw hPt768 hWin (R_id idA idB))
    (hDynInitOK :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)
      let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) w hw0
      let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun _ => True)
        (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
          (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀))).init
        (fun ρ v =>
          (hRun (ρ.get .zero).1.1 (ρ.get .zero).1.2).Reach (ρ.get .zero).2 q
            ((hσ (ρ.get .zero).1.1 (ρ.get .zero).1.2).symm ▸ v.2))
        (spkSessXI ℓ q n)) :
    Hop2BaseRuntimeBounds n q hLaw hPt768 hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) w hw0
  have hOpsDyn := redOps_dynPatchInitOnlyRed L (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀
  have hUqI : (unqueryPtEqR (J := reSampI _ f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀)))).init = _ :=
    unqueryPtEqC_lift_of_noPtEqC (extractPtPrfBaseIface ℓ Pt) _ _ _ f ptEqTagBase?
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h <;> first | (cases o <;> first | exact Bool.noConfusion h | rfl) | rfl)
      _ hNoPtDynInit (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) _)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hop2_dynPatchInitOnly_core n q hWin
    (hop2PtPrfDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
    (sessBasePtPrfTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
    (hop2PtPrfDynKit_W_eq ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1) rfl
    hInFit
    (unqueryPtEqR (J := reSampI _ f) ptEqTagBase? (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) (dynPatchInitOnlyRed L R₀))))
    (redOps_unqueryPtEqR (J := reSampI _ f) ptEqTagBase? (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOpsDyn))
    (fun idA idB => unqueryPtEqR (J := reSampI _ f) ptEqTagBase? (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) (R_id idA idB))))
    hσ
    (fun idA idB => heq_map_of_eq_rec
      (P := fun σ => Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
      (fun _ c => unqueryPtEqC (J := reSampI _ f) ptEqTagBase?
        (reSampC f (dropSamplePtC (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) c)
          (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) c))))
      (hσ idA idB) (hHdl idA idB))
    (fun idA idB => heq_map_of_eq_rec
      (P := fun σ => Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) [σ, .bool] .bool)
      (fun _ c => unqueryPtEqC (J := reSampI _ f) ptEqTagBase?
        (reSampC f (dropSamplePtC (liftC (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
          (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)) c)
          (noSamplePt_sessPt_liftC (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) c))))
      (hσ idA idB) (hFin idA idB))
    (fun idA idB => (hRun idA idB).Reach)
    (fun idA idB x => (hRun idA idB).hio x) (fun idA idB => (hRun idA idB).smR)
    (fun idA idB => (hRun idA idB).fitsStep) (fun idA idB => (hRun idA idB).fitsFin)
    (fun idA idB => (hRun idA idB).reachStep) (by rwa [hUqI])
  exact ⟨_, h1, h2, h3, h4, h5, h6, h7⟩

/-- Transfer `Hop2CoinRuntimeBounds` across `DynIdsCompile.dynPatchInitOnlyRed` given `SessOK` on
`(dynPatchInitOnlyRed …).init` (when `noPtEqC = true`), reusing `hop2_dynPatchInitOnly_core` on
`handle` and `finish`. -/
noncomputable def hop2CoinRuntimeBounds_dynPatchInitOnlyRed {ℓ w : ℕ} (n q : ℕ) {Pt : Type}
    [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} (hInFit : ∀ x : rIn.denote, ValFitsW w (aEnc ℓ Pt) rIn x)
    (R₀ : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps₀ : RedOps (fun o => sessOkOpB o = true) R₀)
    (hNoPtDynInit : noPtEqC
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀).init = true)
    (R_id : IdentityKey → IdentityKey →
      CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt)
        rIn .unit .bool .bool)
    (hσ : ∀ idA idB, (R_id idA idB).σ = R₀.σ)
    (hHdl : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).handle = R₀.handle)
    (hFin : ∀ idA idB, hσ idA idB ▸ (R_id idA idB).finish = R₀.finish)
    (hRun : ∀ idA idB, Hop2CoinRuntimeBounds n q hLaw hPt768 hWin (R_id idA idB))
    (hDynInitOK :
      let hw0 := pos_of_ramWordWindow hWin
      let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
      let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
      let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
      SessOK (I := reSampI J f) w (aEnc ℓ Pt)
        (sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam)
        (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
        (fun _ => True)
        (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam
          (dynPatchInitOnlyRed L R₀))).init
        (fun ρ v =>
          (hRun (ρ.get .zero).1.1 (ρ.get .zero).1.2).Reach (ρ.get .zero).2 q
            ((hσ (ρ.get .zero).1.1 (ρ.get .zero).1.2).symm ▸ v.2))
        (spkSessXI ℓ q n)) :
    Hop2CoinRuntimeBounds n q hLaw hPt768 hWin
      (dynPatchInitOnlyRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R₀) := by
  let L := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  have hOpsDyn := redOps_dynPatchInitOnlyRed L (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨rfl, trivial⟩) hOps₀
  have hUqI : (unqueryPtEqR (J := reSampI _ f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam (dynPatchInitOnlyRed L R₀)))).init = _ :=
    unqueryPtEqC_lift_of_noPtEqC (coinOnlyIface ℓ Pt) _ _ _ f ptEqTagCoin?
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) h <;> first | (cases o <;> first | exact Bool.noConfusion h | rfl) | rfl)
      _ hNoPtDynInit (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam _)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hop2_dynPatchInitOnly_core n q hWin
    (hop2CoinDynKit ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1)
    (sessCoinBaseTightDynKit ℓ Pt hLaw C K Dh encPt encT decT lam hWin.1).W
    (hop2CoinDynKit_W_eq ℓ Pt hLaw hPt768 C K Dh encPt encT decT lam hWin.1) rfl
    hInFit
    (unqueryPtEqR (J := reSampI _ f) ptEqTagCoin? (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam (dynPatchInitOnlyRed L R₀))))
    (redOps_unqueryPtEqR (J := reSampI _ f) ptEqTagCoin? (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOpsDyn))
    (fun idA idB => unqueryPtEqR (J := reSampI _ f) ptEqTagCoin? (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam (R_id idA idB))))
    hσ
    (fun idA idB => heq_map_of_eq_rec
      (P := fun σ => Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) [σ, (e2eSessionCodec ℓ Pt).Q] (.prod (e2eSessionCodec ℓ Pt).R σ))
      (fun _ c => unqueryPtEqC (J := reSampI _ f) ptEqTagCoin?
        (reSampC f (dropSamplePtC (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
          (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c))))
      (hσ idA idB) (hHdl idA idB))
    (fun idA idB => heq_map_of_eq_rec
      (P := fun σ => Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) [σ, .bool] .bool)
      (fun _ c => unqueryPtEqC (J := reSampI _ f) ptEqTagCoin?
        (reSampC f (dropSamplePtC (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
          (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) c)
          (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam c))))
      (hσ idA idB) (hFin idA idB))
    (fun idA idB => (hRun idA idB).Reach)
    (fun idA idB x => (hRun idA idB).hio x) (fun idA idB => (hRun idA idB).smR)
    (fun idA idB => (hRun idA idB).fitsStep) (fun idA idB => (hRun idA idB).fitsFin)
    (fun idA idB => (hRun idA idB).reachStep) (by rwa [hUqI])
  exact ⟨_, h1, h2, h3, h4, h5, h6, h7⟩

end Hop2DynKitAndLiftCtx

/-! ## §4. `NatCodecHolesRB`, Linear Non-`ptEq` `PrgEq`/`AdvEq`, `descBits < 2 ^ 48`, `ChainHaltsWithinWhere`, & `BoundHoles` -/

section Hop2SimAndBounds

/-- Per-input `NatCodecHolesRB` for `unqueryPtEqR ptEqTagBase?` under `hop2ExtCode`. -/
theorem hop2Base_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dIn : rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : Hop2BaseRuntimeBounds n q hLaw hPt768 hWin R)
    (x : rIn.denote) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt)
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    letI := BR.domCodec
    letI := BR.pairCodec
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
      concreteCompMapCfmCode
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let A : AnsPred (reSampI J f) := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let Q_in : (SessG ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ n
    let R_uq := unqueryPtEqR (J := reSampI J f) ptEqTagBase?
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R))
    let ws := ((advWire ℓ Pt (PtPrfG Pt) (gameOf (SessG ℓ)) dIn ()).withBridge
      (wireBridgeT (reSampI J f)))
    NatCodecHolesRB 35 w RAMMacros.none (aEnc ℓ Pt) A Q_in E (reSampEC f EC₀) R_uq cc
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
      (spkSessDelta ℓ q n) ws (hRun.Reach x) x q := by
  intro hw0 J f BR E EC₀ cc A Q_in R_uq ws
  let _ : BitCodec (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote) := BR.domCodec
  let _ : BitCodec (Σ q' : (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote), (wireSpec (reSampI J f)).Range q') := BR.pairCodec
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) := fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) (SpkSessOKLib.spkSess_width_fits hℓ hW)
  have hPostLe : PostLe (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) := fun o h => by
    have hp : (((sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) o).get h).post.cost ≤ 1 := by
      rw [← postC_get h]; exact postC_sessTbl_le_one ℓ Pt _ C K Dh encPt encT decT lam o
    have hc := atomicSessionOps_cost_pos (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) o; omega
  have hCost : ∀ {Γ' τ'} (c : Comp _ _ Γ' τ'), (unqueryPtEqC (J := reSampI J f) ptEqTagBase? (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ c)))).cost ≤ 60 * c.cost := fun c => by
    have h1 := (cost_unqueryPtEqC_bounds (J := reSampI J f) ptEqTagBase? ptEqTagBase?_qCost
      (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt))
        (liftC _ _ _ _ c) (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ c)))).2
    have h2 : (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessPt_liftC _ _ _ _ _ _ _ _ _ c))).cost ≤ 20 * c.cost := by
      rw [cost_reSampC]; exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos hPostLe c)
    omega
  obtain ⟨hXI, hXS, hXF⟩ := (hRun.hio x).holesX (spkSessHB n) (spkSessDelta ℓ q n)
  exact SpkSessOKLib.mkSpkSessNatCodecHolesRB hPtFixed hWin hW hℓ hrIn A E (reSampEC f EC₀) R_uq ws
    (hRun.Reach x) x rfl rfl (fun _ => rfl) (fun _ => rfl)
    (nativeWire_decodeOut lawfulBitCodec_bool false) (hop2ExtCode_extOKOn_false (by decide))
    (hop2PtPrf_tight_redGenOK1 hLaw hPtEq hWin.1 hWin.2 hCapFit R hOps) hXI hXS hXF
    ((hop2PtPrf_compReq_le hWin.1 R.init).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hop2PtPrf_compReq_le hWin.1 R.handle).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hop2PtPrf_compReq_le hWin.1 R.finish).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hCost R.init).trans (Nat.mul_le_mul_left 60 hcInit))
    ((hCost R.handle).trans (Nat.mul_le_mul_left 60 hcStep))
    ((hCost R.finish).trans (Nat.mul_le_mul_left 60 hcFin))
    (hRun.smR x) (hRun.fitsInit x) (hRun.fitsStep x) (hRun.fitsFin x) (hRun.reachInit x) (hRun.reachStep x)

/-- Per-input `NatCodecHolesRB` for `unqueryPtEqR ptEqTagCoin?` under `hop2ExtCode`. -/
theorem hop2Coin_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dIn : rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hRun : Hop2CoinRuntimeBounds n q hLaw hPt768 hWin R)
    (x : rIn.denote) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    letI := BR.domCodec
    letI := BR.pairCodec
    let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
    let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (preReSampAtomicSampCode rfl w hw0)
      (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0)
      concreteCompMapCfmCode
    let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
    let A : AnsPred (reSampI J f) := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
    let Q_in : (SessG ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ n
    let R_uq := unqueryPtEqR (J := reSampI J f) ptEqTagCoin?
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R))
    let ws := ((coinWire ℓ Pt (gameOf (SessG ℓ)) dIn ()).withBridge
      (wireBridgeT (reSampI J f)))
    NatCodecHolesRB 35 w RAMMacros.none (aEnc ℓ Pt) A Q_in E (reSampEC f EC₀) R_uq cc
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
      (spkSessDelta ℓ q n) ws (hRun.Reach x) x q := by
  intro hw0 J f BR E EC₀ cc A Q_in R_uq ws
  let _ : BitCodec (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote) := BR.domCodec
  let _ : BitCodec (Σ q' : (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote), (wireSpec (reSampI J f)).Range q') := BR.pairCodec
  obtain ⟨_, hPtEq⟩ := ptBitsOf_spec hPtFixed
  have hCapFit : Fits w (64 * ℓ + 2 ^ 26) := fits_mono (by unfold Hmax spkSessHB spkSessDelta spkSessTS spkSessRespCap; omega) (SpkSessOKLib.spkSess_width_fits hℓ hW)
  have hCost : ∀ {Γ' τ'} (c : Comp _ _ Γ' τ'), (unqueryPtEqC (J := reSampI J f) ptEqTagCoin? (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ c)))).cost ≤ 60 * c.cost := fun c => by
    have h1 := (cost_unqueryPtEqC_bounds (J := reSampI J f) ptEqTagCoin? ptEqTagCoin?_qCost
      (reSampC f (dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
        (liftC _ _ _ _ c) (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ c)))).2
    have h2 : (reSampC f (dropSamplePtC (liftC _ _ _ _ c) (noSamplePt_sessCoinPt_liftC _ _ _ _ _ _ _ c))).cost ≤ 20 * c.cost := by
      rw [cost_reSampC]; exact (dropSamplePtC_cost _ _).le.trans (liftC_cost_le atomicSessionOps_cost_pos (postLe_sessTblC ℓ Pt C K Dh encPt encT decT lam) c)
    omega
  obtain ⟨hXI, hXS, hXF⟩ := (hRun.hio x).holesX (spkSessHB n) (spkSessDelta ℓ q n)
  exact SpkSessOKLib.mkSpkSessNatCodecHolesRB hPtFixed hWin hW hℓ hrIn A E (reSampEC f EC₀) R_uq ws
    (hRun.Reach x) x rfl rfl (fun _ => rfl) (fun _ => rfl)
    (nativeWire_decodeOut lawfulBitCodec_bool false) (hop2ExtCode_extOKOn_false (by decide))
    (hop2Coin_tight_redGenOK1 hLaw hPtEq hWin.1 hWin.2 hCapFit R hOps) hXI hXS hXF
    ((hop2Coin_compReq_le hWin.1 R.init).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hop2Coin_compReq_le hWin.1 R.handle).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hop2Coin_compReq_le hWin.1 R.finish).trans (Nat.mul_le_mul_left 1024 (by dsimp only [CostedReduction.size] at hSize; omega)))
    ((hCost R.init).trans (Nat.mul_le_mul_left 60 hcInit))
    ((hCost R.handle).trans (Nat.mul_le_mul_left 60 hcStep))
    ((hCost R.finish).trans (Nat.mul_le_mul_left 60 hcFin))
    (hRun.smR x) (hRun.fitsInit x) (hRun.fitsStep x) (hRun.fitsFin x) (hRun.reachInit x) (hRun.reachStep x)

/-! ### `simulateQ` equality across `unqueryPtEqR` & non-`ptEq` `wOpSamp` query bounds -/

private theorem simulateQ_iterM_hop2 {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂ : Type → Type)) {α : Type} (f : α → OracleComp S₁ α) :
    ∀ (n : ℕ) (a : α),
      simulateQ qi (ReductionDsl.iterM f n a) =
        ReductionDsl.iterM (fun x => simulateQ qi (f x)) n a
  | 0, a => by simp [ReductionDsl.iterM]
  | n + 1, a => by
    simp only [ReductionDsl.iterM, simulateQ_bind]
    exact bind_congr (simulateQ_iterM_hop2 qi f n)

private theorem simulateQ_findML_hop2 {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂ : Type → Type)) {α : Type} (p : α → OracleComp S₁ Bool) :
    ∀ l : List α,
      simulateQ qi (ReductionDsl.findML p l) = ReductionDsl.findML (fun x => simulateQ qi (p x)) l
  | [] => by simp [ReductionDsl.findML]
  | x :: xs => by
    simp only [ReductionDsl.findML, simulateQ_bind]
    refine bind_congr fun b => ?_
    cases b <;> simp [simulateQ_findML_hop2 qi p xs]

private theorem simulateQ_anyML_hop2 {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂ : Type → Type)) {α : Type} (p : α → OracleComp S₁ Bool) :
    ∀ l : List α,
      simulateQ qi (ReductionDsl.anyML p l) = ReductionDsl.anyML (fun x => simulateQ qi (p x)) l
  | [] => by simp [ReductionDsl.anyML]
  | x :: xs => by
    simp only [ReductionDsl.anyML, simulateQ_bind]
    refine bind_congr fun b => ?_
    cases b <;> simp [simulateQ_anyML_hop2 qi p xs]

private theorem simulateQ_mapML_hop2 {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂ : Type → Type)) {α β : Type} (f : α → OracleComp S₁ β) :
    ∀ l : List α,
      simulateQ qi (ReductionDsl.mapML f l) = ReductionDsl.mapML (fun x => simulateQ qi (f x)) l
  | [] => by simp [ReductionDsl.mapML]
  | x :: xs => by
    simp only [ReductionDsl.mapML, simulateQ_bind, simulateQ_mapML_hop2 qi f xs]
    exact bind_congr fun _ => bind_congr fun _ => simulateQ_pure _ _

private theorem simulateQ_consumeFirstML_hop2 {ι₁ ι₂ : Type}
    {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂ : Type → Type)) {α : Type}
    (p : α → OracleComp S₁ Bool) (mk : α → α) :
    ∀ l : List α,
      simulateQ qi (ReductionDsl.consumeFirstML p mk l) =
        ReductionDsl.consumeFirstML (fun x => simulateQ qi (p x)) mk l
  | [] => by simp [ReductionDsl.consumeFirstML]
  | x :: xs => by
    simp only [ReductionDsl.consumeFirstML, simulateQ_bind]
    refine bind_congr fun b => ?_
    cases b with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_consumeFirstML_hop2 qi p mk xs]
      exact bind_congr fun _ => simulateQ_pure _ _

private theorem simulateQ_foldML_hop2 {ι₁ ι₂ : Type} {S₁ : OracleSpec ι₁} {S₂ : OracleSpec ι₂}
    (qi : QueryImpl S₁ (OracleComp S₂ : Type → Type)) {α β : Type}
    (f : α → β → OracleComp S₁ β) :
    ∀ (l : List α) (b : β),
      simulateQ qi (ReductionDsl.foldML f b l) =
        ReductionDsl.foldML (fun x acc => simulateQ qi (f x acc)) b l
  | [], b => by simp [ReductionDsl.foldML]
  | x :: xs, b => by
    simp only [ReductionDsl.foldML, simulateQ_bind]
    exact bind_congr (simulateQ_foldML_hop2 qi f xs)

private theorem simulateQ_eval_unqueryPtEqC {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' : Type} {T : OracleSpec ι} {spec' : OracleSpec ι'} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (sim : QueryImpl T (OracleComp spec' : Type → Type))
    (hSimPt : ∀ g hp, ptEqTag? g = some hp →
      ∀ (x : (J.dom g).denote),
        simulateQ sim (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _)) =
          pure (hp.cod_eq.symm ▸ decide ((hp.dom_eq ▸ x).1 = (hp.dom_eq ▸ x).2))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t) (ρ : Env Γ),
      simulateQ sim ((unqueryPtEqC ptEqTag? cm).eval ρ) = simulateQ sim (cm.eval ρ)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g e, ρ => by
    dsimp only [unqueryPtEqC]; cases h : ptEqTag? g with
    | none => rfl
    | some hp =>
      change simulateQ sim ((mkPtEqRet hp e).eval ρ) = simulateQ sim (J.dec g (e.eval ρ) <$> (liftM (T.query (J.enc g (e.eval ρ))) : OracleComp T _))
      rw [eval_mkPtEqRet hp e ρ, simulateQ_pure, hSimPt g hp h (e.eval ρ)]
  | _, _, .bind c k, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]; rw [simulateQ_bind, simulateQ_bind, simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt c ρ]
    exact bind_congr fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]; split <;> exact simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt _ ρ
  | _, _, .caseOpt b c d, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]; cases b.eval ρ <;> exact simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt _ _
  | _, _, .caseSum b c d, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]; cases b.eval ρ <;> exact simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt _ _
  | _, _, .iter n e body, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_iterM_hop2, simulateQ_iterM_hop2, show (fun a => simulateQ sim ((unqueryPtEqC ptEqTag? body).eval (.cons a ρ))) = fun a => simulateQ sim (body.eval (.cons a ρ)) from funext fun a => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt body (.cons a ρ)]
  | _, _, .findM K l p, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_findML_hop2, simulateQ_findML_hop2, show (fun x => simulateQ sim ((unqueryPtEqC ptEqTag? p).eval (.cons x ρ))) = fun x => simulateQ sim (p.eval (.cons x ρ)) from funext fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt p (.cons x ρ)]
  | _, _, .anyM K l p, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_anyML_hop2, simulateQ_anyML_hop2, show (fun x => simulateQ sim ((unqueryPtEqC ptEqTag? p).eval (.cons x ρ))) = fun x => simulateQ sim (p.eval (.cons x ρ)) from funext fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt p (.cons x ρ)]
  | _, _, .mapM K l f, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_mapML_hop2, simulateQ_mapML_hop2, show (fun x => simulateQ sim ((unqueryPtEqC ptEqTag? f).eval (.cons x ρ))) = fun x => simulateQ sim (f.eval (.cons x ρ)) from funext fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt f (.cons x ρ)]
  | _, _, .consumeFirstM K l p mk, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_consumeFirstML_hop2, simulateQ_consumeFirstML_hop2, show (fun x => simulateQ sim ((unqueryPtEqC ptEqTag? p).eval (.cons x ρ))) = fun x => simulateQ sim (p.eval (.cons x ρ)) from funext fun x => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt p (.cons x ρ)]
  | _, _, .foldM K l z f, ρ => by
    dsimp only [unqueryPtEqC, Comp.eval]
    rw [simulateQ_foldML_hop2, simulateQ_foldML_hop2, show (fun x acc => simulateQ sim ((unqueryPtEqC ptEqTag? f).eval (.cons x (.cons acc ρ)))) = fun x acc => simulateQ sim (f.eval (.cons x (.cons acc ρ))) from funext fun x => funext fun acc => simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt f (.cons x (.cons acc ρ))]

private theorem simulateQ_eval_unqueryPtEqR {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' κ : Type} {T : OracleSpec ι} {spec' : OracleSpec ι'} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (sim : QueryImpl T (OracleComp spec' : Type → Type))
    (hSimPt : ∀ g hp, ptEqTag? g = some hp →
      ∀ (x : (J.dom g).denote),
        simulateQ sim (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _)) =
          pure (hp.cod_eq.symm ▸ decide ((hp.dom_eq ▸ x).1 = (hp.dom_eq ▸ x).2)))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    simulateQ sim ((unqueryPtEqR ptEqTag? R).eval Adv x) = simulateQ sim (R.eval Adv x) := by
  have hStep : ∀ {α : Type} (oa : OracleComp (unifSpec + G) α) (s : R.σ.denote),
      simulateQ sim ((simulateQ (unqueryPtEqR ptEqTag? R).impl oa).run s) =
        simulateQ sim ((simulateQ R.impl oa).run s) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _; rfl
    | query_bind q mx ih =>
      intro s
      rw [run_simulateQ_stateT_query_bind (unqueryPtEqR ptEqTag? R).impl q mx s,
        run_simulateQ_stateT_query_bind R.impl q mx s,
        simulateQ_bind, simulateQ_bind]
      rcases q with u | t
      · have hinl : simulateQ sim (((unqueryPtEqR ptEqTag? R).impl (.inl u)).run s) =
            simulateQ sim ((R.impl (.inl u)).run s) := rfl
        rw [hinl]
        exact bind_congr fun p => ih p.1 p.2
      · dsimp only [CostedReduction.impl, ReductionDsl.handlerImpl, unqueryPtEqR, StateT.run_mk]
        rw [simulateQ_bind, simulateQ_bind,
          simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt R.handle]
        simp only [bind_assoc, pure_bind, simulateQ_pure]
        exact bind_congr fun p => ih (Cd.rdec t p.1) p.2
  dsimp only [CostedReduction.eval]
  rw [simulateQ_bind, simulateQ_bind]
  have hI0 : simulateQ sim (((unqueryPtEqR ptEqTag? R).init).eval (.cons x .nil)) =
      simulateQ sim (R.init.eval (.cons x .nil)) :=
    simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt R.init (.cons x .nil)
  rw [hI0]
  refine bind_congr fun p => ?_
  rw [simulateQ_bind, simulateQ_bind, hStep (Adv p.1) p.2]
  exact bind_congr fun q' =>
    simulateQ_eval_unqueryPtEqC ptEqTag? sim hSimPt R.finish (.cons q'.2 (.cons q'.1 .nil))

/-- Non-`ptEq` `wOpSamp` weight: `0` on `.inl ⟨.inl (.inl (.inr .ptEq)), _⟩` and `1` on every
other tabled op or `.sample (.base .pt)`! -/
@[expose] def wOpSampNonPtEq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T')
    (tbl : OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T')
    (stbl : SampQTbl I T') :
    (withOpQ I Emb tbl stbl).Tag → ℕ
  | .inl ⟨.inl (.inl (.inr .ptEq)), _⟩ => 0
  | .inl _ => 1
  | .inr (.inl _) => 1
  | .inr (.inr _) => 0

private theorem comp_queryBound_of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {U : J.Tag → Prop} (P : ι → Prop) [DecidablePred P] (wTag : J.Tag → ℕ)
    (hw : ∀ g x, U g → P (J.enc g x) → 1 ≤ wTag g)
    (hU : ∀ u, (J.fwdU u).IsQueryBoundP P 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t),
      QueriesIn U c → ∀ ρ : Env Γ, (c.eval ρ).IsQueryBoundP P (c.queries wTag (fun _ => 0))
  | _, _, .ret _, _ => fun ρ => by simp [Comp.eval]
  | _, _, .sample _ _, _ => fun _ =>
      (ReductionDsl.liftP_queryBound P hU _).mono (Nat.zero_le _)
  | _, _, .query g e, hg => fun ρ => by
      simp only [Comp.eval, Comp.queries, isQueryBoundP_map_iff, isQueryBoundP_query_iff]
      intro h; have := hw g _ hg h; omega
  | _, _, .bind c k, h => fun ρ =>
      isQueryBoundP_bind (comp_queryBound_of_queriesIn P wTag hw hU c h.1 ρ)
        (fun x _ => comp_queryBound_of_queriesIn P wTag hw hU k h.2 (.cons x ρ))
  | _, _, .ite _ c d, h => fun ρ => by
      dsimp only [Comp.eval, Comp.queries]
      split
      · exact (comp_queryBound_of_queriesIn P wTag hw hU c h.1 ρ).mono (le_max_left _ _)
      · exact (comp_queryBound_of_queriesIn P wTag hw hU d h.2 ρ).mono (le_max_right _ _)
  | _, _, .caseOpt _ c d, h => fun ρ => by
      dsimp only [Comp.eval, Comp.queries]
      split
      · exact (comp_queryBound_of_queriesIn P wTag hw hU c h.1 ρ).mono (le_max_left _ _)
      · exact (comp_queryBound_of_queriesIn P wTag hw hU d h.2 _).mono (le_max_right _ _)
  | _, _, .caseSum _ c d, h => fun ρ => by
      dsimp only [Comp.eval, Comp.queries]
      split
      · exact (comp_queryBound_of_queriesIn P wTag hw hU c h.1 _).mono (le_max_left _ _)
      · exact (comp_queryBound_of_queriesIn P wTag hw hU d h.2 _).mono (le_max_right _ _)
  | _, _, .iter n _ b, hb => fun ρ =>
      ReductionDsl.iterM_queryBound _ _
        (fun a => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons a ρ)) n _
  | _, _, .findM K _ b, hb => fun ρ =>
      (ReductionDsl.findML_queryBound _
        (fun x => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x ρ)) _).mono
        (ReductionDsl.take_mul_le _ K _)
  | _, _, .anyM K _ b, hb => fun ρ =>
      (ReductionDsl.anyML_queryBound _
        (fun x => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x ρ)) _).mono
        (ReductionDsl.take_mul_le _ K _)
  | _, _, .mapM K _ b, hb => fun ρ =>
      (ReductionDsl.mapML_queryBound _
        (fun x => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x ρ)) _).mono
        (ReductionDsl.take_mul_le _ K _)
  | _, _, .consumeFirstM K _ b _, hb => fun ρ =>
      (ReductionDsl.consumeFirstML_queryBound _ _
        (fun x => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x ρ)) _).mono
        (ReductionDsl.take_mul_le _ K _)
  | _, _, .foldM K _ _ b, hb => fun ρ =>
      (ReductionDsl.foldML_queryBound _
        (fun x acc => comp_queryBound_of_queriesIn P wTag hw hU b hb (.cons x (.cons acc ρ))) _
        _).mono (ReductionDsl.take_mul_le _ K _)

private theorem red_queryBound_of_queriesIn {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {U : J.Tag → Prop}
    (R : CostedReduction O J G Cd rIn aIn aOut out)
    (hQIn : QueriesIn U R.init ∧ QueriesIn U R.handle ∧ QueriesIn U R.finish)
    (P : ι → Prop) [DecidablePred P] (wTag : J.Tag → ℕ)
    (hw : ∀ g x, U g → P (J.enc g x) → 1 ≤ wTag g)
    (hU : ∀ u, (J.fwdU u).IsQueryBoundP P 0)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (qF : ℕ)
    (hA : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := G)) qF) (x : rIn.denote) :
    (R.eval Adv x).IsQueryBoundP P (R.totalQueries wTag (fun _ => 0) qF) := by
  have hstep : ∀ t s, ((R.impl t).run s).IsQueryBoundP P
      (if isGameQuery t then R.handle.queries wTag (fun _ => 0) else 0) := by
    rintro (n | t) s
    · have := isQueryBoundP_bind (n := 0) (m := 0) (hU n)
        (fun a _ => isQueryBoundP_pure (spec := T) P (a, s) 0)
      simpa [CostedReduction.impl, ReductionDsl.handlerImpl, isGameQuery] using this
    · have := isQueryBoundP_bind
        (comp_queryBound_of_queriesIn P wTag hw hU R.handle hQIn.2.1
          (.cons s (.cons (Cd.qenc t) .nil)))
        (fun p _ => isQueryBoundP_pure (spec := T) P (Cd.rdec t p.1, p.2) 0)
      simpa [CostedReduction.impl, ReductionDsl.handlerImpl, isGameQuery] using this
  dsimp only [CostedReduction.eval, CostedReduction.totalQueries]
  exact (isQueryBoundP_bind
    (comp_queryBound_of_queriesIn P wTag hw hU R.init hQIn.1 (.cons x .nil))
    (fun p _ => isQueryBoundP_bind
      (ReductionDsl.simulateQ_run_StateT_of_step_le hstep (hA p.1) p.2)
      (fun q' _ => comp_queryBound_of_queriesIn P wTag hw hU R.finish hQIn.2.2
        (.cons q'.2 (.cons q'.1 .nil))))).mono
    (by omega)

private theorem unqueryPtEqC_queries_eq_of_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (wTag : J.Tag → ℕ) (hZ : ∀ g hp, ptEqTag? g = some hp → wTag g = 0) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Γ t),
      (unqueryPtEqC ptEqTag? cm).queries wTag (fun _ => 0) = cm.queries wTag (fun _ => 0)
  | _, _, .ret _ | _, _, .sample _ _ => rfl
  | _, _, .query g e => by
      dsimp only [unqueryPtEqC]
      cases h : ptEqTag? g with
      | none => rfl
      | some hp =>
        rw [queries_mkPtEqRet wTag (fun _ => 0) hp e]
        exact (hZ g hp h).symm
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      dsimp only [unqueryPtEqC, Comp.queries]
      rw [unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ c,
        unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ k]
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      dsimp only [unqueryPtEqC, Comp.queries]
      rw [unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ b]

private theorem fst_run_simulateQ_cntSim_hop2 {ι ι' : Type} {spec : OracleSpec ι}
    {spec' : OracleSpec ι'} (ps : ι → Bool) (sim : QueryImpl spec (OracleComp spec')) {α : Type}
    (Y : OracleComp spec α) (s : ℕ) :
    Prod.fst <$> (simulateQ (cntSim ps sim) Y).run s = simulateQ sim Y := by
  induction Y using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t k ih =>
    rw [run_simulateQ_cntSim_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun u => ih u _

private theorem totalQueries_zero_hop2 {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (qF : ℕ) :
    R.totalQueries (fun _ => 0) (fun _ => 0) qF ≤ 0 := by
  have hc0 : ∀ {Γ t} (c : Comp O J Γ t), c.queries (fun _ => 0) (fun _ => 0) = 0 := by
    intro _ _ c; induction c <;> simp [Comp.queries, *]
  simp [CostedReduction.totalQueries, hc0]

private theorem answersInSInvQ_cntSim_hop2 {S : Sig} {ι ι' : Type} {T : OracleSpec ι}
    {spec' : OracleSpec ι'} {J : Iface S T} (ps : ι → Bool)
    (impl : QueryImpl T (OracleComp spec'))
    (Q : ∀ g : J.Tag, (J.dom g).denote → Prop) (A : AnsPred J)
    (himpl : ∀ g x, Q g x → ∀ u ∈ support (impl (J.enc g x)), A g x (J.dec g x u)) :
    AnswersInSInvQ (cntSim ps impl ∘ₛ wireBridge J) Q (fun _ => 0) A (fun _ _ => True) := by
  refine ⟨fun _ _ _ _ _ _ => trivial, fun _ g x s _ hqx _ p hp => ⟨?_, trivial⟩⟩
  change p ∈ support ((simulateQ (cntSim ps impl)
    (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) at hp
  have hp1 : p.1 ∈ support (Prod.fst <$> (simulateQ (cntSim ps impl)
      (J.dec g x <$> (liftM (T.query (J.enc g x)) : OracleComp T _))).run s) := by
    rw [support_map]; exact ⟨p, hp, rfl⟩
  rw [fst_run_simulateQ_cntSim_hop2, simulateQ_map, simulateQ_spec_query, support_map] at hp1
  obtain ⟨u, hu, hup⟩ := hp1
  exact hup ▸ himpl g x hqx u hu

private theorem deqS_simAdv_hop2 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (P : SessPrimArgs ℓ Pt)
    {coin : QueryImpl unifSpec (OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)))}
    (hcoin : ∀ n, coin n = ramLiftCoins (sessPrimSpec ℓ Pt + W) n)
    {α : Type} {U V : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α}
    (hUV : DEqS coin U V) :
    AdvEq (simulateQ (P.simAdv W) U) (simulateQ (P.simAdv W) V) := by
  intro σ impl hc s
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine hUV σ (impl ∘ₛ P.simAdv W) (fun n s' => ?_) s
  rw [hcoin n, QueryImpl.simulateQ_compose]
  simpa [SessPrimArgs.simAdv, ramLiftCoins, advCoin] using hc n s'

private theorem hop2_uq_queryBound {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)}
    (ptEqTag? : (g : J.Tag) → Option (PtEqTagWit (J.dom g) (J.cod g)))
    (R_rs : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (cls : ι → Bool) (wTag : J.Tag → ℕ)
    (hw : ∀ g' x', (ptEqTag? g').isNone = true → cls (J.enc g' x') = true → 1 ≤ wTag g')
    (hU : ∀ u, (J.fwdU u).IsQueryBoundP (fun i => cls i = true) 0)
    (hZ : ∀ g hp, ptEqTag? g = some hp → wTag g = 0)
    (Adv : Unit → OracleComp (unifSpec + SessG ℓ) Bool)
    (hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := SessG ℓ)) q)
    (x : rIn.denote) {bound : ℕ} (hb : R_rs.totalQueries wTag (fun _ => 0) q ≤ bound) :
    IsQueryBoundP ((unqueryPtEqR ptEqTag? R_rs).eval Adv x) (fun i => cls i = true) bound := by
  have hqb := red_queryBound_of_queriesIn (unqueryPtEqR ptEqTag? R_rs)
    ⟨queriesIn_unqueryPtEqC ptEqTag? R_rs.init, queriesIn_unqueryPtEqC ptEqTag? R_rs.handle, queriesIn_unqueryPtEqC ptEqTag? R_rs.finish⟩
    (fun i => cls i = true) wTag hw hU Adv q hA_game x
  refine hqb.mono (le_trans ?_ hb)
  dsimp only [unqueryPtEqR, CostedReduction.totalQueries]
  rw [unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ, unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ, unqueryPtEqC_queries_eq_of_zero ptEqTag? wTag hZ]

/-- **Inline-`.ptEq` `AdvEq` simulation theorem (`compileHop2Prf_runAdv`)**:
compiles `R` via `mkHop2PtPrfParamsTight` (zero `.ptEq` `RAMInstr.query` instructions) and bounds
primitive-oracle calls by `wOpSampNonPtEq` (`0` weight on `.ptEq`, linear in `q`)! -/
theorem compileHop2Prf_runAdv {ℓ w n qep q qOut c : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dIn : rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hqOut : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ qOut)
    (hwOp : (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) R).totalQueries
      (wOpSampNonPtEq (withAtomicSmp (extractPtPrfBaseIface ℓ Pt))
        (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt))
        (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (PtPrfG Pt) (extractPtPrfBaseIface ℓ Pt)))
      (fun _ => 0) q ≤ c)
    (hRun : Hop2BaseRuntimeBounds n q hLaw
      (by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans (by omega))
      hWin R)
    (x : rIn.denote) (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    AdvEq
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
        (PtPrfG Pt) (gameOf (SessG ℓ)) dIn () w q qOut c
        (compileSessBaseAdv (extractPtPrfBaseWireBij ℓ Pt) w
          (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
            n q R) R)
        (fun _ => X) x)
      (R.eval (fun _ => X) x) := by
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw128 : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hPt512' : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans hk512
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt512' p).trans (by decide)
  let I := extractPtPrfBaseIface ℓ Pt
  let hI := extractPtPrfBaseWireBij ℓ Pt
  have hIU := extractPtPrfBase_fwdU ℓ Pt
  let J := sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam I
  let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam I w hw0
  let J_rs := reSampI J f
  let bij_rs := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam I w hw0 hI
  let _ : BitCodec (Σ g : J_rs.Tag, (J_rs.dom g).denote) := bij_rs.domCodec
  let _ : BitCodec (Σ q' : (Σ g : J_rs.Tag, (J_rs.dom g).denote), (wireSpec J_rs).Range q') := bij_rs.pairCodec
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0) (sessBasePtPrfQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let A : AnsPred J_rs := sessBasePtPrfAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let Q_in : (SessG ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ n
  let R_base := liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam I R
  let R_rs := reSampR f R_base
  let R_uq := unqueryPtEqR (J := J_rs) ptEqTagBase? R_rs
  let rc_uq := nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  let T_ram := compileRedB 35 w E (reSampEC f EC₀) R_uq rc_uq
  have hT_eq : compileSessBaseAdv hI w (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R = T_ram :=
    compileSessBaseAdv_hop2_eq hw0 R
  have hNat := hop2Base_natCodecHolesRB hLaw hPtFixed hPt768 hWin hW hℓ dIn hrIn R hOps hSize hcInit hcStep hcFin hRun x
  have hRB := hNat.toRB (by decide) hw128
  let Adv : Unit → OracleComp (unifSpec + SessG ℓ) Bool := fun _ => X
  have hQA : ∀ a, IsQueryBoundP (Adv a) (fun q' => q'.isRight = true) q := fun _ => sessClass_queryBound X hX
  have hGA : ∀ a, AllGameQueries Q_in (Adv a) := fun _ => sessClass_allGameQueries X hX
  have hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := SessG ℓ)) q := fun a =>
    (hQA a).of_imp fun q' hq' => by rcases q' with _ | _ <;> simp [isGameQuery] at hq' ⊢
  let wt := advWire ℓ Pt (PtPrfG Pt) (gameOf (SessG ℓ)) dIn ()
  have hXwire : T_ram.eval w RAMMacros.none wt Adv x q = T_ram.eval w RAMMacros.none (wt.withBridge (wireBridgeT J_rs)) Adv x q :=
    compileJ_eval_wire R_uq rc_uq (ofBij bij_rs) wt
      (ofBij_bridge bij_rs (unifBridge (sessPrimSpec ℓ Pt + PtPrfG Pt))
        (fun u => by show _ = simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).impl (I.fwdU u); rw [hIU u]; simp [unifBridge, TEmbed.impl, TEmbed.mid])
        (fun _ => rfl)) Adv x q
  have himpl : ∀ g' x', (fun _ _ => True) g' x' → ∀ u ∈ support (P.simAdv (PtPrfG Pt) (J_rs.enc g' x')), A g' x' (J_rs.dec g' x' u) :=
    fun g' x' _ u hu => sessBasePtPrf_himpl_tight hPt512' C K Dh encPt encT decT lam g' x' u hu
  have hcnt : ∀ i : Fin 2, (simulateQ (cntSim (advCls ℓ Pt _ i) (P.simAdv (PtPrfG Pt))) (T_ram.eval w RAMMacros.none wt Adv x q)).run 0 =
      (simulateQ (cntSim (advCls ℓ Pt _ i) (P.simAdv (PtPrfG Pt))) (R_uq.eval Adv x)).run 0 := fun i => by
    rw [hXwire, compileRedB_eval_eqR_stateful_q R_uq rc_uq _ _ (hRun.Reach x) x q 0 (fun _ _ => True) (fun _ => 0) (fun _ => 0)
      hRB (by decide) hw128 (wireBridgeT_toQueryImpl J_rs) (compQFit_true A _ _) (fun _ _ _ _ _ _ => compQFit_true A _ _)
      (fun _ _ _ _ _ => compQFit_true A _ _) (totalQueries_zero_hop2 R_uq q) Adv hQA hGA (cntSim (advCls ℓ Pt _ i) (P.simAdv (PtPrfG Pt)))
      (fun _ _ => True) (answersInSInvQ_cntSim_hop2 (J := J_rs) _ (P.simAdv (PtPrfG Pt)) (fun _ _ => True) A himpl) 0 trivial]
  have hsim : simulateQ (P.simAdv (PtPrfG Pt)) (T_ram.eval w RAMMacros.none wt Adv x q) = simulateQ (P.simAdv (PtPrfG Pt)) (R_uq.eval Adv x) := by
    have hfst := congrArg (Prod.fst <$> ·) (hcnt 1)
    rwa [fst_run_simulateQ_cntSim_hop2, fst_run_simulateQ_cntSim_hop2] at hfst
  have hqb0 : IsQueryBoundP (R_uq.eval Adv x) (fun i => advCls ℓ Pt _ 0 i = true) qOut := by
    let wTag0 := wBaseQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PtPrfG Pt) I) (fun _ => 1)
    exact hop2_uq_queryBound (J := J_rs) ptEqTagBase? R_rs (advCls ℓ Pt _ 0) wTag0
      (by rintro (⟨(((p₀ | ⟨⟩ | o) | o) | (⟨⟩ | (_ | _))) | o, h₀⟩ | (⟨_ | _ | (_ | _ | _ | _), hs₀⟩ | g₀)) x' _ hcls <;> first | exact Bool.noConfusion h₀ | exact Bool.noConfusion hs₀ | exact Bool.noConfusion hcls | exact le_rfl)
      (fun u => by change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).impl (I.fwdU u)).IsQueryBoundP _ 0; rw [hIU u]; simp [TEmbed.impl, TEmbed.mid, advCls])
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;> first | (cases hg; done) | (cases o <;> (cases hg <;> rfl)))
      Adv hA_game x
      ((totalQueries_reSampR f R_base wTag0 (fun _ => 0) q).trans_le ((liftSessBaseRed_totalQueries wTag0 R q).trans_le ((liftRed_totalQueries_wBaseQ_eq _ _ _ _ (fun _ => 1) R q).trans_le hqOut)))
  have hqb1 : IsQueryBoundP (R_uq.eval Adv x) (fun i => advCls ℓ Pt _ 1 i = true) c := by
    let wTag1 := wOpSampNonPtEq (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)) (sessTblL ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam) (ptStbl ℓ Pt (PtPrfG Pt) I)
    exact hop2_uq_queryBound (J := J_rs) ptEqTagBase? R_rs (advCls ℓ Pt _ 1) wTag1
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | (s₀ | g₀)) x' hnone hcls <;> try exact le_rfl
          · cases o <;> first | exact Bool.noConfusion hnone | exact le_rfl
          · change advCls ℓ Pt _ 1 ((TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).emb (I.enc g₀ x')) = true at hcls
            cases henc : I.enc g₀ x' <;> simp [TEmbed.mid, henc, advCls] at hcls)
      (fun u => by change (simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).impl (I.fwdU u)).IsQueryBoundP _ 0; rw [hIU u]; simp [TEmbed.impl, TEmbed.mid, advCls])
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;> first | (cases hg; done) | (cases o <;> (cases hg <;> rfl)))
      Adv hA_game x ((totalQueries_reSampR f R_base wTag1 (fun _ => 0) q).trans_le hwOp)
  have : ∀ t, Nonempty ((unifSpec + PtPrfG Pt).Range t) := by rintro (n' | t'); exact ⟨⟨0, Nat.succ_pos n'⟩⟩; exact ⟨default⟩
  have hrun : runAdv P (PtPrfG Pt) (gameOf (SessG ℓ)) dIn () w q qOut c
      (compileSessBaseAdv hI w (mkHop2PtPrfParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) Adv x =
      simulateQ (P.simAdv (PtPrfG Pt)) (R_uq.eval Adv x) := by
    rw [hT_eq]; unfold runAdv
    rw [simulateQ_capQ_eq_of_simBound (advCls ℓ Pt _) _ (P.simAdv (PtPrfG Pt)) _ ![qOut, c]
      (Fin.forall_fin_two.2 ⟨fun z hz => by rw [hcnt 0] at hz; exact simBound_of_isQueryBoundP _ hqb0 z hz,
        fun z hz => by rw [hcnt 1] at hz; exact simBound_of_isQueryBoundP _ hqb1 z hz⟩), hsim]
  rw [hrun, simulateQ_eval_unqueryPtEqR (J := J_rs) ptEqTagBase? (P.simAdv (PtPrfG Pt)) (by
    rintro (⟨(((p | _) | o) | _) | _, hsom⟩ | _) hp hg x' <;> try (cases hg; done)
    cases o <;> try (cases hg; done)
    cases Option.some.inj hg
    change simulateQ (P.simAdv (PtPrfG Pt)) (J_rs.dec (.inl ⟨oPtEq, hsom⟩) x' <$> (liftM ((unifSpec + (sessPrimSpec ℓ Pt + PtPrfG Pt)).query (J_rs.enc (.inl ⟨oPtEq, hsom⟩) x')) : OracleComp _ _)) = pure (decide (x'.1 = x'.2))
    rw [simulateQ_map, simulateQ_spec_query]; exact (ansOK_sessPt_simAdv P (PtPrfG Pt) I hIU).op oPtEq hsom x') R_rs Adv x]
  refine (deqS_simAdv_hop2 P (fun n' => by change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) (PtPrfG Pt)).impl (I.fwdU n') = _; rw [hIU n']; simp [TEmbed.impl, TEmbed.mid, ramLiftCoins])
    (eval_reSampR f (atomicSampR_deq w hw0) R_base Adv x)).trans (AdvEq.of_eq ?_)
  rw [liftSessBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessPt_simAdv P (PtPrfG Pt) I hIU)]

/-- **Inline-`.ptEq` `PrgEq` (`=ᵈ`) simulation theorem (`compileHop2Prg_runCoin`)**:
compiles `R` via `mkHop2CoinParamsTight` (zero `.ptEq` `RAMInstr.query` instructions) and bounds
primitive-oracle calls by `wOpSampNonPtEq` (`0` weight on `.ptEq`, linear in `q`)! -/
theorem compileHop2Prg_runCoin {ℓ w n qep q c : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dInOf : rIn.denote → rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hwOp : (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ c)
    (hRun : Hop2CoinRuntimeBounds n q hLaw
      (by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans (by omega))
      hWin R)
    (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    PrgEq
      (fun rc : rIn.denote =>
        runCoin (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
          (gameOf (SessG ℓ)) (dInOf rc) () w q c
          (compileSessCoinBase w
            (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
              n q R) R)
          (fun _ => X) rc)
      (fun rc => R.eval (fun _ => X) rc) := by
  intro x
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw128 : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hPt512' : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans hk512
  have hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768 := fun p => (hPt512' p).trans (by decide)
  let J := sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam
  let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
  let J_rs := reSampI J f
  let bij_rs := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
  let _ : BitCodec (Σ g : J_rs.Tag, (J_rs.dom g).denote) := bij_rs.domCodec
  let _ : BitCodec (Σ q' : (Σ g : J_rs.Tag, (J_rs.dom g).denote), (wireSpec J_rs).Range q') := bij_rs.pairCodec
  let E := hop2ExtCode (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w
  let EC₀ := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0) (sessCoinBaseQueryCodeTight ℓ Pt C K Dh encPt encT decT lam w hw0) concreteCompMapCfmCode
  let cc := sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ)
  let A : AnsPred J_rs := sessCoinBaseAnsPredTight ℓ Pt C K Dh encPt encT decT lam
  let Q_in : (SessG ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ n
  let R_base := liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R
  let R_rs := reSampR f R_base
  let R_uq := unqueryPtEqR (J := J_rs) ptEqTagCoin? R_rs
  let rc_uq := nativeRC E (reSampEC f EC₀) R_uq cc spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n)
  let T_ram := compileRedB 35 w E (reSampEC f EC₀) R_uq rc_uq
  have hT_eq : compileSessCoinBase w (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R = T_ram :=
    compileSessCoinBase_hop2_eq hw0 R
  have hNat := hop2Coin_natCodecHolesRB hLaw hPtFixed hPt768 hWin hW hℓ (dInOf x) hrIn R hOps hSize hcInit hcStep hcFin hRun x
  have hRB := hNat.toRB (by decide) hw128
  let Adv : Unit → OracleComp (unifSpec + SessG ℓ) Bool := fun _ => X
  have hQA : ∀ a, IsQueryBoundP (Adv a) (fun q' => q'.isRight = true) q := fun _ => sessClass_queryBound X hX
  have hGA : ∀ a, AllGameQueries Q_in (Adv a) := fun _ => sessClass_allGameQueries X hX
  have hA_game : ∀ a, (Adv a).IsQueryBoundP (isGameQuery (G := SessG ℓ)) q := fun a =>
    (hQA a).of_imp fun q' hq' => by rcases q' with _ | _ <;> simp [isGameQuery] at hq' ⊢
  let wt := coinWire ℓ Pt (gameOf (SessG ℓ)) (dInOf x) ()
  have hXwire : T_ram.eval w RAMMacros.none wt Adv x q = T_ram.eval w RAMMacros.none (wt.withBridge (wireBridgeT J_rs)) Adv x q :=
    compileJ_eval_wire R_uq rc_uq (ofBij bij_rs) wt
      (ofBij_bridge bij_rs (unifBridge (sessPrimSpec ℓ Pt))
        (fun u => by show _ = simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl ((coinOnlyIface ℓ Pt).fwdU u); simp [unifBridge, TEmbed.impl, coinEmb])
        (fun _ => rfl)) Adv x q
  have hcnt : (simulateQ (cntSim (coinCls ℓ Pt 0) P.simCoin) (T_ram.eval w RAMMacros.none wt Adv x q)).run 0 =
      (simulateQ (cntSim (coinCls ℓ Pt 0) P.simCoin) (R_uq.eval Adv x)).run 0 := by
    rw [hXwire, compileRedB_eval_eqR_stateful_q R_uq rc_uq _ _ (hRun.Reach x) x q 0 (fun _ _ => True) (fun _ => 0) (fun _ => 0)
      hRB (by decide) hw128 (wireBridgeT_toQueryImpl J_rs) (compQFit_true A _ _) (fun _ _ _ _ _ _ => compQFit_true A _ _)
      (fun _ _ _ _ _ => compQFit_true A _ _) (totalQueries_zero_hop2 R_uq q) Adv hQA hGA (cntSim (coinCls ℓ Pt 0) P.simCoin)
      (fun _ _ => True) (answersInSInvQ_cntSim_hop2 (J := J_rs) _ P.simCoin (fun _ _ => True) A
        (fun g' x' _ u hu => sessCoinBase_himpl_tight hPt512' C K Dh encPt encT decT lam g' x' u hu)) 0 trivial]
  have hsim : simulateQ P.simCoin (T_ram.eval w RAMMacros.none wt Adv x q) = simulateQ P.simCoin (R_uq.eval Adv x) := by
    have hfst := congrArg (Prod.fst <$> ·) hcnt
    rwa [fst_run_simulateQ_cntSim_hop2, fst_run_simulateQ_cntSim_hop2] at hfst
  have hqb0 : IsQueryBoundP (R_uq.eval Adv x) (fun i => coinCls ℓ Pt 0 i = true) c := by
    let wTag := wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt)) (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt)
    exact hop2_uq_queryBound (J := J_rs) ptEqTagCoin? R_rs (coinCls ℓ Pt 0) wTag
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | (s₀ | g₀)) _ hnone _ <;> try exact le_rfl
          · cases o <;> first | exact Bool.noConfusion hnone | exact le_rfl
          · exact nomatch g₀)
      (fun u => by change (simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl ((coinOnlyIface ℓ Pt).fwdU u)).IsQueryBoundP _ 0; simp [TEmbed.impl, coinEmb, coinCls])
      (by rintro (⟨(((p | _) | o) | _) | _, _⟩ | _) _ hg <;> first | (cases hg; done) | (cases o <;> (cases hg <;> rfl)))
      Adv hA_game x ((totalQueries_reSampR f R_base wTag (fun _ => 0) q).trans_le hwOp)
  have : ∀ t, Nonempty (unifSpec.Range t) := fun n' => ⟨⟨0, Nat.succ_pos n'⟩⟩
  have hrun : runCoin P (gameOf (SessG ℓ)) (dInOf x) () w q c
      (compileSessCoinBase w (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w hw0 n q R) R) Adv x =
      simulateQ P.simCoin (R_uq.eval Adv x) := by
    rw [hT_eq]; unfold runCoin
    rw [simulateQ_capQ_eq_of_simBound (coinCls ℓ Pt) _ P.simCoin _ ![c]
      (Fin.forall_fin_one.2 (fun z hz => by rw [hcnt] at hz; exact simBound_of_isQueryBoundP P.simCoin hqb0 z hz)), hsim]
  dsimp only; rw [hrun, simulateQ_eval_unqueryPtEqR (J := J_rs) ptEqTagCoin? P.simCoin (by
    rintro (⟨(((p | _) | o) | _) | _, hsom⟩ | _) hp hg x' <;> try (cases hg; done)
    cases o <;> try (cases hg; done)
    cases Option.some.inj hg
    change simulateQ P.simCoin (J_rs.dec (.inl ⟨oPtEq, hsom⟩) x' <$> (liftM ((unifSpec + sessPrimSpec ℓ Pt).query (J_rs.enc (.inl ⟨oPtEq, hsom⟩) x')) : OracleComp _ _)) = pure (decide (x'.1 = x'.2))
    rw [simulateQ_map, simulateQ_spec_query]; exact (ansOK_sessCoinPt_simCoin P).op oPtEq hsom x') R_rs Adv x]
  refine ((eval_reSampR f (atomicSampR_deq w hw0) R_base Adv x).probComp P.simCoin fun n' => by
    change simulateQ P.simCoin (simulateQ (coinEmb (sessPrimSpec ℓ Pt)).impl ((coinOnlyIface ℓ Pt).fwdU n')) =ᵈ $[0..n']
    simp [TEmbed.impl, coinEmb, SessPrimArgs.simCoin, ProbComp.uniformFin_def]).trans ?_
  rw [liftSessCoinBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessCoinPt_simCoin P)]

/-- **Pointwise `=ᵈ` variant of `compileHop2Prg_runCoin`** for non-function seeds (`PrgEq` on
`BitVec 256 × BitVec 256` at fixed `s : BitVec 256`, matching `Hop2InlinePtEqTier1.agree_hop2Prg`). -/
theorem compileHop2Prg_runCoin_at {ℓ w n qep q c : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hℓ : ℓ < 10 ^ 6)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {rIn : Ty (atomicSig ℓ Pt)} [BitCodec rIn.denote] (dInOf : rIn.denote → rIn.denote)
    (hrIn : SpkFlatInputTy2048 ℓ w n Pt rIn)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool)
    (hOps : RedOps (fun o => sessOkOpB o = true) R)
    (hSize : R.size ≤ 2 ^ 25)
    (hcInit : R.init.cost ≤ 2 ^ 29 * (q + 1))
    (hcStep : R.handle.cost ≤ 2 ^ 29 * (q + 1))
    (hcFin : R.finish.cost ≤ 2 ^ 22 * (q + 1))
    (hwOp : (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R).totalQueries
      (wOpSampNonPtEq (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt))
      (fun _ => 0) q ≤ c)
    (hRun : Hop2CoinRuntimeBounds n q hLaw
      (by obtain ⟨k, hk512, hk⟩ := hPtFixed; exact fun p => (hk p).le.trans (by omega))
      hWin R)
    (x : rIn.denote) (X : SessAdv ℓ) (hX : (sessionClassesAbs Pt ℓ w n q).sess X) :
    runCoin (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt)
        (gameOf (SessG ℓ)) (dInOf x) () w q c
        (compileSessCoinBase w
          (mkHop2CoinParamsTight ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)
            n q R) R)
        (fun _ => X) x =ᵈ
      R.eval (fun _ => X) x :=
  compileHop2Prg_runCoin hLaw hPtFixed hWin hW hℓ dInOf hrIn R hOps hSize hcInit hcStep hcFin
    hwOp hRun X hX x

/-! ### Relational `desSerOKG_finishN_rel` & `chainHaltsWhere_of_natCodecHolesRB` -/

private theorem desSerOKG_finishN_rel {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q')]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (cc : CodecCode S) (FB HB dst room Δ qFuel xMax lB tB : Nat) {σ Bt Ot : Ty S}
    (cm : Comp O I [σ, Bt] Ot)
    (body : RAMProgram numRegs) (hlB : body.length = lB)
    (InD : List Bool → Bt.denote → Prop)
    (Rel : List Bool → Ot.denote → Prop)
    (P_out : Ot.denote → Prop) (Out : List Bool → Ot.denote → Prop)
    (hWH : Fits w (Hmax HB Δ qFuel + cc.tS)) (hL : LayoutOK FB HB dst room)
    (hΔ : cc.tD + tB ≤ Δ)
    (hDes : DesOK (spec := wireSpec I) w M enc
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) 0 (cc.desLen Bt) HB cc.tD Bt InD)
    (k : Nat) (hk : k ≤ qFuel) (snap : RAMSnapshot numRegs) (s : σ.denote)
    (hinv : InvN w enc HB Δ qFuel σ k snap s)
    (bs : List Bool) (b : Bt.denote) (hin : InOK w HB bs) (hb : InD bs b)
    (hPout : ∀ v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))), P_out v)
    (hser : SerNatOKP (spec := wireSpec I) w M enc
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body)
      (cc.desLen Bt + 5 + lB + 3 + 2) (cc.serLen Ot) HB (Hmax HB Δ qFuel) cc.tS Ot P_out
      (fun _ => True) Out)
    (hOut : ∀ bs' v, v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil))) →
      Out bs' v → Rel bs' v) :
    DesSerOKG I w M enc A (finishPCN cc FB dst room xMax lB Bt Ot)
      (phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body) lB tB snap bs cm
      (.cons s (.cons b .nil) : Env [σ, Bt]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : Ot.denote) => Rel p.1 o) := by
  set P := phaseProg (finishPCN cc FB dst room xMax lB Bt Ot) body with hPdef
  set lD := cc.desLen Bt with hlD
  set lS := cc.serLen Ot with hlS
  have h0 : BlockAt P 0 (cc.des Bt 0 ++ (stStoreCode FB ++ (body ++ (finLoadCode dst ++
      (serPreCode ++ (cc.ser Ot (lD + 5 + lB + 3 + 2) ++ [.halt regOut regLen])))))) := by
    rw [hPdef]; simp only [phaseProg, finishPCN, List.append_assoc]; exact blockAt_whole _
  have h1 := blockAt_cons_right h0 (o' := lD) (by simp [hlD, cc.des_length])
  have h2 := blockAt_cons_right h1 (o' := lD + 5) (by simp [stStoreCode])
  have h3 := blockAt_cons_right h2 (o' := lD + 5 + lB) (by simp [hlB])
  have h4 := blockAt_cons_right h3 (o' := lD + 5 + lB + 3) (by simp [finLoadCode])
  have hst : BlockAt P lD (stStoreCode FB) := h1.left
  have hld : BlockAt P (lD + 5 + lB) (finLoadCode dst) := h3.left
  have hpre : BlockAt P (lD + 5 + lB + 3) serPreCode := h4.left
  obtain ⟨hdst, hHB0, hFB⟩ := hL
  obtain ⟨hinv1, hinv2, hinv3⟩ := hinv
  set Hm := Hmax HB Δ qFuel
  have hFm : Fits w Hm := fits_mono (by omega) hWH
  have hk2 : (qFuel - k + 1) * Δ + Δ ≤ (qFuel + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hHm' : Hm = HB + (qFuel + 2) * Δ := rfl
  have hload := ramLoad_eq w HB snap bs hin (fits_mono (by omega) hFm)
  set c0 := loadCfg w snap bs
  obtain ⟨gD, hD⟩ := hDes bs b hb
  have hP := desStore_spec w M enc P 0 lD FB HB cc.tD Bt bs b (by simpa using hD)
    (by simpa using hst) (fits_mono (by omega) hFm)
  have hhp0 : c0.data.regs regHp = snap.data.regs regHp := rfl
  have hDpre : DesPre w HB cc.tD bs c0 :=
    ⟨fun i hi => writeWords_input_lt _ bs w i hi, hin.2, hHB0, by omega,
      fits_mono (by omega) hWH⟩
  obtain ⟨_, hPpost, -⟩ := det_post hP (c := c0) rfl hDpre
  set cD := gD c0
  set c1 := execs (stStoreCode FB) cD
  obtain ⟨f1, f2, f3, f4, _, f6, f7, f8⟩ :=
    desStore_facts w enc FB HB cc.tD Bt b c0 hPpost (by omega)
  have hframe : FramePre w enc (.cons s (.cons b .nil) : Env [σ, Bt]) [0, 1] HB dst room tB c1 := by
    have hagree : AgreeOn HB (snap.data.regs regHp) snap.data.mem c1.data.mem := fun a ha1 ha2 => by
      rw [f8 a (by omega) (by omega) (by omega)]
      exact writeWords_input_ge _ bs w a (by have := hin.2; omega)
    have hs : Repr w enc HB (cD.data.regs regHp) c1.data.mem σ s (c1.data.mem FB) := by
      rw [f6]; exact Repr_transfer w enc hagree (by omega) σ s _ hinv3
    show FrameRepr w enc HB (c1.data.regs regHp) c1.data.mem (c1.data.regs regFp)
        (.cons s (.cons b .nil)) [0, 1] ∧ (∀ o ∈ [0, 1], o < dst) ∧ 0 < HB ∧
      c1.data.regs regFp + dst + room ≤ HB ∧ HB ≤ c1.data.regs regHp ∧
      Fits w (c1.data.regs regHp + tB) ∧ EnvFitsW w enc (.cons s (.cons b .nil))
    rw [f1, f2]
    refine ⟨⟨hs, f7, trivial⟩, ?_, hHB0, by omega, by omega, fits_mono (by omega) hFm,
      ⟨Repr_valFitsW w enc _ _ _ σ s _ hs,
       Repr_valFitsW w enc _ _ _ Bt b _ f7, trivial⟩⟩
    intro o ho; simp at ho; omega
  have hL1 := straight_spec (spec := wireSpec I) w M P (finLoadCode dst) (lD + 5 + lB) hld
  have hlen3 : (finLoadCode dst).length = 3 := rfl
  rw [hlen3] at hL1
  obtain ⟨tSH, hw', gH, hSH_le, hH⟩ := serHaltNat_spec (spec := wireSpec I) w M enc P
    (lD + 5 + lB + 3) lS HB Hm cc.tS Ot P_out (fun _ => True) (fun _ _ => trivial) Out hpre hser
  let FDG : Ot.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc Ot HB dst room tB c1 v c' ∧
      v ∈ gsupp I A (wireEval cm (.cons s (.cons b .nil)))
  have hFD : ∀ v c', FrameDiscipline w enc Ot HB dst room tB c1 v c' →
      SafeAll w (finLoadCode dst) c' ∧
      Repr w enc HB ((execs (finLoadCode dst) c').data.regs regHp)
        (execs (finLoadCode dst) c').data.mem Ot v
        ((execs (finLoadCode dst) c').data.regs regX) ∧
      HB ≤ c'.data.regs regHp ∧ c'.data.regs regHp ≤ Hm := by
    intro v c' ⟨d1, d2, d3, d4, _⟩
    have hpc1' : c1.data.regs regFp = FB := f1
    have hhc1 : c1.data.regs regHp = cD.data.regs regHp := f2
    simp only [hpc1', hhc1] at d1 d2 d3 d4
    obtain ⟨e1, _, e3, _, e5⟩ := finLoadCode_exec dst c'
    refine ⟨finLoadCode_safe w dst c' (fits_mono (by omega) hFm)
      (by rw [d1]; exact fits_mono (by omega) hFm), ?_, by omega, by omega⟩
    rw [e1, e3, e5, d1]; exact d4
  have hSfx := det_seq (block_mono hL1 (Pre' := fun c => ∃ v, FDG v c)
      (fun c _ h => (hFD h.choose c h.choose_spec.1).1) (fun _ _ _ _ _ h => h) le_rfl) hH (by
    rintro c - ⟨v, hvD, hvG⟩ - -
    obtain ⟨-, hR1, hHB, hHm1⟩ := hFD v c hvD
    obtain ⟨_, _, e3, _, _⟩ := finLoadCode_exec dst c
    exact ⟨v, hPout v hvG, hR1, by rw [e3]; exact hHB, by rw [e3]; exact hHm1, hWH, trivial⟩)
  have hpl : (finishPCN cc FB dst room xMax lB Bt Ot).pre.length = lD + 5 := by
    simp [finishPCN, hlD, cc.des_length, stStoreCode]
  have hsl : (finishPCN cc FB dst room xMax lB Bt Ot).suf.length = 3 + (2 + lS) := by
    simp [finishPCN, hlS, cc.ser_length, finLoadCode, serPreCode]; omega
  refine ⟨c0, cc.tD + 5, 3 + tSH, hw', fun c => execs (stStoreCode FB) (gD c),
    fun c => gH (execs (finLoadCode dst) c), HB, fun c => ∃ v, FDG v c, hload, le_rfl,
    by simp [finishPCN]; omega, ?_, hframe, ?_, ?_⟩
  · rw [hpl]
    exact block_mono hP (fun c _ h => by subst h; exact hDpre) (fun _ _ _ _ _ _ => trivial) le_rfl
  · rw [hpl, hsl]
    exact block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl
  · intro tm htm v c' hpc hvD hvG
    rw [hpl] at hpc
    have hvD' := frameDiscipline_mono hvD htm
    have hv' : FDG v c' := ⟨hvD', hvG⟩
    obtain ⟨-, hR1, hHB, hHm1⟩ := hFD v c' hvD'
    obtain ⟨_, _, e3, _, _⟩ := finLoadCode_exec dst c'
    obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv'⟩).2
    obtain ⟨o1, o2, o3, -, -, -, -⟩ :=
      hHpost v (hPout v hvG) hR1 (by rw [e3]; exact hHB) (by rw [e3]; exact hHm1) hWH trivial
    exact ⟨⟨v, hv'⟩, o2, o3, hOut _ v hvG o1⟩

/-- **`ChainHaltsWithinWhere` for `nativeRC` from per-input `NatCodecHolesRB`** (mirroring
`Form1.T1Phases.chainHaltsWhere_of_codecHolesRB`). -/
theorem chainHaltsWhere_of_natCodecHolesRB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q' : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q')]
    {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF Δ : Nat)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (Reach : rIn.denote → Nat → R.σ.denote → Prop) (qFuel n steps : Nat)
    (P : ∀ q' : (wireSpec I).Domain, (wireSpec I).Range q' → Prop)
    (hPA : ∀ g x y, P ⟨g, x⟩ y → A g x y)
    (hQ : ∀ t : G.Domain, (ws.game.encQ t).length ≤ n → Q_in t)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hT : (compileRedB B w E EC R (nativeRC E EC R cc FB HB dst xI xS xF)).tInit +
      qFuel * (compileRedB B w E EC R (nativeRC E EC R cc FB HB dst xI xS xF)).tStep +
      (compileRedB B w E EC R (nativeRC E EC R cc FB HB dst xI xS xF)).tFin ≤ steps)
    (h : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      NatCodecHolesRB B w M enc A Q_in E EC R cc FB HB dst xI xS xF Δ ws (Reach x) x qFuel)
    (hDecAIn : ∀ bs : List Bool, ∃ a rem, ws.cAIn.decode bs = some (a, rem))
    (serFinD : ∀ x : rIn.denote, (ws.cIn.encode x).length ≤ n →
      ∀ k s b, k ≤ qFuel → Reach x k s →
      ∃ (P_out : out.denote → Prop) (Out : List Bool → out.denote → Prop),
        (∀ v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))), P_out v) ∧
        SerNatOKP (spec := wireSpec I) w M enc
          (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
          (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) HB
          (Hmax HB Δ qFuel) cc.tS out P_out (fun _ => True) Out ∧
        ∀ bs v, v ∈ gsupp I A (wireEval R.finish (.cons s (.cons b .nil))) →
          Out bs v → ∃ y rem, ws.cOut.decode bs = some (y, rem)) :
    ChainHaltsWithinWhere P ws (compileRedB B w E EC R (nativeRC E EC R cc FB HB dst xI xS xF))
      w M qFuel n (steps + n + 2) := by
  have hPinit : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init =
      phaseProg (initPCN cc FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn)
        (compileComp w E EC R.init [1] dst (1 + cc.desLen rIn + 5)) := by
    dsimp only [compilePhase, nativeRC, initPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.init [1] dst) ?_)
    simp [cc.des_length, stStoreCode]; omega
  have hPstep : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle =
      phaseProg (handlePCN cc FB dst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R)
        (compileComp w E EC R.handle [0, 1] dst (cc.desLen Cd.Q + 5)) := by
    dsimp only [compilePhase, nativeRC, handlePCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.handle [0, 1] dst) ?_)
    simp [cc.des_length, stStoreCode]
  have hPfin : compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish =
      phaseProg (finishPCN cc FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut out)
        (compileComp w E EC R.finish [0, 1] dst (cc.desLen aOut + 5)) := by
    dsimp only [compilePhase, nativeRC, finishPCN]
    refine congrArg (phaseProg _) (congrArg (compileComp w E EC R.finish [0, 1] dst) ?_)
    simp [cc.des_length, stStoreCode]
  refine chainHaltsWhere_of_phasesR R w M enc A Q_in _ _ _ _ _ _ ws
    (fun _ k snap s => InvN w enc HB Δ qFuel R.σ k snap s) Reach qFuel n steps P hPA hQ hT
    id
    (fun _ (p : List Bool × RAMSnapshot numRegs) (z : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = z.1 ∧ InvN w enc HB Δ qFuel R.σ qFuel p.2 z.2)
    (fun _ p _ ⟨_, hinv⟩ => ⟨hDecAIn p.1, hinv⟩)
    (fun _ => id)
    (fun _ k t (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
      ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN w enc HB Δ qFuel R.σ k p.2 v.2)
    (fun _ _ _ _ _ hr => hr.2)
    id
    (fun _ (p : List Bool × RAMSnapshot numRegs) (_ : out.denote) =>
      ∃ y rem, ws.cOut.decode p.1 = some (y, rem))
    (fun _ _ _ hdec => hdec)
    (fun x hx => (h x hx).reachInit) (fun x hx => (h x hx).reachStep) ?_ ?_ ?_
  · intro x hx
    have hh := h x hx
    obtain ⟨XI, hXI, hXIb⟩ := hh.xInit
    have gI := (hh.gen hB hw).init hXI
    obtain ⟨DI, hDI, hDIx, hIIx⟩ := hh.desInit
    obtain ⟨OI, hOI, hOIo⟩ := hh.serInit
    refine phaseOK_of_genOKC gI (nativeRC E EC R cc FB HB dst xI xS xF).init
      (le_refl _) _ _ _ hXIb _ _ ?_ hh.fitsInit
    change Compile.CompileRed.DesSerOK I w M enc
      (initPCN cc FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn)
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).init R.init)
      (compLen E EC R.init) (B * R.init.cost + xI) (RAMSnapshot.empty numRegs)
      (ws.cIn.encode x) (aIn.prod R.σ) (.cons x .nil) id _
    rw [hPinit] at hDI hOI ⊢
    exact desSerOK_initN w hh.hw0 M enc cc FB HB dst _ Δ qFuel xI _ _ (σ := R.σ) _
      (gI.1 [1] dst (1 + cc.desLen rIn + 5)) DI ws.cAIn.decodeOut OI hh.width hh.layInit
      hh.ΔInit hDI hOI hOIo (ws.cIn.encode x) x hIIx hDIx
  · intro x hx k t snap s hk ht hs hR
    have hh := h x hx
    obtain ⟨XS, hXS, hXSb⟩ := hh.xStep
    have gS := (hh.gen hB hw).handle hXS
    obtain ⟨DS, hDS, hDSq⟩ := hh.desStep
    obtain ⟨P_out, OS, hPout, hOS, hOSo⟩ := hh.serStep k t s hk ht hR
    refine phaseOKG_of_genOKC gS (nativeRC E EC R cc FB HB dst xI xS xF).step
      (le_refl _) _ _ _ (hXSb k t snap s hk ht hs hR) _ _ ?_
      (hh.fitsStep k t snap s hk ht hs hR)
    change DesSerOKG I w M enc A
      (handlePCN cc FB dst (compReq E EC R.handle) xS (compLen E EC R.handle) Cd.Q Cd.R)
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).step R.handle)
      (compLen E EC R.handle) (B * R.handle.cost + xS) snap (ws.game.encQ t) R.handle
      (.cons s (.cons (Cd.qenc t) .nil)) id _
    rw [hPstep] at hDS hOS ⊢
    exact desSerOKG_handleN w M enc A cc FB HB dst _ Δ qFuel xS _ _ R.handle _
      (gS.1 [0, 1] dst (cc.desLen Cd.Q + 5)) DS (Cd.rdec t) (ws.game.decR t) P_out OS hh.width
      hh.layStep hh.ΔStep hDS k hk snap s hs _ _ (hDSq t ht).2 (hDSq t ht).1 hPout hOS hOSo
  · intro x hx k snap s b hk hs hR
    have hh := h x hx
    obtain ⟨XF, hXF, hXFb⟩ := hh.xFin
    have gF := (hh.gen hB hw).finish hXF
    obtain ⟨DF, hDF, hDFb⟩ := hh.desFin
    obtain ⟨P_out, OF, hPout, hOF, hOFo⟩ := serFinD x hx k s b hk hR
    refine phaseOKG_of_genOKC gF (nativeRC E EC R cc FB HB dst xI xS xF).fin
      (le_refl _) _ _ _ (hXFb k snap s b hk hs hR) _ _ ?_
      (hh.fitsFin k snap s b hk hs hR)
    change DesSerOKG I w M enc A
      (finishPCN cc FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut out)
      (compilePhase w E EC (nativeRC E EC R cc FB HB dst xI xS xF).fin R.finish)
      (compLen E EC R.finish) (B * R.finish.cost + xF) snap (ws.cAOut.encode b) R.finish
      (.cons s (.cons b .nil)) id _
    rw [hPfin] at hDF hOF ⊢
    exact desSerOKG_finishN_rel w M enc A cc FB HB dst _ Δ qFuel xF _ _ R.finish _
      (gF.1 [0, 1] dst (cc.desLen aOut + 5)) DF
      (fun bs' _ => ∃ y rem, ws.cOut.decode bs' = some (y, rem))
      P_out OF hh.width hh.layFin hh.ΔFin hDF k hk snap s hs _ b (hDFb b).2 (hDFb b).1
      hPout hOF hOFo

end Hop2SimAndBounds

end Computational.Proofs.WordRAM.Session.SpkHop2PtEqKit
