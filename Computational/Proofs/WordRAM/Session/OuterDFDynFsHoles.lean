/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import FsG, Fig8DFG, advWire, fsQ, gameOf, ratchetCostBudgetN, and sessionRAMTimeMax appear in public signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import TEmbed and liftRed appear in public wOpSamp signatures
public import Computational.Proofs.ReductionDsl.OpQuerySessBij  -- proof-setup: allow-public-import sessTblL appears in public wOpSamp signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB and compReq appear in public signatures
public import Computational.Proofs.WordRAM.Compile.InlineOps  -- proof-setup: allow-public-import InlineTbl appears in public dynSessionMapsAt signatures
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in public dynSessionMapsAt default arguments
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, and wireEval appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import LayoutOK appears in public layout signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in public dynSessionMapsAt agreement signatures
public import Computational.Proofs.WordRAM.Session.DynIdBase
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynBFs, dynBFsU, and defaultIdKey appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8SmDFCodecCode, dynFig8XS, dynSessionRAMReds, and mkDynOuterDFRedParams appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSessAdvSimHolesAt and dynSessionMapsAt appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs  -- proof-setup: allow-public-import fsCapNat appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, ptStbl, reSampEC, sessBaseIface, sessReSampFn, sessReSampWireBij, and withAtomicSmp appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessBaseExtCodeC and sessPureExtCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import wOpSamp appears in public wOpSamp signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8DFRMatch appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsaeadHeaderWireBij appears in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import wireBridgeT appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fsAnsCap, sessQueryMaxF8, sessionClassesAbs, sharedWF_df, and sharedWF_fs appear in public signatures
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEqW appears in public agreement and congruence signatures
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import Fig8DFROutBound appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst  -- proof-setup: allow-public-import outerDFQinOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.OuterDFSliceInst  -- proof-setup: allow-public-import outerDFDelta, outerDFTD, outerDFTS, outerDFXF, outerDFXI, outerDFXS, outerDst, outerFB, outerHB, and outerPhaseCostCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.SessOpAnsCap  -- proof-setup: allow-public-import fsChalAnsA_opCap, fsSessQueryCode_opCap, and sessOpAnsCap appear in public signatures
public import Computational.Proofs.WordRAM.Session.SpkCompile  -- proof-setup: allow-public-import SessBaseRedParams and SessCoinBaseRedParams appear in public dynSessionMapsAt signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB appears in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFFsPkg
import Computational.Proofs.WordRAM.Session.OuterDFFsUPkg
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Dynamic `#56` (`dynBFs`) & `#59` (`dynBFsU`) `OuterDF` Closers (`Session/OuterDFDynFsHoles`)

**Not trusted.** Transfers `OuterDFFsPkg.dfPkg_B_fs2`, `OuterDFFsPkg.dfPkg_B_fs3`, and
`OuterDFFsUPkg.dfPkg_B_fs_u` along `elimDynRed` via `ElimDynTransfer` +
`Fig8DynFsAuthNoLIds.noLIdsRed_dynBFsExt` / `noLIdsRed_dynBFsUExt` (`maxLIdsC = 0`, so `+ 0`
extra time and `+ 0` inner phase cost) + `QueryR 7` on `fsSessQueryCode_opCap`, closing:
1. Standalone `LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst` bounds (`dynBFs2_hLay`,
   `dynBFs3_hLay`, `dynBFsU_hLay`) and `outerDFDelta ℓ n q` phase-cost bounds (`dynBFs2_hDelta`,
   `dynBFs3_hDelta`, `dynBFsU_hDelta`);
2. The 6-tuple `NatCodecHolesRB` + `outMatch` + `InvN`-free step/finish witnesses
   (`dynBFs2_natCodecHolesRB`, `dynBFs3_natCodecHolesRB`, `dynBFsU_natCodecHolesRB`, plus `_qep`
   monotonicity variants at `q ≤ qep`);
3. Exact syntactic and lifted `wOpSamp` query equalities/bounds (`≤ ratchetCostBudgetN q (qep + 1)`)
   plus semantic `fsQ q = min (2 * q) (q + 2)` target-query bounds;
4. Closed `DynSessAdvSimHolesAt` (`dynBFs2_simHoles`, `dynBFs3_simHoles`, `dynBFsU_simHoles`) and
   end-to-end `dynSessionMapsAt` `AdvEqW` agreement + RAM congruence
   (`dynSessionMapsAt_B_fs2_agree_and_congr`, `dynSessionMapsAt_B_fs3_agree_and_congr`,
   `dynSessionMapsAt_B_fs_u_agree_and_congr`), together with named Regime A (`w = 64, ℓ = 999999,
   n = 2 ^ 20`) and Regime B (`w = 192, ℓ = 999999, n = 2 ^ 130`, zero `ramWireMax`) witnesses.

LEAVES: none (infrastructure for `DynSessionSlices` and `BankedSessionSpecsS4`; `std3` axioms only).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (MakesAtMostQueries)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes Fig8AdvDF ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw)
open CryptoVerification.E2E.RAM (Fig8DFG FsG PtPrfG SessPrimArgs advWire fsQ gameOf runAdv
  sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow TransducerWireSpec nativeGameCodecR)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var fig8SmIfaceDF
  atomicFig8Ops atomicPureOps atomicSamplers atomicSessionOps atomicSig extractPtPrfBaseIface
  fig8SmCodecDF fsaeadHeaderIface liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_bool_length
  encode_unit_length lawfulBitCodec_bitVec lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC
  liftC_cost_le liftE liftRed qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries RedGenOK1
  run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW ansGuard exprFitsW gsupp
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InvN LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift appendEnv defaultIdKey
  dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed elimDynRed_eval instDynComp instDynExpr
  instDynRed liftRed_elimDynRed_totalQueries_eq noLIdsC noLIdsE pureOpLiftFig8 pureOpLiftSession
  ren2 ren3 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1
  valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt dynBFsExt_inst dynBFsU
  dynBFsUExt dynBFsUExt_inst dynBFsU_eval dynBFs_eval)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynBFsU_gen_session dynBFs_gen_session
  dynFig8SmDFCodecCode dynFig8XS dynSessionRAMReds mkDynOuterDFRedParams phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSessAdvSimHolesAt
  compileDynFig8Adv_congrW_at compileDynFig8Adv_runAdv_wOpSamp dynSessAdvSimHolesAt_of_redHolesRB_opCap)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_renameM_iff
  compNodes_renameM exactX_le_of_compXB exactX_renameM_eq nat_sSup_le reSampC_elimDynComp
  reSampC_instDynComp wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (compNodes_liftC_elimDynComp_le
  cost_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds pureOpEmbSession
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (atomicSessionOps_tabled_cost_pos compileFig8Adv
  dropSamplePtC dropSamplePtC_cost fig8ToSessOps fig8ToSessOps_eval fig8ToSessOps_totalCost
  inlOpsC inlOpsC_cost inlOpsE inlOpsRed isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl
  reSampEC sessBaseIface sessPtIface sessReSampFn sessReSampWireBij withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds (noLIdsRed_dynBFsExt
  noLIdsRed_dynBFsUExt)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessRedParams reSampQC sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (outerDFQOutBounds_clamped
  ratchetCostBudget_eq_native)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  liftRed_totalQueries_wOpSamp_le_totalCost postLe_sessTblL wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch fig8SmDFR_decR_eq_rdec
  fig8SmRTSer fig8SmSer_bool_serNatOKP fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq
  phaseDesCode_bool_desOK)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (fig8_q_lt_of_slice)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmDFCodecCode_step_desOK_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij fsaeadHeader_fwdU)
open Computational.Proofs.WordRAM.Session.FsCongrInst (sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReC_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxF8 sessionClassesAbs
  sharedWF_df sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  dfStepTD dfStepTS fig8SmRSerCode_serNatOKP_outBound)
open Computational.Proofs.WordRAM.Session.OuterDFFsPkg (dfPkg_B_fs2 dfPkg_B_fs3)
open Computational.Proofs.WordRAM.Session.OuterDFFsUPkg (dfPkg_B_fs_u)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (
  allGameQueries_dfQueryFit_of_sessionClassesAbs dfQueryFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore (
  v1SessionRedsHaltedClamped_B_fs_dslRedWFit v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (B_fs_srcNodes_of_bounds2
  B_fs_srcNodes_of_bounds3 B_fs_u_srcNodes_of_bounds fsOpCap_queryR outerHLay_of_nodes)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_fs2 outerDFHCost_B_fs3
  outerDFHCost_B_fs_u)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (OuterDFHCost outerDFClass_hAdv
  outerDFQinOf outerDFQinOf_hQin outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFDelta outerDFTD outerDFTS
  outerDFXF outerDFXI outerDFXS outerDst outerFB outerHB outerPhaseCostCap outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessAnsPred_opCap sessOpAnsCap sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (nativeRC_reSampR_eq)

/-! ## §1. `inlOpsExtE` / `inlOpsExtC` / `inlOpsExtRed` & `fig8ToSessOps` Commutation -/

section InlOpsExt

variable {ℓ : ℕ} {Pt : Type} {O₁ O₂ : Ops (atomicSig ℓ Pt)}

private def inlOpsExtE :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (dynExtOps O₁) Γ t → Expr (dynExtOps (Ops.sum O₁ O₂)) Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .sub a b => .sub (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .mulK k a => .mulK k (inlOpsExtE a)
  | _, _, .divK k a => .divK k (inlOpsExtE a)
  | _, _, .modK k a => .modK k (inlOpsExtE a)
  | _, _, .lt a b => .lt (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .eqN a b => .eqN (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .not a => .not (inlOpsExtE a)
  | _, _, .and a b => .and (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .ite c a b => .ite (inlOpsExtE c) (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .pair a b => .pair (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .fst a => .fst (inlOpsExtE a)
  | _, _, .snd a => .snd (inlOpsExtE a)
  | _, _, .inl a => .inl (inlOpsExtE a)
  | _, _, .inr a => .inr (inlOpsExtE a)
  | _, _, .none => .none
  | _, _, .some a => .some (inlOpsExtE a)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsExtE e) (inlOpsExtE n) (inlOpsExtE s)
  | _, _, .caseSum e l r => .caseSum (inlOpsExtE e) (inlOpsExtE l) (inlOpsExtE r)
  | _, _, .letE e b => .letE (inlOpsExtE e) (inlOpsExtE b)
  | _, _, .op (Sum.inl o) a =>
    @Expr.op (atomicSig ℓ Pt) (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inl (Sum.inl o)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.idKey isB)) a =>
    @Expr.op (atomicSig ℓ Pt) (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.idKey isB)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.lIds66 odd)) a =>
    @Expr.op (atomicSig ℓ Pt) (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.lIds66 odd)) (inlOpsExtE a)
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (inlOpsExtE x) (inlOpsExtE l)
  | _, _, .len l => .len (inlOpsExtE l)
  | _, _, .take n l => .take (inlOpsExtE n) (inlOpsExtE l)
  | _, _, .appendL K a b => .appendL K (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .findB K l p => .findB K (inlOpsExtE l) (inlOpsExtE p)
  | _, _, .anyB K l p => .anyB K (inlOpsExtE l) (inlOpsExtE p)
  | _, _, .mapB K l f => .mapB K (inlOpsExtE l) (inlOpsExtE f)
  | _, _, .foldrB K l z f => .foldrB K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtE f)
  | _, _, .tconst a => .tconst (inlOpsExtE a)
  | _, _, .tget m i => .tget (inlOpsExtE m) (inlOpsExtE i)
  | _, _, .tset m i a => .tset (inlOpsExtE m) (inlOpsExtE i) (inlOpsExtE a)

private def inlOpsExtC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (dynExtOps O₁) I Γ t → Comp (dynExtOps (Ops.sum O₁ O₂)) I Γ t
  | _, _, .ret e => .ret (inlOpsExtE e)
  | _, _, .bind c k => .bind (inlOpsExtC c) (inlOpsExtC k)
  | _, _, .ite b c d => .ite (inlOpsExtE b) (inlOpsExtC c) (inlOpsExtC d)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsExtE e) (inlOpsExtC n) (inlOpsExtC s)
  | _, _, .caseSum e l r => .caseSum (inlOpsExtE e) (inlOpsExtC l) (inlOpsExtC r)
  | _, _, .sample s e => .sample s (inlOpsExtE e)
  | _, _, .query g e => .query g (inlOpsExtE e)
  | _, _, .iter n e body => .iter n (inlOpsExtE e) (inlOpsExtC body)
  | _, _, .findM K l p => .findM K (inlOpsExtE l) (inlOpsExtC p)
  | _, _, .anyM K l p => .anyM K (inlOpsExtE l) (inlOpsExtC p)
  | _, _, .mapM K l f => .mapM K (inlOpsExtE l) (inlOpsExtC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K (inlOpsExtE l) (inlOpsExtC p) (inlOpsExtE mk)
  | _, _, .foldM K l z f => .foldM K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtC f)

private def inlOpsExtRed {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps O₁) I G Cd rIn aIn aOut out) :
    CostedReduction (dynExtOps (Ops.sum O₁ O₂)) I G Cd rIn aIn aOut out where
  σ := R.σ
  init := inlOpsExtC R.init
  handle := inlOpsExtC R.handle
  finish := inlOpsExtC R.finish

private theorem noLIdsE_inlOpsExtE :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O₁) Γ t),
      noLIdsE (inlOpsExtE (O₂ := O₂) e) = noLIdsE e
  | _, _, .op (Sum.inl _) a => noLIdsE_inlOpsExtE a
  | _, _, .op (Sum.inr (.idKey _)) a => noLIdsE_inlOpsExtE a
  | _, _, .op (Sum.inr (.lIds66 _)) _ => rfl
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noLIdsE_inlOpsExtE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => by
    simp only [inlOpsExtE, noLIdsE, noLIdsE_inlOpsExtE a, noLIdsE_inlOpsExtE b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
    simp only [inlOpsExtE, noLIdsE, noLIdsE_inlOpsExtE a, noLIdsE_inlOpsExtE b, noLIdsE_inlOpsExtE c]

private theorem noLIdsC_inlOpsExtC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O₁) I Γ t),
      noLIdsC (inlOpsExtC (O₂ := O₂) c) = noLIdsC c
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noLIdsE_inlOpsExtE e
  | _, _, .bind c k => by
    simp only [inlOpsExtC, noLIdsC, noLIdsC_inlOpsExtC c, noLIdsC_inlOpsExtC k]
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
    simp only [inlOpsExtC, noLIdsC, noLIdsE_inlOpsExtE b, noLIdsC_inlOpsExtC c, noLIdsC_inlOpsExtC d]
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => by
    simp only [inlOpsExtC, noLIdsC, noLIdsE_inlOpsExtE e, noLIdsC_inlOpsExtC b]
  | _, _, .consumeFirstM _ l p mk => by
    simp only [inlOpsExtC, noLIdsC, noLIdsE_inlOpsExtE l, noLIdsC_inlOpsExtC p, noLIdsE_inlOpsExtE mk]
  | _, _, .foldM _ l z f => by
    simp only [inlOpsExtC, noLIdsC, noLIdsE_inlOpsExtE l, noLIdsE_inlOpsExtE z, noLIdsC_inlOpsExtC f]

private theorem inlOpsE_renameM : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (e : Expr O₁ Γ t),
      inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ := by
  intro Γ Δ ξ t e
  induction e generalizing Δ with
  | op o a iha =>
    exact congrArg (Expr.op (O := Ops.sum O₁ O₂) (Sum.inl o)) (iha ξ)
  | _ => simp only [Expr.renameM, inlOpsE, *]

private theorem inlOpsC_renameM {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      {t : Ty (atomicSig ℓ Pt)} (c : Comp O₁ I Γ t),
      inlOpsC (O₂ := O₂) (c.renameM ξ) = (inlOpsC (O₂ := O₂) c).renameM ξ := by
  intro Γ Δ ξ t c
  induction c generalizing Δ <;> simp only [Comp.renameM, inlOpsC, inlOpsE_renameM, *]

end InlOpsExt

section Fig8ExtToSessExt

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}

private theorem fig8ToSess_elimDynExpr : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t),
      inlOpsE (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsE (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
            (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e)) =
      elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (inlOpsExtE (inlOpsExtE e)) := by
  intro Γ t e
  induction e with
  | op o a iha =>
    rcases o with o | (isB | odd)
    · exact congrArg
        (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o))) iha
    · cases isB <;>
        simp only [inlOpsExtE, elimDynExpr, inlOpsE, Bool.false_eq_true, ↓reduceIte, iha]
    · cases odd <;> (dsimp only [inlOpsExtE, elimDynExpr, inlOpsE]; rw [iha]; rfl)
  | _ => simp only [inlOpsExtE, elimDynExpr, inlOpsE, *]

private theorem fig8ToSess_instDynExpr (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t),
      inlOpsE (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsE (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
            (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e)) =
      instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (inlOpsExtE (inlOpsExtE e)) := by
  intro Γ t e
  induction e with
  | op o a iha =>
    rcases o with o | (isB | odd)
    · exact congrArg
        (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o))) iha
    · cases isB <;> (simp only [inlOpsExtE, instDynExpr, ← iha]; rfl)
    · cases odd <;> (simp only [inlOpsExtE, instDynExpr, ← iha]; rfl)
  | _ => simp only [inlOpsExtE, instDynExpr, inlOpsE, *]

private theorem fig8ToSess_elimDynComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t),
      inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
            (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c)) =
      elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (inlOpsExtC (inlOpsExtC c)) := by
  intro Γ t c
  induction c <;> simp only [inlOpsExtC, elimDynComp, inlOpsC, fig8ToSess_elimDynExpr, *]

private theorem fig8ToSess_instDynComp {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t),
      inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
            (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)) =
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (inlOpsExtC (inlOpsExtC c)) := by
  intro Γ t c
  induction c <;> simp only [inlOpsExtC, instDynComp, inlOpsC, fig8ToSess_instDynExpr, *]

private theorem fig8ToSessOps_elimDynRed {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I G Cd rIn aIn aOut out) :
    fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R) =
      elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        (inlOpsExtRed (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
          (inlOpsExtRed (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
            (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) R)) := by
  dsimp only [fig8ToSessOps, inlOpsRed, elimDynRed, inlOpsExtRed, inlOpsC, inlOpsE,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  simp only [inlOpsC_renameM, fig8ToSess_elimDynComp]

private theorem fig8ToSessOps_instDynRed {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I G Cd rIn aIn aOut out) :
    fig8ToSessOps K decT (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R) =
      instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB
        (inlOpsExtRed (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
          (inlOpsExtRed (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
            (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) R)) := by
  dsimp only [fig8ToSessOps, inlOpsRed, instDynRed, inlOpsExtRed]
  simp only [fig8ToSess_instDynComp]

end Fig8ExtToSessExt

/-! ## §2. Extended `.pt` Sampler Commutation (`DropSamplePtBridge`) -/

section DropSamplePtBridge

private def extPtSampFn {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₀ : Iface (atomicSig ℓ Pt) T} {J : Iface (atomicSig ℓ Pt) T'}
    (f : SampFn (withBaseSmp J)) : SampFn (withAtomicSmp I₀)
  | .bool, x => f .bool x
  | .index n, x => f (.index n) x
  | .base .bv128, x => f (.base .bv128) x
  | .base .bv256, x => f (.base .bv256) x
  | .base .bv512, x => f (.base .bv512) x
  | .base .pt, x => (atomicSamplers ℓ Pt).samp (.base .pt) x

private def reSampStbl {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') : SampQTbl (reSampI I f) T' :=
  fun s => match stbl s with
    | none => none
    | some sq => some { q := sq.q, dec := sq.dec }

private theorem isSome_reSampStbl {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') (s : I.smp.Samp) :
    (reSampStbl f stbl s).isSome = (stbl s).isSome := by
  dsimp only [reSampStbl]
  cases stbl s <;> rfl

private def toLiftF {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₀ : Iface (atomicSig ℓ Pt) T} (fPt : SampFn (withAtomicSmp I₀))
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T') :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t →
    Comp O (withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) Γ t
  | _, _, .ret e => .ret e
  | _, _, .bind c k => .bind (toLiftF fPt Emb tbl stbl c) (toLiftF fPt Emb tbl stbl k)
  | _, _, .ite b c d => .ite b (toLiftF fPt Emb tbl stbl c) (toLiftF fPt Emb tbl stbl d)
  | _, _, .caseOpt e n s => .caseOpt e (toLiftF fPt Emb tbl stbl n) (toLiftF fPt Emb tbl stbl s)
  | _, _, .caseSum e l r => .caseSum e (toLiftF fPt Emb tbl stbl l) (toLiftF fPt Emb tbl stbl r)
  | _, _, .sample s e =>
    .sample (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) s e
  | _, _, .query qg e =>
    match qg with
    | Sum.inl g =>
      .query (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) (Sum.inl g) e
    | Sum.inr (Sum.inl ⟨s, hs⟩) =>
      .query (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl))
        (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl fPt stbl s).trans hs⟩)) e
    | Sum.inr (Sum.inr g) =>
      .query (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) (Sum.inr (Sum.inr g)) e
  | _, _, .iter n e body => .iter n e (toLiftF fPt Emb tbl stbl body)
  | _, _, .findM K l p => .findM K l (toLiftF fPt Emb tbl stbl p)
  | _, _, .anyM K l p => .anyM K l (toLiftF fPt Emb tbl stbl p)
  | _, _, .mapM K l g => .mapM K l (toLiftF fPt Emb tbl stbl g)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (toLiftF fPt Emb tbl stbl p) mk
  | _, _, .foldM K l z g => .foldM K l z (toLiftF fPt Emb tbl stbl g)


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {ι : Type} {T : OracleSpec ι}

local notation "sSig" => atomicSig ℓ Pt

private theorem toLiftF_renameM
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} (fPt : SampFn (withAtomicSmp I₀))
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T') :
    ∀ {Γ Δ : List (Ty (sSig))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty (sSig)}
      (d : Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t),
      toLiftF fPt Emb tbl stbl (d.renameM ξ) = (toLiftF fPt Emb tbl stbl d).renameM ξ
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query qg _ => by
    rcases qg with g | (⟨s, hs⟩ | g) <;> rfl
  | _, _, ξ, _, .bind c k => by
    simp only [Comp.renameM, toLiftF, toLiftF_renameM fPt Emb tbl stbl ξ c,
      toLiftF_renameM fPt Emb tbl stbl (liftRen ξ) k]
  | _, _, ξ, _, .ite _ c d => by
    simp only [Comp.renameM, toLiftF, toLiftF_renameM fPt Emb tbl stbl ξ c, toLiftF_renameM fPt Emb tbl stbl ξ d]
  | _, _, ξ, _, .caseOpt _ c d => by
    simp only [Comp.renameM, toLiftF, toLiftF_renameM fPt Emb tbl stbl ξ c,
      toLiftF_renameM fPt Emb tbl stbl (liftRen ξ) d]
  | _, _, ξ, _, .caseSum _ c d => by
    simp only [Comp.renameM, toLiftF, toLiftF_renameM fPt Emb tbl stbl (liftRen ξ) c,
      toLiftF_renameM fPt Emb tbl stbl (liftRen ξ) d]
  | _, _, ξ, _, .iter _ _ b | _, _, ξ, _, .findM _ _ b | _, _, ξ, _, .anyM _ _ b
  | _, _, ξ, _, .mapM _ _ b | _, _, ξ, _, .consumeFirstM _ _ b _ => by
    simp only [Comp.renameM, toLiftF, toLiftF_renameM fPt Emb tbl stbl (liftRen ξ) b]
  | _, _, ξ, _, .foldM _ _ _ b => by
    simp only [Comp.renameM, toLiftF, toLiftF_renameM fPt Emb tbl stbl (liftRen (liftRen ξ)) b]

private theorem toLiftF_liftE
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} (fPt : SampFn (withAtomicSmp I₀))
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T') :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (e : Expr O Γ t),
      toLiftF fPt Emb tbl stbl (liftE (withAtomicSmp I₀) Emb tbl stbl e) =
        liftE (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    dsimp only [liftE]
    split_ifs with h
    · dsimp only [toLiftF]; rw [ih]; rfl
    · unfold guardQ; split_ifs <;> simp [toLiftF, ih]
  | _ =>
    dsimp only [liftE, guardQ]
    split_ifs <;> simp [toLiftF, Comp.wk1, Comp.wk2, toLiftF_renameM, *]

omit [SampleableType Pt] in
private theorem liftC_sample_some_pos {O : Ops (sSig)}
 {ι' : Type} {T' : OracleSpec ι'} {I : Iface (sSig) T}
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
 {Γ : List (Ty (sSig))} (s : I.smp.Samp) (hs : (stbl s).isSome = true)
 (e : Expr O Γ (I.smp.sDom s)) (hq : qFree tbl e = true) :
    liftC I Emb tbl stbl (.sample s e) =
      .query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) e := by
  dsimp only [liftC, guardQ]
  rw [dite_eq_left_of_eq_true (eq_true hs)]
  simp only [hq, ↓reduceIte]; rfl

omit [SampleableType Pt] in
private theorem liftC_sample_some_neg {O : Ops (sSig)}
 {ι' : Type} {T' : OracleSpec ι'} {I : Iface (sSig) T}
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
 {Γ : List (Ty (sSig))} (s : I.smp.Samp) (hs : (stbl s).isSome = true)
 (e : Expr O Γ (I.smp.sDom s)) (hq : ¬ qFree tbl e = true) :
    liftC I Emb tbl stbl (.sample s e) =
      .bind (liftE I Emb tbl stbl e)
        (.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) (.var .zero)) := by
  dsimp only [liftC, guardQ]
  rw [dite_eq_left_of_eq_true (eq_true hs)]
  simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]

omit [SampleableType Pt] in
private theorem liftC_sample_none_pos {O : Ops (sSig)}
 {ι' : Type} {T' : OracleSpec ι'} {I : Iface (sSig) T}
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
 {Γ : List (Ty (sSig))} (s : I.smp.Samp) (hs : ¬ (stbl s).isSome = true)
 (e : Expr O Γ (I.smp.sDom s)) (hq : qFree tbl e = true) :
    liftC I Emb tbl stbl (.sample s e) =
      .sample (I := withOpQ I Emb tbl stbl) s e := by
  dsimp only [liftC, guardQ]
  rw [dite_eq_right_of_eq_false (eq_false hs)]
  simp only [hq, ↓reduceIte]; rfl

omit [SampleableType Pt] in
private theorem liftC_sample_none_neg {O : Ops (sSig)}
 {ι' : Type} {T' : OracleSpec ι'} {I : Iface (sSig) T}
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
 {Γ : List (Ty (sSig))} (s : I.smp.Samp) (hs : ¬ (stbl s).isSome = true)
 (e : Expr O Γ (I.smp.sDom s)) (hq : ¬ qFree tbl e = true) :
    liftC I Emb tbl stbl (.sample s e) =
      .bind (liftE I Emb tbl stbl e)
        (.sample (I := withOpQ I Emb tbl stbl) s (.var .zero)) := by
  dsimp only [liftC, guardQ]
  rw [dite_eq_right_of_eq_false (eq_false hs)]
  simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]

omit [SampleableType Pt] in
private theorem liftC_query_pos {O : Ops (sSig)}
 {ι' : Type} {T' : OracleSpec ι'} {I : Iface (sSig) T}
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
 {Γ : List (Ty (sSig))} (g : I.Tag)
 (e : Expr O Γ (I.dom g)) (hq : qFree tbl e = true) :
    liftC I Emb tbl stbl (.query g e) =
      .query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) e := by
  dsimp only [liftC, guardQ]; simp only [hq, ↓reduceIte]; rfl

omit [SampleableType Pt] in
private theorem liftC_query_neg {O : Ops (sSig)}
 {ι' : Type} {T' : OracleSpec ι'} {I : Iface (sSig) T}
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
 {Γ : List (Ty (sSig))} (g : I.Tag)
 (e : Expr O Γ (I.dom g)) (hq : ¬ qFree tbl e = true) :
    liftC I Emb tbl stbl (.query g e) =
      .bind (liftE I Emb tbl stbl e)
        (.query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) (.var .zero)) := by
  have hqf : qFree tbl e = false := Bool.eq_false_iff.mpr hq
  dsimp only [liftC, guardQ]; simp only [hqf, Bool.false_eq_true, ↓reduceIte]

private theorem toLiftF_liftC
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} (fPt : SampFn (withAtomicSmp I₀))
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T') :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp O (withAtomicSmp I₀) Γ t),
      toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I₀) Emb tbl stbl c) =
        liftC (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) (reSampC fPt c) := by
  intro Γ t c
  induction c with
  | ret e => exact toLiftF_liftE fPt Emb tbl stbl e
  | bind c k ihc ihk => simp [reSampC, liftC, toLiftF, ihc, ihk]
  | sample s e =>
    let I_re := reSampI (withAtomicSmp I₀) fPt
    let s' : I_re.smp.Samp := s
    let e' : Expr O _ (I_re.smp.sDom s') := e
    have hq' : qFree tbl e' = qFree tbl e := rfl
    change toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I₀) Emb tbl stbl (.sample s e)) =
      liftC I_re Emb tbl (reSampStbl fPt stbl) (Comp.sample (I := I_re) s' e')
    by_cases hs : (stbl s).isSome = true
    · have hs' : (reSampStbl fPt stbl s').isSome = true :=
        (isSome_reSampStbl fPt stbl s).trans hs
      by_cases hq : qFree tbl e = true
      · rw [liftC_sample_some_pos Emb tbl stbl s hs e hq,
            liftC_sample_some_pos (I := I_re) Emb tbl (reSampStbl fPt stbl) s' hs' e'
              (hq'.trans hq)]
        rfl
      · rw [liftC_sample_some_neg Emb tbl stbl s hs e hq,
            liftC_sample_some_neg (I := I_re) Emb tbl (reSampStbl fPt stbl) s' hs' e'
              (fun h => hq (hq'.symm.trans h))]
        dsimp only [toLiftF]; rw [toLiftF_liftE]; rfl
    · have hs' : ¬ (reSampStbl fPt stbl s').isSome = true := by
        change ¬ (reSampStbl fPt stbl s).isSome = true
        rwa [isSome_reSampStbl fPt stbl s]
      by_cases hq : qFree tbl e = true
      · rw [liftC_sample_none_pos Emb tbl stbl s hs e hq,
            liftC_sample_none_pos (I := I_re) Emb tbl (reSampStbl fPt stbl) s' hs' e'
              (hq'.trans hq)]
        rfl
      · rw [liftC_sample_none_neg Emb tbl stbl s hs e hq,
            liftC_sample_none_neg (I := I_re) Emb tbl (reSampStbl fPt stbl) s' hs' e'
              (fun h => hq (hq'.symm.trans h))]
        dsimp only [toLiftF]; rw [toLiftF_liftE]; rfl
  | query g e =>
    let I_re := reSampI (withAtomicSmp I₀) fPt
    let g' : I_re.Tag := g
    let e' : Expr O _ (I_re.dom g') := e
    have hq' : qFree tbl e' = qFree tbl e := rfl
    change toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I₀) Emb tbl stbl (.query g e)) =
      liftC I_re Emb tbl (reSampStbl fPt stbl) (Comp.query (I := I_re) g' e')
    by_cases hq : qFree tbl e = true
    · rw [liftC_query_pos Emb tbl stbl g e hq,
          liftC_query_pos (I := I_re) Emb tbl (reSampStbl fPt stbl) g' e' (hq'.trans hq)]
      rfl
    · rw [liftC_query_neg Emb tbl stbl g e hq, liftC_query_neg (I := I_re) Emb tbl (reSampStbl fPt stbl) g' e'
            (fun h => hq (hq'.symm.trans h))]
      dsimp only [toLiftF]; rw [toLiftF_liftE]; rfl
  | _ =>
    dsimp only [reSampC, liftC]
    split_ifs <;> simp [toLiftF, Comp.wk1, toLiftF_liftE, toLiftF_renameM, *]

end AutoVars

private def ansLiftF {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₀ : Iface (atomicSig ℓ Pt) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl (withAtomicSmp I₀) T'}
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (Ans : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)) :
    AnsPred (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
      (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)) :=
  fun qg x y => match qg, x, y with
    | Sum.inl g, x, y => Ans (Sum.inl g) x y
    | Sum.inr (Sum.inl ⟨s, hs⟩), x, y =>
      Ans (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) x y
    | Sum.inr (Sum.inr g), x, y => Ans (Sum.inr (Sum.inr g)) x y

private def liftPtEC' {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₀ : Iface (atomicSig ℓ Pt) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl (withAtomicSmp I₀) T'}
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (EC : ExtCodeC O (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)) :
    ExtCodeC O (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
      (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)) where
  ite := EC.ite
  iteLen := EC.iteLen
  iteReq := EC.iteReq
  caseOpt := EC.caseOpt
  caseOptLen := EC.caseOptLen
  caseOptReq := EC.caseOptReq
  caseSum := EC.caseSum
  caseSumLen := EC.caseSumLen
  caseSumReq := EC.caseSumReq
  sample s ge le := match s with
    | .bool => EC.sample .bool ge le
    | .index n => EC.sample (.index n) ge le
    | .base .bv128 => EC.sample (.base .bv128) ge le
    | .base .bv256 => EC.sample (.base .bv256) ge le
    | .base .bv512 => EC.sample (.base .bv512) ge le
    | .base .pt => fun _ _ _ => []
  sampleLen s le := match s with
    | .bool => EC.sampleLen .bool le
    | .index n => EC.sampleLen (.index n) le
    | .base .bv128 => EC.sampleLen (.base .bv128) le
    | .base .bv256 => EC.sampleLen (.base .bv256) le
    | .base .bv512 => EC.sampleLen (.base .bv512) le
    | .base .pt => 0
  sampleReq s re := match s with
    | .bool => EC.sampleReq .bool re
    | .index n => EC.sampleReq (.index n) re
    | .base .bv128 => EC.sampleReq (.base .bv128) re
    | .base .bv256 => EC.sampleReq (.base .bv256) re
    | .base .bv512 => EC.sampleReq (.base .bv512) re
    | .base .pt => 0
  query g ge le := match g with
    | Sum.inl g => EC.query (Sum.inl g) ge le
    | Sum.inr (Sum.inl ⟨s, hs⟩) => EC.query (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl
        (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) ge le
    | Sum.inr (Sum.inr g) => EC.query (Sum.inr (Sum.inr g)) ge le
  queryLen g le := match g with
    | Sum.inl g => EC.queryLen (Sum.inl g) le
    | Sum.inr (Sum.inl ⟨s, hs⟩) => EC.queryLen (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl
        (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) le
    | Sum.inr (Sum.inr g) => EC.queryLen (Sum.inr (Sum.inr g)) le
  queryReq g re := match g with
    | Sum.inl g => EC.queryReq (Sum.inl g) re
    | Sum.inr (Sum.inl ⟨s, hs⟩) => EC.queryReq (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl
        (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) re
    | Sum.inr (Sum.inr g) => EC.queryReq (Sum.inr (Sum.inr g)) re
  iter := EC.iter
  iterLen := EC.iterLen
  iterReq := EC.iterReq
  findM := EC.findM
  findMLen := EC.findMLen
  findMReq := EC.findMReq
  anyM := EC.anyM
  anyMLen := EC.anyMLen
  anyMReq := EC.anyMReq
  mapM := EC.mapM
  mapMLen := EC.mapMLen
  mapMReq := EC.mapMReq
  consumeFirstM := EC.consumeFirstM
  consumeFirstMLen := EC.consumeFirstMLen
  consumeFirstMReq := EC.consumeFirstMReq
  foldM := EC.foldM
  foldMLen := EC.foldMLen
  foldMReq := EC.foldMReq
  sampX s x := match s with
    | .bool => EC.sampX .bool x
    | .index n => EC.sampX (.index n) x
    | .base .bv128 => EC.sampX (.base .bv128) x
    | .base .bv256 => EC.sampX (.base .bv256) x
    | .base .bv512 => EC.sampX (.base .bv512) x
    | .base .pt => 0
  queryX g x := match g, x with
    | Sum.inl g, x => EC.queryX (Sum.inl g) x
    | Sum.inr (Sum.inl ⟨s, hs⟩), x => EC.queryX (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl
        (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) x
    | Sum.inr (Sum.inr g), x => EC.queryX (Sum.inr (Sum.inr g)) x

private def tagFwd {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₀ : Iface (atomicSig ℓ Pt) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl (withAtomicSmp I₀) T'}
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) : QueryImpl
      (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
        (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)))
      (OracleComp (unifSpec + wireSpec (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)))
  | Sum.inl u => liftM ((unifSpec + wireSpec
      (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)).query (Sum.inl u))
  | Sum.inr ⟨qg, x⟩ => match qg, x with
    | Sum.inl g, x => liftM ((unifSpec + wireSpec
        (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)).query
        (Sum.inr ⟨Sum.inl g, x⟩))
    | Sum.inr (Sum.inl ⟨s, hs⟩), x => liftM ((unifSpec + wireSpec
        (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)).query
        (Sum.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩), x⟩))
    | Sum.inr (Sum.inr g), x => liftM ((unifSpec + wireSpec
        (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)).query
        (Sum.inr ⟨Sum.inr (Sum.inr g), x⟩))


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {ι : Type} {T : OracleSpec ι}

local notation "sSig" => atomicSig ℓ Pt

private theorem simulateQ_tagFwd_inl
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 {α : Type} (u : unifSpec.Domain)
 (mx : (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))).Range (.inl u) →
 OracleComp (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))) α) :
    simulateQ (tagFwd (O := O) f)
        (liftM ((unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
          (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))).query (.inl u)) >>= mx) =
      liftM ((unifSpec + wireSpec
          (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)).query (.inl u)) >>=
        fun v => simulateQ (tagFwd (O := O) f) (mx v) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  rfl

private theorem simulateQ_tagFwd_inr_inl
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 {α : Type} (g : { o : O.Op // (tbl o).isSome = true })
 (x : ((withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)).dom (Sum.inl g)).denote)
 (mx : (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))).Range (.inr ⟨Sum.inl g, x⟩) →
 OracleComp (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))) α) :
    simulateQ (tagFwd (O := O) f)
        (liftM ((unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
          (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))).query (.inr ⟨Sum.inl g, x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)).query
          (.inr ⟨Sum.inl g, x⟩)) >>=
        fun y => simulateQ (tagFwd (O := O) f) (mx y) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  rfl

private theorem simulateQ_tagFwd_inr_mid
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 {α : Type}
 (s : (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)).smp.Samp)
 (hs : (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).isSome = true)
 (x : ((withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)).dom (Sum.inr (Sum.inl ⟨s, hs⟩))).denote)
 (mx : (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))).Range (.inr ⟨Sum.inr (Sum.inl ⟨s, hs⟩), x⟩) →
 OracleComp (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))) α) :
    simulateQ (tagFwd (O := O) f)
        (liftM ((unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
          (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))).query
          (.inr ⟨Sum.inr (Sum.inl ⟨s, hs⟩), x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)).query
          (.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl
            (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩), x⟩)) >>=
        fun y => simulateQ (tagFwd (O := O) f) (mx y) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  rfl

private theorem simulateQ_tagFwd_inr_inr
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 {α : Type} (g : (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)).Tag)
 (x : ((withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)).dom (Sum.inr (Sum.inr g))).denote)
 (mx : (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))).Range (.inr ⟨Sum.inr (Sum.inr g), x⟩) →
 OracleComp (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))) α) :
    simulateQ (tagFwd (O := O) f)
        (liftM ((unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
          (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))).query
          (.inr ⟨Sum.inr (Sum.inr g), x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)).query
          (.inr ⟨Sum.inr (Sum.inr g), x⟩)) >>=
        fun y => simulateQ (tagFwd (O := O) f) (mx y) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
  rfl

private theorem support_tagFwd_eq
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 {β : Type}
 (M : OracleComp (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))) β) :
    support (simulateQ (tagFwd f) M) = support M := by
  have hmemSrc : ∀ (q₀ : (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀)
        (extPtSampFn (I₀ := I₀) f)) Emb tbl
        (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))).Domain)
      (a : (unifSpec + wireSpec _).Range q₀),
      a ∈ support (liftM (OracleSpec.query q₀) : OracleComp _ _) :=
    fun _ a => by rw [support_liftM]; exact ⟨a, rfl⟩
  have hmemDst : ∀ (q₀ : (unifSpec + wireSpec
        (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)).Domain)
      (a : (unifSpec + wireSpec _).Range q₀),
      a ∈ support (liftM (OracleSpec.query q₀) : OracleComp _ _) :=
    fun _ a => by rw [support_liftM]; exact ⟨a, rfl⟩
  induction M using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
    rcases q with u | ⟨g | (⟨s, hs⟩ | g), x⟩
    · refine (congrArg support (simulateQ_tagFwd_inl f u mx)).trans ?_
      ext z; rw [mem_support_bind_iff, mem_support_bind_iff]
      exact ⟨fun ⟨a, _, ha⟩ => ⟨a, hmemSrc (.inl u) a, (ih a) ▸ ha⟩,
             fun ⟨a, _, ha⟩ => ⟨a, hmemDst (.inl u) a, (ih a).symm ▸ ha⟩⟩
    · refine (congrArg support (simulateQ_tagFwd_inr_inl f g x mx)).trans ?_
      ext z; rw [mem_support_bind_iff, mem_support_bind_iff]
      exact ⟨fun ⟨a, _, ha⟩ => ⟨a, hmemSrc (.inr ⟨Sum.inl g, x⟩) a, (ih a) ▸ ha⟩,
             fun ⟨a, _, ha⟩ => ⟨a, hmemDst (.inr ⟨Sum.inl g, x⟩) a, (ih a).symm ▸ ha⟩⟩
    · refine (congrArg support (simulateQ_tagFwd_inr_mid f s hs x mx)).trans ?_
      ext z; rw [mem_support_bind_iff, mem_support_bind_iff]
      exact ⟨fun ⟨a, _, ha⟩ => ⟨a, hmemSrc (.inr ⟨Sum.inr (Sum.inl ⟨s, hs⟩), x⟩) a, (ih a) ▸ ha⟩,
             fun ⟨a, _, ha⟩ => ⟨a, hmemDst (.inr ⟨Sum.inr (Sum.inl ⟨s, _⟩), x⟩) a, (ih a).symm ▸ ha⟩⟩
    · refine (congrArg support (simulateQ_tagFwd_inr_inr f g x mx)).trans ?_
      ext z; rw [mem_support_bind_iff, mem_support_bind_iff]
      exact ⟨fun ⟨a, _, ha⟩ => ⟨a, hmemSrc (.inr ⟨Sum.inr (Sum.inr g), x⟩) a, (ih a) ▸ ha⟩,
             fun ⟨a, _, ha⟩ => ⟨a, hmemDst (.inr ⟨Sum.inr (Sum.inr g), x⟩) a, (ih a).symm ▸ ha⟩⟩

end AutoVars

section AutoVars

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {ι : Type} {T : OracleSpec ι}

local notation "sSig" => atomicSig ℓ Pt

open Classical in
private theorem ansGuard_tagFwd_run
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 (Ans : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))
 {α : Type}
 (oa : OracleComp (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))) α) :
    (simulateQ (ansGuard (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f) Ans)
        (simulateQ (tagFwd f) oa)).run =
      simulateQ (tagFwd f)
        (simulateQ (ansGuard _ (ansLiftF f Ans)) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [OptionT.run_pure]
  | query_bind q mx ih =>
    rcases q with u | ⟨g | (⟨s, hs⟩ | g), x⟩
    · have hL := (congrArg (fun z => (simulateQ (ansGuard _ Ans) z).run)
          (simulateQ_tagFwd_inl f u mx)).trans (run_simulateQ_ansGuard_inl Ans u _)
      have hR := (congrArg (simulateQ (tagFwd (O := O) f))
          (run_simulateQ_ansGuard_inl (ansLiftF f Ans) u mx)).trans (simulateQ_tagFwd_inl f u _)
      exact hL.trans ((bind_congr ih).trans hR.symm)
    · have hL := (congrArg (fun z => (simulateQ (ansGuard _ Ans) z).run) (simulateQ_tagFwd_inr_inl f g x mx)).trans
        (run_simulateQ_ansGuard_inr Ans (Sum.inl g) x _)
      have hR := (congrArg (simulateQ (tagFwd (O := O) f))
          (run_simulateQ_ansGuard_inr (ansLiftF f Ans) (Sum.inl g) x mx)).trans
        (simulateQ_tagFwd_inr_inl f g x _)
      refine hL.trans (Eq.trans (bind_congr fun y => ?_) hR.symm)
      let y' : ((reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).cod (Sum.inl g)).denote := y
      change (if Ans (Sum.inl g) x y' then _ else pure none) =
        simulateQ (tagFwd (O := O) f) (if Ans (Sum.inl g) x y' then _ else pure none)
      by_cases hA : Ans (Sum.inl g) x y'
      · simp only [hA, ↓reduceIte]; exact ih y
      · simp only [hA, ↓reduceIte, simulateQ_pure]
    · let g_dst : (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).Tag :=
        Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)
      have hL := (congrArg (fun z => (simulateQ (ansGuard _ Ans) z).run)
          (simulateQ_tagFwd_inr_mid f s hs x mx)).trans
        (run_simulateQ_ansGuard_inr Ans g_dst x _)
      have hR := (congrArg (simulateQ (tagFwd (O := O) f))
          (run_simulateQ_ansGuard_inr (ansLiftF f Ans) (Sum.inr (Sum.inl ⟨s, hs⟩)) x mx)).trans
        (simulateQ_tagFwd_inr_mid f s hs x _)
      refine hL.trans (Eq.trans (bind_congr fun y => ?_) hR.symm)
      let y' : ((reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).cod g_dst).denote := y
      change (if Ans g_dst x y' then _ else pure none) =
        simulateQ (tagFwd (O := O) f) (if Ans g_dst x y' then _ else pure none)
      by_cases hA : Ans g_dst x y'
      · simp only [hA, ↓reduceIte]; exact ih y
      · simp only [hA, ↓reduceIte, simulateQ_pure]
    · have hL := (congrArg (fun z => (simulateQ (ansGuard _ Ans) z).run) (simulateQ_tagFwd_inr_inr f g x mx)).trans
        (run_simulateQ_ansGuard_inr Ans (Sum.inr (Sum.inr g)) x _)
      have hR := (congrArg (simulateQ (tagFwd (O := O) f))
          (run_simulateQ_ansGuard_inr (ansLiftF f Ans) (Sum.inr (Sum.inr g)) x mx)).trans
        (simulateQ_tagFwd_inr_inr f g x _)
      refine hL.trans (Eq.trans (bind_congr fun y => ?_) hR.symm)
      let y' : ((reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f).cod
          (Sum.inr (Sum.inr g))).denote := y
      change (if Ans (Sum.inr (Sum.inr g)) x y' then _ else pure none) =
        simulateQ (tagFwd (O := O) f) (if Ans (Sum.inr (Sum.inr g)) x y' then _ else pure none)
      by_cases hA : Ans (Sum.inr (Sum.inr g)) x y'
      · simp only [hA, ↓reduceIte]; exact ih y
      · simp only [hA, ↓reduceIte, simulateQ_pure]

private theorem gsupp_tagFwd_eq
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 (Ans : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))
 {α : Type}
 (oa : OracleComp (unifSpec + wireSpec (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
 (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))) α) :
    gsupp (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f) Ans (simulateQ (tagFwd f) oa) =
      gsupp _ (ansLiftF f Ans) oa := by
  ext x
  dsimp only [gsupp]
  rw [Set.mem_ofPred, Set.mem_ofPred, ansGuard_tagFwd_run, support_tagFwd_eq]

private theorem ansLiftF_finiteAll
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 {Ans : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)}
 (hfin : GsuppFiniteAll (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f) Ans) :
    GsuppFiniteAll (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
      (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))
      (ansLiftF f Ans) := by
  intro α oa
  rw [← gsupp_tagFwd_eq f Ans oa]
  exact hfin (simulateQ (tagFwd f) oa)

private theorem wireCoins_tagFwd
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 {α : Type} (p : ProbComp α) :
    simulateQ (wireCoins (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)) p =
      simulateQ (tagFwd (O := O) f)
        (simulateQ (wireCoins (withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl
          (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl))) p) := by
  rw [← QueryImpl.simulateQ_compose]
  congr 1

private theorem wireEval_dropSamplePt_eq_tagFwd
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
      (hd : noSamp isSamplePt d = true) (ρ : Env Γ),
      wireEval (reSampC f (dropSamplePtC d hd)) ρ =
        simulateQ (tagFwd f)
          (wireEval (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ) := by
  have hIter : ∀ {t : Ty (sSig)} (g₁ : t.denote → OracleComp (unifSpec + wireSpec
        (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)) t.denote)
      (g₂ : t.denote → OracleComp (unifSpec + wireSpec _) t.denote),
      (∀ a, g₁ a = simulateQ (tagFwd f) (g₂ a)) →
      ∀ n a, ReductionDsl.iterM g₁ n a = simulateQ (tagFwd f) (ReductionDsl.iterM g₂ n a) := by
    intro t g₁ g₂ hg n
    induction n with
    | zero => intro _; simp [ReductionDsl.iterM]
    | succ n ih =>
      intro a; simp only [ReductionDsl.iterM, hg a, simulateQ_bind]; exact bind_congr ih
  have hFind : ∀ {t : Ty (sSig)} (p₁ : t.denote → OracleComp _ Bool) (p₂ : t.denote → OracleComp _ Bool),
      (∀ x, p₁ x = simulateQ (tagFwd f) (p₂ x)) →
      ∀ xs, ReductionDsl.findML p₁ xs = simulateQ (tagFwd f) (ReductionDsl.findML p₂ xs) := by
    intro t p₁ p₂ hp xs
    induction xs with
    | nil => simp [ReductionDsl.findML]
    | cons x xs ih =>
      simp only [ReductionDsl.findML, hp x, simulateQ_bind]
      refine bind_congr fun b => ?_; cases b <;> simp [ih]
  have hAny : ∀ {t : Ty (sSig)} (p₁ : t.denote → OracleComp _ Bool) (p₂ : t.denote → OracleComp _ Bool),
      (∀ x, p₁ x = simulateQ (tagFwd f) (p₂ x)) →
      ∀ xs, ReductionDsl.anyML p₁ xs = simulateQ (tagFwd f) (ReductionDsl.anyML p₂ xs) := by
    intro t p₁ p₂ hp xs
    induction xs with
    | nil => simp [ReductionDsl.anyML]
    | cons x xs ih =>
      simp only [ReductionDsl.anyML, hp x, simulateQ_bind]
      refine bind_congr fun b => ?_; cases b <;> simp [ih]
  have hMap : ∀ {t u : Ty (sSig)} (g₁ : t.denote → OracleComp _ u.denote) (g₂ : t.denote → OracleComp _ u.denote),
      (∀ x, g₁ x = simulateQ (tagFwd f) (g₂ x)) →
      ∀ xs, ReductionDsl.mapML g₁ xs = simulateQ (tagFwd f) (ReductionDsl.mapML g₂ xs) := by
    intro t u g₁ g₂ hg xs
    induction xs with
    | nil => simp [ReductionDsl.mapML]
    | cons x xs ih =>
      simp only [ReductionDsl.mapML, hg x, simulateQ_bind]
      exact bind_congr fun _ => by simp [ih]
  have hCfm : ∀ {t : Ty (sSig)} (p₁ : t.denote → OracleComp _ Bool) (p₂ : t.denote → OracleComp _ Bool)
      (mk : t.denote → t.denote),
      (∀ x, p₁ x = simulateQ (tagFwd f) (p₂ x)) →
      ∀ xs, ReductionDsl.consumeFirstML p₁ mk xs =
        simulateQ (tagFwd f) (ReductionDsl.consumeFirstML p₂ mk xs) := by
    intro t p₁ p₂ mk hp xs
    induction xs with
    | nil => simp [ReductionDsl.consumeFirstML]
    | cons x xs ih =>
      simp only [ReductionDsl.consumeFirstML, hp x, simulateQ_bind]
      refine bind_congr fun b => ?_
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ih, simulateQ_bind]
        exact bind_congr fun _ => by simp
      · simp
  have hFold : ∀ {t u : Ty (sSig)} (g₁ : t.denote → u.denote → OracleComp _ u.denote)
      (g₂ : t.denote → u.denote → OracleComp _ u.denote),
      (∀ x acc, g₁ x acc = simulateQ (tagFwd f) (g₂ x acc)) →
      ∀ xs z0, ReductionDsl.foldML g₁ z0 xs = simulateQ (tagFwd f) (ReductionDsl.foldML g₂ z0 xs) := by
    intro t u g₁ g₂ hg xs
    induction xs with
    | nil => intro _; simp [ReductionDsl.foldML]
    | cons x xs ih =>
      intro z0; simp only [ReductionDsl.foldML, hg x z0, simulateQ_bind]; exact bind_congr ih
  intro Γ t d
  induction d with
  | ret _ => intros; simp [dropSamplePtC, reSampC, toLiftF, wireEval]
  | query g e =>
    intro _ ρ
    rcases g with g | (⟨s, hs⟩ | g)
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd f) (Sum.inr ⟨Sum.inl g, e.eval ρ⟩)).symm
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd f)
        (Sum.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl _ stbl s).trans hs⟩), e.eval ρ⟩)).symm
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd f) (Sum.inr ⟨Sum.inr (Sum.inr g), e.eval ρ⟩)).symm
  | sample s e =>
    intro hd ρ
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact wireCoins_tagFwd f _
    · exact wireCoins_tagFwd f _
    · exact wireCoins_tagFwd f _
    · exact wireCoins_tagFwd f _
    · exact wireCoins_tagFwd f _
    · exact nomatch hd
  | bind c k ihc ihk =>
    intro hd ρ
    simp only [dropSamplePtC, reSampC, toLiftF, wireEval, ihc _ ρ, simulateQ_bind]
    exact bind_congr fun x => ihk _ (.cons x ρ)
  | ite b c d ihc ihd =>
    intro hd ρ
    simp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    split_ifs <;> [exact ihc _ ρ; exact ihd _ ρ]
  | caseOpt e n s ihn ihs =>
    intro hd ρ
    simp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ _]
  | caseSum e l r ihl ihr =>
    intro hd ρ
    simp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    cases e.eval ρ <;> [exact ihl _ _; exact ihr _ _]
  | iter n e body ih =>
    intro hd ρ; exact hIter _ _ (fun a => ih hd (.cons a ρ)) n (e.eval ρ)
  | findM K l p ih =>
    intro hd ρ; exact hFind _ _ (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | anyM K l p ih =>
    intro hd ρ; exact hAny _ _ (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | mapM K l g ih =>
    intro hd ρ; exact hMap _ _ (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l p mk ih =>
    intro hd ρ
    exact hCfm _ _ (fun x => mk.eval (.cons x ρ)) (fun x => ih hd (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z g ih =>
    intro hd ρ
    exact hFold _ _ (fun x acc => ih hd (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)

private theorem compFitsW_dropSamplePt_iff_toLiftF {w : ℕ}
 (enc : (b : (sSig).Base) → (sSig).den b → List Bool)
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 (Ans : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
      (hd : noSamp isSamplePt d = true) (ρ : Env Γ),
      compFitsW w enc Ans (reSampC f (dropSamplePtC d hd)) ρ ↔
        compFitsW w enc (ansLiftF f Ans)
          (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ := by
  intro Γ t d
  induction d with
  | ret _ => intros; exact Iff.rfl
  | query g e =>
    intro _ _
    rcases g with g | (⟨s, hs⟩ | g) <;> exact Iff.rfl
  | sample s _ =>
    intro hd _
    rcases s with _ | _ | (_ | _ | _ | _)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact nomatch hd
  | bind c k ihc ihk =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    rw [wireEval_dropSamplePt_eq_tagFwd f c (Bool.and_eq_true_iff.mp hd).1 ρ, gsupp_tagFwd_eq f Ans]
    exact and_congr (ihc _ ρ)
      (forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ => ihk _ (.cons x ρ))
  | ite b c d ihc ihd =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    refine and_congr_right fun _ => ?_
    split_ifs <;> [exact ihc _ ρ; exact ihd _ ρ]
  | caseOpt e n s ihn ihs =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    refine and_congr_right fun _ => ?_
    cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ _]
  | caseSum e l r ihl ihr =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    refine and_congr_right fun _ => ?_
    cases e.eval ρ <;> [exact ihl _ _; exact ihr _ _]
  | iter n e body ih =>
    intro hd ρ
    have hIt : ∀ j, gsupp _ Ans
        (ReductionDsl.iterM (fun a => wireEval (reSampC f (dropSamplePtC body hd)) (.cons a ρ)) j (e.eval ρ)) =
      gsupp _ (ansLiftF f Ans)
        (ReductionDsl.iterM (fun a => wireEval (toLiftF _ Emb tbl stbl body) (.cons a ρ))
          j (e.eval ρ)) := fun j => by
      have hw := wireEval_dropSamplePt_eq_tagFwd f (.iter j e body) hd ρ
      dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval] at hw
      rw [hw, gsupp_tagFwd_eq f Ans]
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    simp only [hIt, ih hd]
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    simp only [ih hd]
  | consumeFirstM K l p mk ih =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    simp only [ih hd]
  | foldM K l z g ih =>
    intro hd ρ
    have hFl : ∀ j, gsupp _ Ans (ReductionDsl.foldML
          (fun x acc => wireEval (reSampC f (dropSamplePtC g hd)) (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take j)) =
      gsupp _ (ansLiftF f Ans)
        (ReductionDsl.foldML (fun x acc => wireEval (toLiftF _ Emb tbl stbl g) (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take j)) := fun j => by
      have hw := wireEval_dropSamplePt_eq_tagFwd f (.foldM j (.take (.nat j) l) z g) hd ρ
      dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval, Expr.eval] at hw
      simp only [List.take_take, min_self] at hw
      rw [hw, gsupp_tagFwd_eq f Ans]
    dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    simp only [hFl, ih hd]

private theorem exactX_dropSamplePt_eq_toLiftF
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
 (Ans : AnsPred (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f))
 (E : ExtCode O)
 (EC : ExtCodeC O (reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f)) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
      (hd : noSamp isSamplePt d = true) (ρ : Env Γ),
      exactX Ans E EC (reSampC f (dropSamplePtC d hd)) ρ =
        exactX (ansLiftF f Ans) E (liftPtEC' f EC)
          (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ := by
  intro Γ t d
  induction d with
  | ret _ => intros; rfl
  | query g _ =>
    intro _ _
    rcases g with g | (⟨s, hs⟩ | g) <;> rfl
  | sample s _ =>
    intro hd _
    rcases s with _ | _ | (_ | _ | _ | _)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact nomatch hd
  | bind c k ihc ihk =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    rw [ihc _ ρ, wireEval_dropSamplePt_eq_tagFwd f c (Bool.and_eq_true_iff.mp hd).1 ρ, gsupp_tagFwd_eq f Ans]
    simp only [ihk]
  | ite _ c d ihc ihd =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    rw [ihc _ ρ, ihd _ ρ]
  | caseOpt e n s ihn ihs =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    cases e.eval ρ <;> simp only [Option.elim_none, Option.elim_some, ihn _ ρ, ihs]
  | caseSum e l r ihl ihr =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    cases e.eval ρ <;> simp only [Sum.elim_inl, Sum.elim_inr, ihl, ihr]
  | iter n e body ih =>
    intro hd ρ
    have hIt : ∀ j, gsupp _ Ans
        (ReductionDsl.iterM (fun a => wireEval (reSampC f (dropSamplePtC body hd)) (.cons a ρ)) j (e.eval ρ)) =
      gsupp _ (ansLiftF f Ans)
        (ReductionDsl.iterM (fun a => wireEval (toLiftF _ Emb tbl stbl body) (.cons a ρ))
          j (e.eval ρ)) := fun j => by
      have hw := wireEval_dropSamplePt_eq_tagFwd f (.iter j e body) hd ρ
      dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval] at hw
      rw [hw, gsupp_tagFwd_eq f Ans]
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    simp only [hIt, ih hd]
  | findM K l p ih | anyM K l p ih | mapM K l p ih =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    simp only [ih hd]
  | consumeFirstM K l p mk ih =>
    intro hd ρ
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    simp only [ih hd]
  | foldM K l z g ih =>
    intro hd ρ
    have hFl : ∀ j, gsupp _ Ans (ReductionDsl.foldML
          (fun x acc => wireEval (reSampC f (dropSamplePtC g hd)) (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take j)) =
      gsupp _ (ansLiftF f Ans)
        (ReductionDsl.foldML (fun x acc => wireEval (toLiftF _ Emb tbl stbl g) (.cons x (.cons acc ρ)))
          (z.eval ρ) ((l.eval ρ).take j)) := fun j => by
      have hw := wireEval_dropSamplePt_eq_tagFwd f (.foldM j (.take (.nat j) l) z g) hd ρ
      dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval, Expr.eval] at hw
      simp only [List.take_take, min_self] at hw
      rw [hw, gsupp_tagFwd_eq f Ans]
    dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    simp only [hFl, ih hd]

private theorem compNodes_dropSamplePt_eq_toLiftF
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
 {stbl : SampQTbl (withAtomicSmp I₀) T'}
 (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
      (hd : noSamp isSamplePt d = true),
      compNodes (reSampC f (dropSamplePtC d hd)) =
        compNodes (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) := by
  intro Γ t d
  induction d with
  | ret _ => intros; rfl
  | query g _ =>
    intro _; rcases g with g | (⟨s, hs⟩ | g) <;> rfl
  | sample s _ =>
    intro hd
    rcases s with _ | _ | (_ | _ | _ | _)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact nomatch hd
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro hd; simp only [dropSamplePtC, reSampC, toLiftF, compNodes, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
    intro hd; simp only [dropSamplePtC, reSampC, toLiftF, compNodes, ih hd]

private theorem cost_toLiftF_eq
 {O : Ops (sSig)} {ι' : Type} {T' : OracleSpec ι'}
 {I₀ : Iface (sSig) T} (fPt : SampFn (withAtomicSmp I₀))
 (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T') :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t),
      (toLiftF fPt Emb tbl stbl d).cost = d.cost := by
  intro Γ t d
  induction d with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with g | (⟨s, hs⟩ | g) <;> rfl
  | _ => simp only [toLiftF, Comp.cost, *]

omit [SampleableType Pt] in
private theorem maxLIdsC_reSampC_eq {O : Ops (sSig)}
 {I : Iface (sSig) T} (f : SampFn I) :
    ∀ {Γ : List (Ty (sSig))} {t : Ty (sSig)} (c : Comp (dynExtOps O) I Γ t),
      maxLIdsC (reSampC f c) = maxLIdsC c := by
  intro Γ t c
  induction c <;> simp only [reSampC, maxLIdsC, *] <;> rfl

end AutoVars

end DropSamplePtBridge

/-! ## §3. Unified `liftReC` Transfers for `elimDynComp` (`noLIdsC = true`) -/

section LiftReElimDyn

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)

local notation "sEnc" => aEnc ℓ Pt

private theorem liftReC_elimDynComp_transfers (hWin : RAMWordWindow w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t)
    (hno : noLIdsC c = true) :
    let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let c_elim := liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp LiftF c)
    let c_inst := liftReC C K Dh encPt encT decT lam I hw0 (instDynComp LiftF idA idB c)
    (∀ ρ : Env Γ, wireEval c_elim (appendEnv ρ (.cons (idA, idB) .nil)) = wireEval c_inst ρ) ∧
    (∀ ρ : Env Γ, compFitsW w (sEnc) Ans c_inst ρ →
      compFitsW w (sEnc) Ans c_elim (appendEnv ρ (.cons (idA, idB) .nil))) ∧
    (∀ ρ : Env Γ, exactX Ans E_sess EC_re c_elim (appendEnv ρ (.cons (idA, idB) .nil)) ≤
      exactX Ans E_sess EC_re c_inst ρ) ∧
    compNodes c_elim ≤ 9 * compNodes c_inst ∧
    c_elim.cost ≤ c_inst.cost := by
  intro LiftF f E_sess EC_re c_elim c_inst
  let L_s := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let emb := pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt W I
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let fPt : SampFn (withAtomicSmp I) := extPtSampFn (I₀ := I) f
  let I_f := reSampI (withAtomicSmp I) fPt
  let stbl_f := reSampStbl fPt stbl
  let c_sess := inlOpsExtC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsExtC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
      (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c)
  let c_f : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I_f Γ t := reSampC fPt c_sess
  have hmax0 : maxLIdsC c_f = 0 := by
    rw [maxLIdsC_reSampC_eq]
    apply maxLIdsC_eq_zero_of_noLIds
    rw [noLIdsC_inlOpsExtC, noLIdsC_inlOpsExtC]
    exact hno
  have hTbl : ∀ p, (tbl (emb.toOp p)).isSome = false := fun _ => rfl
  have hfin_f : GsuppFiniteAll _ (ansLiftF f Ans) := ansLiftF_finiteAll f hfin
  have hElimEq : toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I) Emb tbl stbl
        (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))) =
      liftC I_f Emb tbl stbl_f (elimDynComp L_s c_f) := by
    rw [fig8ToSess_elimDynComp K decT c, toLiftF_liftC, reSampC_elimDynComp]
  have hInstEq : toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I) Emb tbl stbl
        (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))) =
      liftC I_f Emb tbl stbl_f (instDynComp L_s idA idB c_f) := by
    rw [fig8ToSess_instDynComp K decT idA idB c, toLiftF_liftC, reSampC_instDynComp]
  let d_elim := liftC (withAtomicSmp I) Emb tbl stbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let hd_elim := noSamplePt_liftC W I tbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let d_inst := liftC (withAtomicSmp I) Emb tbl stbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  let hd_inst := noSamplePt_liftC W I tbl
    (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  have hc_elim : c_elim = reSampC f (dropSamplePtC (J := J) d_elim hd_elim) := rfl
  have hc_inst : c_inst = reSampC f (dropSamplePtC (J := J) d_inst hd_inst) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ρ
    rw [hc_elim, hc_inst, wireEval_dropSamplePt_eq_tagFwd f d_elim hd_elim _,
      wireEval_dropSamplePt_eq_tagFwd f d_inst hd_inst _,
      hElimEq, hInstEq,
      wireEval_liftC_elimDynComp_eq emb I_f Emb tbl stbl_f hTbl idA idB c_f ρ]
  · intro ρ hfit
    rw [hc_inst, compFitsW_dropSamplePt_iff_toLiftF (sEnc) f Ans d_inst hd_inst ρ, hInstEq] at hfit
    rw [hc_elim, compFitsW_dropSamplePt_iff_toLiftF (sEnc) f Ans d_elim hd_elim _, hElimEq]
    exact compFitsW_liftC_elimDynComp emb hWin I_f Emb tbl stbl_f hTbl (ansLiftF f Ans) idA idB c_f ρ hfit
  · intro ρ
    rw [hc_elim, hc_inst, exactX_dropSamplePt_eq_toLiftF f Ans E_sess EC_re d_elim hd_elim _,
      exactX_dropSamplePt_eq_toLiftF f Ans E_sess EC_re d_inst hd_inst _,
      hElimEq, hInstEq]
    have hle := exactX_liftC_elimDynComp_le emb I_f Emb tbl stbl_f hTbl (ansLiftF f Ans) hfin_f
      E_sess (liftPtEC' f EC_re) idA idB c_f ρ
    rw [hmax0, Nat.mul_zero, Nat.add_zero] at hle
    exact hle
  · rw [hc_elim, hc_inst, compNodes_dropSamplePt_eq_toLiftF f d_elim hd_elim,
      compNodes_dropSamplePt_eq_toLiftF f d_inst hd_inst,
      hElimEq, hInstEq]
    exact compNodes_liftC_elimDynComp_le emb I_f Emb tbl stbl_f hTbl idA idB c_f
  · rw [hc_elim, hc_inst, cost_reSampC, cost_reSampC,
      dropSamplePtC_cost (J := J) d_elim hd_elim, dropSamplePtC_cost (J := J) d_inst hd_inst,
      ← cost_toLiftF_eq fPt Emb tbl stbl d_elim,
      ← cost_toLiftF_eq fPt Emb tbl stbl d_inst,
      hElimEq, hInstEq]
    have hle := cost_liftC_elimDynComp_le emb I_f Emb tbl stbl_f hTbl idA idB c_f
    rw [hmax0, Nat.mul_zero, Nat.add_zero] at hle
    exact hle

end LiftReElimDyn

/-! ## §4. Phase Wrappers, Echo Evaluation, Query Equalities, & Generic `DFSimPkg → NatCodecHolesRB` -/

private theorem dynFsNodes_fits7 : 7 * (9 * (32 * fig8SrcNodes) + 32) + 4 ≤ 2 ^ 36 := by
  simp only [fig8SrcNodes]; norm_num


section AutoVars

variable {ℓ : ℕ} {Pt : Type}

local notation "sSig" => atomicSig ℓ Pt

private theorem expr_renameM_cost {O : Ops (sSig)} : ∀ {Γ Δ : List (Ty (sSig))} {u : Ty (sSig)}
      (ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v) (e : Expr O Γ u),
      (e.renameM ξ).cost = e.cost := by
  intro Γ Δ u ξ e
  induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]

private theorem comp_renameM_cost {O : Ops (sSig)}
 {ι : Type} {T : OracleSpec ι} {I : Iface (sSig) T} :
    ∀ {Γ Δ : List (Ty (sSig))} {u : Ty (sSig)} (ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v) (cm : Comp O I Γ u),
      (cm.renameM ξ).cost = cm.cost := by
  intro Γ Δ u ξ cm
  induction cm generalizing Δ <;> simp only [Comp.renameM, Comp.cost, expr_renameM_cost, *]

end AutoVars


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "lRC" => liftReC C K Dh encPt encT decT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem liftReC_ret_fst_v0
 (hw0 : 0 < w)
 {a b : Ty (sSig)} {Γ : List (Ty (sSig))} :
    lRC I hw0 (Comp.ret (Γ := Ty.prod a b :: Γ) (.fst .v0)) = .ret (.fst .v0) := rfl

private theorem liftReC_ret_snd_v0
 (hw0 : 0 < w)
 {a b : Ty (sSig)} {Γ : List (Ty (sSig))} :
    lRC I hw0 (Comp.ret (Γ := Ty.prod a b :: Γ) (.snd .v0)) = .ret (.snd .v0) := rfl

private theorem liftReC_ret_snd_v1
 (hw0 : 0 < w)
 {u₀ a b : Ty (sSig)} {Γ : List (Ty (sSig))} :
    lRC I hw0 (Comp.ret (Γ := u₀ :: Ty.prod a b :: Γ) (.snd .v1)) = .ret (.snd .v1) := rfl

private theorem liftReC_ret_v2
 (hw0 : 0 < w)
 {u₀ u₁ a : Ty (sSig)} {Γ : List (Ty (sSig))} :
    lRC I hw0 (Comp.ret (Γ := u₀ :: u₁ :: a :: Γ) .v2) = .ret .v2 := rfl

private theorem liftReC_ret_fst_v2
 (hw0 : 0 < w)
 {u₀ u₁ a b : Ty (sSig)} {Γ : List (Ty (sSig))} :
    lRC I hw0 (Comp.ret (Γ := u₀ :: u₁ :: Ty.prod a b :: Γ) (.fst .v2)) = .ret (.fst .v2) := rfl

private theorem liftReC_ret_pair2
 (hw0 : 0 < w)
 {a b u₁ c : Ty (sSig)} {Γ : List (Ty (sSig))} :
    lRC I hw0 (Comp.ret (Γ := Ty.prod a b :: u₁ :: c :: Γ) (.pair (.fst .v0) (.pair (.snd .v0) .v2))) =
      .ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)) := rfl

private theorem liftReC_ret_pair3
 (hw0 : 0 < w)
 {a b u₁ u₂ c : Ty (sSig)} {Γ : List (Ty (sSig))} :
    lRC I hw0 (Comp.ret (Γ := Ty.prod a b :: u₁ :: u₂ :: c :: Γ) (.pair (.fst .v0) (.pair (.snd .v0) .v3))) =
      .ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)) := rfl

end AutoVars

section WrapPhases

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
  {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}

private def wrapInit {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    Comp O J [dynInTy .unit] (Ty.prod .unit (Ty.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1))
    (.bind (c.renameM ren2) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))

private def wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    Comp O J [Ty.prod σ (IdsT ℓ Pt), Q] (Ty.prod R (Ty.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2))
    (.bind (c.renameM ren3) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))

private def wrapFin {σ : Ty (atomicSig ℓ Pt)}
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) : Comp O J [Ty.prod σ (IdsT ℓ Pt), .bool] .bool :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (c.renameM ren3)))

private theorem compNodes_wrapInit {σ : Ty (atomicSig ℓ Pt)} (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    compNodes (wrapInit c) ≤ compNodes c + 32 := by
  dsimp only [wrapInit, dynInTy, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]
  rw [compNodes_renameM]; omega

private theorem compNodes_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)} (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    compNodes (wrapHdl c) ≤ compNodes c + 32 := by
  dsimp only [wrapHdl, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]
  rw [compNodes_renameM]; omega

private theorem compNodes_wrapFin {σ : Ty (atomicSig ℓ Pt)} (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) :
    compNodes (wrapFin c) ≤ compNodes c + 32 := by
  dsimp only [wrapFin, compNodes, exprNodes, Expr.v0, Expr.v2]
  rw [compNodes_renameM]; omega

private theorem cost_wrapInit {σ : Ty (atomicSig ℓ Pt)} (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    (wrapInit c).cost ≤ c.cost + 32 := by
  dsimp only [wrapInit, dynInTy, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]
  rw [comp_renameM_cost]; omega

private theorem cost_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)} (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    (wrapHdl c).cost ≤ c.cost + 32 := by
  dsimp only [wrapHdl, Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3]
  rw [comp_renameM_cost]; omega

private theorem cost_wrapFin {σ : Ty (atomicSig ℓ Pt)} (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) :
    (wrapFin c).cost ≤ c.cost + 32 := by
  dsimp only [wrapFin, Comp.cost, Expr.cost, Expr.v0, Expr.v2]
  rw [comp_renameM_cost]; omega

private theorem ren2_get (idA idB : IdentityKey) (ρTail : Env [dynInTy (ℓ := ℓ) (Pt := Pt) .unit])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [.unit, IdsT ℓ Pt] u) :
    (Env.cons () (.cons (idA, idB) ρTail)).get (ren2 v) =
      (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | v⟩
  · rfl
  · rfl
  · exact nomatch v

private theorem ren3_get {σ bTy : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (s₀ : σ.denote) (qv : bTy.denote) (ρTail : Env [Ty.prod σ (IdsT ℓ Pt), bTy])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [σ, bTy, IdsT ℓ Pt] u) :
    (Env.cons s₀ (.cons qv (.cons (idA, idB) ρTail))).get (ren3 v) =
      (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | ⟨_ | v⟩⟩
  · rfl
  · rfl
  · rfl
  · exact nomatch v

private theorem env_get_zero {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem wireEval_wrapInit {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    wireEval (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) =
      (wireEval c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) >>=
        fun v => pure (v.1, (v.2, (idA, idB)))) := by
  simp only [wrapInit, wireEval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ, pure_bind]
  rw [wireEval_renameM_eq ren2 c (ren2_get idA idB _)]

private theorem wireEval_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote) : wireEval (wrapHdl c)
        (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) =
      (wireEval c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)) >>=
        fun v => pure (v.1, (v.2, (idA, idB)))) := by
  simp only [wrapHdl, wireEval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, env_get_zero, env_get_succ, pure_bind]
  rw [wireEval_renameM_eq ren3 c (ren3_get idA idB s₀ qv _)]

private theorem compFitsW_wrapInit {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ))
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)))
    (hOut : ∀ v ∈ gsupp J Ans (wireEval c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil))),
      ValFitsW w (aEnc ℓ Pt) σ v.2) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapInit c)
      (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) := by
  have hIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := valFitsW_idsT hw9 idA idB
  dsimp only [wrapInit, compFitsW, exprFitsW]
  refine ⟨trivial, fun x₁ hx₁ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hx₁
  cases mem_gsupp_pure hx₁
  refine ⟨hIds, trivial, fun x₂ hx₂ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hx₂
  cases mem_gsupp_pure hx₂
  refine ⟨trivial, ?_, fun v hv => ?_⟩
  · rwa [compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren2 c (ren2_get idA idB _)]
  · rw [wireEval_renameM_eq ren2 c (ren2_get idA idB _)] at hv
    dsimp only [Expr.eval, Expr.v0, Expr.v2]
    exact ⟨⟨trivial, hOut v hv⟩, ⟨trivial, trivial, trivial⟩⟩

private theorem compFitsW_wrapHdl {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J)
    {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote)
    (hsVal : ValFitsW w (aEnc ℓ Pt) σ s₀) (hqVal : ValFitsW w (aEnc ℓ Pt) Q qv) (hc : compFitsW w (aEnc ℓ Pt) Ans c
      (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)))
    (hOut : ∀ v ∈ gsupp J Ans (wireEval c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil))),
      ValFitsW w (aEnc ℓ Pt) (Ty.prod R σ) v) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapHdl c)
      (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) := by
  have hIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := valFitsW_idsT hw9 idA idB
  dsimp only [wrapHdl, compFitsW, exprFitsW]
  refine ⟨trivial, fun x₁ hx₁ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hx₁
  cases mem_gsupp_pure hx₁
  refine ⟨hIds, trivial, fun x₂ hx₂ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₂
  cases mem_gsupp_pure hx₂
  refine ⟨hqVal, trivial, fun x₃ hx₃ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₃
  cases mem_gsupp_pure hx₃
  refine ⟨hsVal, ?_, fun v hv => ?_⟩
  · rwa [compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren3 c (ren3_get idA idB s₀ qv _)]
  · rw [wireEval_renameM_eq ren3 c (ren3_get idA idB s₀ qv _)] at hv
    dsimp only [Expr.eval, Expr.v0, Expr.v3]
    exact ⟨hOut v hv, ⟨trivial, trivial, trivial⟩⟩

private theorem compFitsW_wrapFin {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) (s₀ : σ.denote) (b : Bool) (hsVal : ValFitsW w (aEnc ℓ Pt) σ s₀)
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapFin c)
      (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)) := by
  have hIds : ValFitsW w (aEnc ℓ Pt) (IdsT ℓ Pt) (idA, idB) := valFitsW_idsT hw9 idA idB
  dsimp only [wrapFin, compFitsW, exprFitsW]
  refine ⟨trivial, fun x₁ hx₁ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hx₁
  cases mem_gsupp_pure hx₁
  refine ⟨hIds, trivial, fun x₂ hx₂ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₂
  cases mem_gsupp_pure hx₂
  refine ⟨trivial, trivial, fun x₃ hx₃ => ?_⟩
  simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₃
  cases mem_gsupp_pure hx₃
  refine ⟨hsVal, ?_⟩
  rwa [compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren3 c (ren3_get idA idB s₀ b _)]

private theorem exactX_bind_ret_zero (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (e : Expr O Γ a) (k : Comp O J (a :: Γ) u) (ρ : Env Γ) (he : exprExtra E e ρ = 0) :
    exactX Ans E EC (.bind (.ret e) k) ρ ≤ exactX Ans E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX]
  rw [he, Nat.zero_add]
  refine nat_sSup_le ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [wireEval] at hx
  cases mem_gsupp_pure hx
  exact le_rfl

private theorem exactX_bind_ret_tail_zero (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (c : Comp O J Γ a) (e : Expr O (a :: Γ) u) (ρ : Env Γ) (he : ∀ x, exprExtra E e (.cons x ρ) = 0) :
    exactX Ans E EC (.bind c (.ret e)) ρ ≤ exactX Ans E EC c ρ := by
  have hsup0 : sSup ((fun x => exprExtra E e (.cons x ρ)) '' gsupp J Ans (wireEval c ρ)) ≤ 0 := by
    refine nat_sSup_le ?_
    rintro _ ⟨x, _, rfl⟩
    exact (he x).le
  dsimp only [exactX]
  omega

private theorem exactX_wrapInit_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    exactX Ans E EC (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) ≤
      exactX Ans E EC c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] := Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil
  dsimp only [wrapInit]
  refine (exactX_bind_ret_zero Ans E EC (.fst .v0) _ ρ0 rfl).trans ?_
  refine (exactX_bind_ret_zero Ans E EC (.snd .v1) _ _ rfl).trans ?_
  dsimp only [ρ0]
  simp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
  refine (exactX_bind_ret_tail_zero Ans E EC _ _ _ (fun _ => rfl)).trans ?_
  rw [exactX_renameM_eq Ans E EC ren2 c (ren2_get idA idB ρ0)]

private theorem exactX_wrapHdl_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote) : exactX Ans E EC (wrapHdl c)
        (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) ≤
      exactX Ans E EC c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [Ty.prod σ (IdsT ℓ Pt), Q] :=
    Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)
  dsimp only [wrapHdl]
  refine (exactX_bind_ret_zero Ans E EC (.snd .v0) _ ρ0 rfl).trans ?_
  refine (exactX_bind_ret_zero Ans E EC .v2 _ _ rfl).trans ?_
  refine (exactX_bind_ret_zero Ans E EC (.fst .v2) _ _ rfl).trans ?_
  dsimp only [ρ0]
  simp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
  refine (exactX_bind_ret_tail_zero Ans E EC _ _ _ (fun _ => rfl)).trans ?_
  rw [exactX_renameM_eq Ans E EC ren3 c (ren3_get idA idB s₀ qv ρ0)]

private theorem exactX_wrapFin_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) (s₀ : σ.denote) (b : Bool) : exactX Ans E EC (wrapFin c)
        (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)) ≤
      exactX Ans E EC c (appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [Ty.prod σ (IdsT ℓ Pt), .bool] :=
    Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)
  dsimp only [wrapFin]
  refine (exactX_bind_ret_zero Ans E EC (.snd .v0) _ ρ0 rfl).trans ?_
  refine (exactX_bind_ret_zero Ans E EC .v2 _ _ rfl).trans ?_
  refine (exactX_bind_ret_zero Ans E EC (.fst .v2) _ _ rfl).trans ?_
  dsimp only [ρ0]
  simp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
  rw [exactX_renameM_eq Ans E EC ren3 c (ren3_get idA idB s₀ b ρ0)]

end WrapPhases


section AutoVars

variable {ℓ : ℕ} {w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lRC" => liftReC C K Dh encPt encT decT lam
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem reSampR_fig8DF_phases_eq_gen
 (hw0 : 0 < w)
 {rIn : Ty (sSig)}
 (R₀ : CostedReduction (aFig8Ops) (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) rIn .unit .bool .bool) :
    let f := sReFn hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
    R_re.init = lRC I hw0 R₀.init ∧
    R_re.handle = lRC I hw0 R₀.handle ∧
    R_re.finish = lRC I hw0 R₀.finish :=
  ⟨rfl, rfl, rfl⟩

private theorem elimDynRed_liftReC_phases_df_gen
 (hw0 : 0 < w)
 (R_ext : CostedReduction (dynExtOps (aFig8Ops))
 (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool) :
    let f := sReFn hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    R_re.init = wrapInit (lRC I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ∧
    R_re.handle = wrapHdl (lRC I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ∧
    R_re.finish = wrapFin (lRC I hw0
      (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) := by
  intro f R_re
  obtain ⟨hI, hH, hF⟩ := reSampR_fig8DF_phases_eq_gen (K := K) (decT := decT) hw0
    (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
  refine ⟨?_, ?_, ?_⟩
  · rw [hI]; dsimp only [elimDynRed, wrapInit]
    rw [liftReC_bind, liftReC_bind, liftReC_bind,
      liftReC_ret_fst_v0, liftReC_ret_snd_v1, liftReC_renameM, liftReC_ret_pair2]
  · rw [hH]; dsimp only [elimDynRed, wrapHdl]
    rw [liftReC_bind, liftReC_bind, liftReC_bind, liftReC_bind,
      liftReC_ret_snd_v0, liftReC_ret_v2, liftReC_ret_fst_v2, liftReC_renameM, liftReC_ret_pair3]
  · rw [hF]; dsimp only [elimDynRed, wrapFin]
    rw [liftReC_bind, liftReC_bind, liftReC_bind,
      liftReC_ret_snd_v0, liftReC_ret_v2, liftReC_ret_fst_v2, liftReC_renameM]

private theorem elimDynRed_liftReC_cost_le_df_gen
 (hw0 : 0 < w)
 (R_ext : CostedReduction (dynExtOps (aFig8Ops))
 (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool) :
    let f := sReFn hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    R_re.init.cost ≤ (lRC I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost + 32 ∧
    R_re.handle.cost ≤ (lRC I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost + 32 ∧
    R_re.finish.cost ≤
      (lRC I hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost + 32 := by
  intro f R_re
  obtain ⟨hPhI, hPhH, hPhF⟩ := elimDynRed_liftReC_phases_df_gen (K := K) (decT := decT) hw0 R_ext
  exact ⟨by rw [hPhI]; exact cost_wrapInit _, by rw [hPhH]; exact cost_wrapHdl _,
    by rw [hPhF]; exact cost_wrapFin _⟩

private theorem elimDynRed_outerHLay_gen {n : ℕ}
 (hWin : RAMWordWindow w)
 (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
 (hqc : QueryR 7 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
 (R_ext : CostedReduction (dynExtOps (aFig8Ops))
 (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
 (R_def : CostedReduction (aFig8Ops) (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
 (hInstDef : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext = R_def)
 (hI : compNodes (lRC I (pos_of_ramWordWindow hWin)
 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ≤
 9 * compNodes (lRC I (pos_of_ramWordWindow hWin)
 (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext.init)))
 (hH : compNodes (lRC I (pos_of_ramWordWindow hWin)
 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ≤
 9 * compNodes (lRC I (pos_of_ramWordWindow hWin)
 (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext.handle)))
 (hF : compNodes (lRC I (pos_of_ramWordWindow hWin)
 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) ≤
 9 * compNodes (lRC I (pos_of_ramWordWindow hWin)
 (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext.finish)))
 (hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
 compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sReFn hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  subst hInstDef
  intro hw0 f E_sess EC_re R_re
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0
    (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext)
  obtain ⟨hIdI, hIdH, hIdF⟩ := reSampR_fig8DF_phases_eq_gen (K := K) (decT := decT) hw0
    (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext)
  rw [hIdI] at hNI
  rw [hIdH] at hNH
  rw [hIdF] at hNF
  dsimp only [instDynRed] at hNI hNH hNF
  have hEI : compNodes (lRC I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ≤
        9 * (32 * fig8SrcNodes) :=
    hI.trans (Nat.mul_le_mul_left 9 (hNI.trans (Nat.mul_le_mul_left 32 hSrcDef.1)))
  have hEH : compNodes (lRC I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ≤
        9 * (32 * fig8SrcNodes) :=
    hH.trans (Nat.mul_le_mul_left 9 (hNH.trans (Nat.mul_le_mul_left 32 hSrcDef.2.1)))
  have hEF : compNodes (lRC I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) ≤
        9 * (32 * fig8SrcNodes) :=
    hF.trans (Nat.mul_le_mul_left 9 (hNF.trans (Nat.mul_le_mul_left 32 hSrcDef.2.2)))
  obtain ⟨hPhI, hPhH, hPhF⟩ := elimDynRed_liftReC_phases_df_gen (K := K) (decT := decT) hw0 R_ext
  have hIRen : compNodes R_re.init ≤ 9 * (32 * fig8SrcNodes) + 32 := by
    rw [hPhI]; exact (compNodes_wrapInit _).trans (Nat.add_le_add_right hEI 32)
  have hHRen : compNodes R_re.handle ≤ 9 * (32 * fig8SrcNodes) + 32 := by
    rw [hPhH]; exact (compNodes_wrapHdl _).trans (Nat.add_le_add_right hEH 32)
  have hFRen : compNodes R_re.finish ≤ 9 * (32 * fig8SrcNodes) + 32 := by
    rw [hPhF]; exact (compNodes_wrapFin _).trans (Nat.add_le_add_right hEF 32)
  exact outerHLay_of_nodes (n := n) (C_R := 7) (N := 9 * (32 * fig8SrcNodes) + 32)
    hWin le_rfl dynFsNodes_fits7 qc hqc
    (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext) ⟨hIRen, hHRen, hFRen⟩

end AutoVars

/-- Universal echo-finish `.eval` agreement for `elimDynRed`: replacing `.finish` by
`.ret (.var (.succ .zero))` on both `elimDynRed L R_ext` and `R_stat` (`= instDynRed L idA idB R_ext`)
yields identical `OracleComp`s on all adversaries `Z`. -/

private theorem elimDynRed_echoEval {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool)
    (R_stat : CostedReduction O I G Cd .unit .unit .bool .bool) (hInst : instDynRed L idA idB R_ext = R_stat) :
    ∀ Z,
      ({ σ := (elimDynRed L R_ext).σ, init := (elimDynRed L R_ext).init, handle := (elimDynRed L R_ext).handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd (dynInTy .unit) .unit .bool .bool).eval
          (fun _ => Z) ((idA, idB), ()) =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle, finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd .unit .unit .bool .bool).eval (fun _ => Z) () := by
  subst hInst
  intro Z
  let R_echo : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool :=
    { σ := R_ext.σ, init := R_ext.init, handle := R_ext.handle, finish := .ret (.var (.succ .zero)) }
  have hL :
      ({ σ := (elimDynRed L R_ext).σ, init := (elimDynRed L R_ext).init, handle := (elimDynRed L R_ext).handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd (dynInTy .unit) .unit .bool .bool).eval
          (fun _ => Z) ((idA, idB), ()) =
      (elimDynRed L R_echo).eval (fun _ => Z) ((idA, idB), ()) := by
    dsimp only [R_echo, elimDynRed, elimDynComp, elimDynExpr, wkBotVar,
      Comp.renameM, Expr.renameM, ren3, CostedReduction.eval, CostedReduction.impl,
      Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get]
    refine bind_congr fun _ => bind_congr fun _ => ?_
    simp only [pure_bind]
    rfl
  rw [hL, elimDynRed_eval L idA idB R_echo (fun _ => Z) ()]
  rfl

private theorem comp_renameM_queries {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (c : Comp O' I Γ t) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ) :
    (c.renameM ξ).queries wQ wsQ = c.queries wQ wsQ := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]


section AutoVars

variable {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι}

local notation "sSig" => atomicSig ℓ Pt

private theorem elimDynComp_queries_eq {O : Ops (sSig)}
 (L : PureOpLift ℓ Pt O) {I : Iface (sSig) T}
 (idA idB : IdentityKey) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
 {Γ : List (Ty (sSig))} {t : Ty (sSig)}
 (c : Comp (dynExtOps O) I Γ t) :
    (elimDynComp L c).queries wQ wsQ = (instDynComp L idA idB c).queries wQ wsQ := by
  induction c <;> simp only [elimDynComp, instDynComp, Comp.queries, *]


/-- Exact per-phase unlifted query-count equality between `elimDynRed` and `instDynRed`. -/
theorem elimDynRed_phases_queries_eq {O : Ops (sSig)}
 (L : PureOpLift ℓ Pt O) {κ : Type} {I : Iface (sSig) T}
 {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {rIn aIn aOut out : Ty (sSig)}
 (idA idB : IdentityKey) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
 (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) :
    (elimDynRed L R).init.queries wQ wsQ = (instDynRed L idA idB R).init.queries wQ wsQ ∧
    (elimDynRed L R).handle.queries wQ wsQ = (instDynRed L idA idB R).handle.queries wQ wsQ ∧
    (elimDynRed L R).finish.queries wQ wsQ = (instDynRed L idA idB R).finish.queries wQ wsQ := by
  dsimp only [elimDynRed, instDynRed]
  simp only [Comp.queries, comp_renameM_queries, elimDynComp_queries_eq L idA idB wQ wsQ,
    Nat.zero_add, Nat.add_zero]
  exact ⟨ trivial, trivial, trivial ⟩

/-- Exact unlifted `totalQueries` equality between `elimDynRed` and `instDynRed` for any weights
`(wQ, wsQ)` and run fuel `qRun`. -/
theorem elimDynRed_totalQueries_eq {O : Ops (sSig)}
 (L : PureOpLift ℓ Pt O) {κ : Type} {I : Iface (sSig) T}
 {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {rIn aIn aOut out : Ty (sSig)}
 (idA idB : IdentityKey) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
 (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) (qRun : ℕ) :
    (elimDynRed L R).totalQueries wQ wsQ qRun = (instDynRed L idA idB R).totalQueries wQ wsQ qRun := by
  obtain ⟨hI, hH, hF⟩ := elimDynRed_phases_queries_eq L idA idB wQ wsQ R
  simp only [CostedReduction.totalQueries, hI, hH, hF]


end AutoVars

/-- Exact lifted `totalQueries` equality after `fig8ToSessOps` + `liftRed` on `sessTblL` / `ptStbl`
for any query weights `(wQ, wsQ)`. -/

theorem liftRed_fig8ToSessOps_elimDynRed_totalQueries_eq {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW κ : Type} {W : OracleSpec ιW}
    {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) G Cd rIn aIn aOut out)
    (wQ : (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)).Tag → ℕ)
    (wsQ : (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)).smp.Samp → ℕ)
    (qRun : ℕ) : (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext))).totalQueries
        wQ wsQ qRun =
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext))).totalQueries
        wQ wsQ qRun := by
  rw [fig8ToSessOps_elimDynRed K decT R_ext, fig8ToSessOps_instDynRed K decT idA idB R_ext]
  exact liftRed_elimDynRed_totalQueries_eq (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
    (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) (fun _ => rfl) idA idB wQ wsQ _ qRun


section AutoVars

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

local notation "sSig" => atomicSig ℓ Pt


omit [BitCodec Pt] in
/-- `1×` `wOpSamp` query bound for `fig8ToSessOps K decT R_dyn` (`R_dyn = elimDynRed ... R_ext`)
directly from the unlifted `totalCost` bound of `R_stat` (`= instDynRed ... idA idB R_ext`,
`0` wrapper drift and `0` `whnf` unfolding of `R_ext` or `R_stat`!). -/
private theorem elimDynRed_wOpSamp_le_of_totalCost
 [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
 {ιW κ : Type} {W : OracleSpec ιW}
 {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
 {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
 (I : Iface (sSig) (unifSpec + W))
 {G : OracleSpec κ} {Cd : GameCodec (sSig) G}
 {rIn aIn aOut out : Ty (sSig)}
 (idA idB : IdentityKey)
 (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
 (withAtomicSmp I) G Cd rIn aIn aOut out)
 (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
 (withAtomicSmp I) G Cd (dynInTy rIn) aIn aOut out)
 (hR_dyn : R_dyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
 (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out)
 (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_stat)
 {qRun c : ℕ}
 (hc : R_stat.totalCost qRun ≤ c) :
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT R_dyn)).totalQueries
        (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
        (fun _ => 0) qRun ≤ c := by
  subst hR_dyn
  subst hInst
  rw [liftRed_fig8ToSessOps_elimDynRed_totalQueries_eq K decT idA idB R_ext]
  refine (liftRed_totalQueries_wOpSamp_le_totalCost
    (fun o ho => atomicSessionOps_tabled_cost_pos (ℓ := ℓ) (Pt := Pt) (W := W) o ho)
    (fun s hs => by
      rcases s with _ | _ | (_ | _ | _ | _)
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · exact nomatch hs
      · simp [ReductionDsl.AtomicUnifBase.cost])
    (fig8ToSessOps K decT (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext)) qRun).trans ?_
  rw [fig8ToSessOps_totalCost]
  exact hc


/-- `Fig8ROutBound` and `Fig8DFROutBound` coincide on every response of `(fig8SmCodecDF ℓ Pt).R`. -/
theorem fig8ROutBound_iff_dfROutBound (w n q : ℕ)
 (r : (fig8SmCodecDF ℓ Pt).R.denote) :
    Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r ↔ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r := by
  rcases r with ct? | (rr? | st?) <;> exact Iff.rfl

end AutoVars

private theorem natCodecHolesRB_df_of_abstract_R_re {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (idA idB : IdentityKey) (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (Reach_dyn : ℕ → R_re.σ.denote → Prop) (hGen :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS)
    (hLayI : LayoutOK FB HB dst (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.init))
    (hLayS : LayoutOK FB HB dst (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.handle))
    (hLayF : LayoutOK FB HB dst (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.finish))
    (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB) (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔI : tD + (35 * R_re.init.cost + xI) ≤ Δ) (hΔS : tD + (35 * R_re.handle.cost + xS) ≤ Δ)
    (hΔF : tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (hXInit : ∃ XI, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.init XI ∧
      XI (.cons ((idA, idB), ()) .nil) ≤ xI)
    (hXStep : ∃ XS, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.handle XS ∧
      ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
        XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ xS)
    (hXFin : ∃ XF, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.finish XF ∧
      ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF)
    (hFitsInit : compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons ((idA, idB), ()) .nil))
    (hFitsStepFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)))
    (hFitsFinFree : ∀ k s b, k ≤ qFuel → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))
    (hOutDF : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp _ Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
        Fig8DFRMatch tq v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
    (hReachInit : ∀ v ∈ gsupp _ Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)), Reach_dyn qFuel v.2)
    (hReachStep : ∀ k s, k < qFuel → Reach_dyn (k + 1) s → ∀ tq, Q_in tq → ∀ v ∈ gsupp _ Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
      Reach_dyn k v.2) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
      35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in
      E_sess EC_re R_re cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
      Reach_dyn ((idA, idB), ()) qFuel := by
  intro hw0 f J_re BR E_sess EC_re cc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨XI, hXI, hbI⟩ := hXInit
  obtain ⟨XS, hXS, hbS⟩ := hXStep
  obtain ⟨XF, hXF, hbF⟩ := hXFin
  have htD_ge : w + 2 ^ 19 ≤ tD := by dsimp only [dfStepTD, sessQueryMaxF8] at htD; omega
  refine
    { hw0 := hw0, extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide), gen := fun _ _ => hGen,
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k tq _ s hk htq _ hR => hbS k tq s hk htq hR⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR => hbF k s b hk hR⟩
      layInit := hLayI
      layStep := hLayS
      layFin := hLayF
      width := hWidth
      ΔInit := hΔI
      ΔStep := hΔS
      ΔFin := hΔF
      desInit := ?_
      desStep := ?_
      desFin := ?_
      serInit := ?_
      serStep := ?_
      serFin := ?_
      fitsInit := hFitsInit
      fitsStep := fun k tq _ s hk htq _ hR => hFitsStepFree k tq s hk htq hR
      fitsFin := fun k _ s b hk _ hR => hFitsFinFree k s b hk hR
      reachInit := hReachInit
      reachStep := hReachStep }
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, rfl, ?_⟩
    · exact phaseDesCode_dynInUnit_desOK (spec := wireSpec J_re) hw0 hWin.1 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init R_re.init)
        1 HB tD htD_ge
        (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
        rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length, encode_unit_length]
      have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ()))
      rw [hlen] at hpk
      have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by have := hWin.1; omega)
      have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, TransducerWireSpec.withBridge, hlen]
        exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
      · simp only [advWire, nativeWire, TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs vR => ∃ tq : (Fig8DFG Pt ℓ).Domain,
      Q_in tq ∧ bs = BitCodec.encode tq ∧ vR = (fig8SmCodecDF ℓ Pt).qenc tq, ?_, ?_⟩
    · exact fig8SmDFCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).step R_re.handle)
        0 HB tD tS Q_in
        (fun tq htq => by
          obtain ⟨hnf, hlen⟩ := hQin tq htq
          have hfit : Fits w (BitCodec.encode tq).length := lt_of_le_of_lt hlen hQMaxFit
          have htB : 67 * (BitCodec.encode tq).length + w + 2124 ≤ tD := by
            have hm := Nat.mul_le_mul_left 67 hlen
            dsimp only [dfStepTD] at htD; omega
          exact ⟨hnf, hfit, htB⟩)
        (by omega)
        (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · intro tq htq
      obtain ⟨_, hlen⟩ := hQin tq htq
      have hpk := packBits_length_le hw0 (BitCodec.encode tq)
      refine ⟨⟨tq, htq, rfl, rfl⟩, ?_, ?_⟩
      · unfold Fits
        simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec, TransducerWireSpec.withBridge]
        exact lt_of_le_of_lt hlen hQMaxFit
      · simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec, TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
    · exact phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish)
        0 HB tD (by omega)
        (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode b)
      rw [encode_bool_length] at hpk
      have h2w : 2 ≤ 2 ^ w := Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
      have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, TransducerWireSpec.withBridge, encode_bool_length]
        omega
      · simp only [advWire, nativeWire, TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun _ r _ => by cases r; rfl⟩
    exact fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 (by omega)
      (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
        ((hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5)))
  · intro k tq s hk htq hR
    refine ⟨fun r => Fig8DFRMatch tq r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => hOutDF k tq s hk htq hR v hv,
      ?_, ?_⟩
    · exact fig8SmRSerCode_serNatOKP_outBound (spec := wireSpec J_re) hw0
        (fun r (h : Fig8DFRMatch tq r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r) => h.2)
        (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodecDF ℓ Pt).Q + 5)))
    · intro bs v hv hbs
      subst hbs
      exact fig8SmDFR_decR_eq_rdec hLawfulPt w tq v.1 (hOutDF k tq s hk htq hR v hv).1
  · intro _ _ _ _ _
    refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_, fun bs v _ hbs => ?_⟩
    · exact fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 htS_min
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)))
    · subst hbs
      exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v

/-- Generic zero-walk `DFSimPkg → NatCodecHolesRB + outMatch + InvN-free step/fin` assembly for
`elimDynRed` over abstract `(W, I, Ans, qc, Q_in)` and abstract phase computations
`(R_init, R_hdl, R_fin)` on `Fig8DFG Pt ℓ` / `dynFig8SmDFCodecCode` (mirrors
`Fig8DynFsAuthHoles.elimDynRed_to_natCodecHolesRB_with_outMatch` so `whnf` never unfolds
`reSampR` / `liftSessBaseRed` / `fig8ToSessOps` / `elimDynRed` / `dynBFsExt` / `dynBFsUExt`). -/
private theorem elimDynRed_dfSimPkg_to_natCodecHolesRB_with_outMatch {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (idA idB : IdentityKey) (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_init : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      [dynInTy .unit] (Ty.prod .unit (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_hdl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      [Ty.prod R_ext.σ (IdsT ℓ Pt), (fig8SmCodecDF ℓ Pt).Q]
      (Ty.prod (fig8SmCodecDF ℓ Pt).R (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_fin : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      [Ty.prod R_ext.σ (IdsT ℓ Pt), .bool] .bool)
    (hPh :
      let hw0 := pos_of_ramWordWindow hWin
      R_init = wrapInit (liftReC C K Dh encPt encT decT lam I hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ∧
      R_hdl = wrapHdl (liftReC C K Dh encPt encT decT lam I hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ∧
      R_fin = wrapFin (liftReC C K Dh encPt encT decT lam I hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)))
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_id)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc Q_in qFuel xI xS xF R_id)
    (hGen :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re
        (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
        { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc)) R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS) (hLay :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      LayoutOK FB HB dst (compReq E_sess EC_re R_init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_hdl) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_fin) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS)) (hΔOfCosts :
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost →
      tD + (35 * R_init.cost + xI) ≤ Δ ∧
      tD + (35 * R_hdl.cost + xS) ≤ Δ ∧
      tD + (35 * R_fin.cost + xF) ≤ Δ) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
      { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in
        E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧ ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  subst hInst
  intro hw0 f J_re BR E_sess EC_re R_re _cc
  have hw9 : 9 ≤ w := by have := hWin.1; omega
  obtain ⟨hNoI, hNoH, hNoF⟩ := hNo
  obtain ⟨hWI, hFI, hXI_le, _, hcI⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.init hNoI
  obtain ⟨hWH, hFH, hXH_le, _, hcH⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.handle hNoH
  obtain ⟨_, hFF, hXF_le, _, hcF⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.finish hNoF
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔOfCosts hcI hcH hcF
  obtain ⟨hPhI', hPhH', hPhF'⟩ := hPh
  let Reach_dyn : ℕ → R_re.σ.denote → Prop :=
    fun k (s : R_ext.σ.denote × (IdentityKey × IdentityKey)) => pkg.Reach k s.1 ∧ s.2 = (idA, idB)
  let c_id_init := liftReC C K Dh encPt encT decT lam I hw0
    (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)
  let c_id_hdl := liftReC C K Dh encPt encT decT lam I hw0
    (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)
  let c_id_fin := liftReC C K Dh encPt encT decT lam I hw0
    (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)
  have hWireInit : wireEval R_re.init (.cons ((idA, idB), ()) .nil) =
      (wireEval c_id_init (.cons () .nil) >>= fun v => pure (v.1, (v.2, (idA, idB)))) :=
    (congrArg (fun c => wireEval c (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)) hPhI').trans
      ((wireEval_wrapInit idA idB _).trans (by rw [hWI (.cons () .nil)]))
  have hWireHdl : ∀ (s₀ : R_ext.σ.denote) (qv : (fig8SmCodecDF ℓ Pt).Q.denote),
      wireEval R_re.handle (.cons (s₀, (idA, idB)) (.cons qv .nil) : Env [R_re.σ, (fig8SmCodecDF ℓ Pt).Q]) =
        (wireEval c_id_hdl (.cons s₀ (.cons qv .nil)) >>=
          fun v => pure (v.1, (v.2, (idA, idB)))) := by
    intro s₀ qv
    exact (congrArg (fun c => wireEval c (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB))
          (Env.cons (t := (fig8SmCodecDF ℓ Pt).Q) qv .nil))) hPhH').trans
      ((wireEval_wrapHdl idA idB _ s₀ qv).trans (by rw [hWH (.cons s₀ (.cons qv .nil))]))
  have hOutDF : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
        Fig8DFRMatch tq v.1 ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 := by
    rintro k tq ⟨s₀, _ids⟩ hk htq ⟨hs₀, rfl⟩ v hv
    rw [hWireHdl s₀ ((fig8SmCodecDF ℓ Pt).qenc tq)] at hv
    obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hvEq
    have hm := pkg.outMatch k tq s₀ hk htq hs₀ (pkg.reachVal (k + 1) s₀ (by omega) hs₀) (pkg.qinVal tq htq) w₀ hw₀
    exact ⟨hm.1, hm.2.1⟩
  have hOutFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
        Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 :=
    fun k tq s hk htq hR v hv =>
      let ⟨hm, hob⟩ := hOutDF k tq s hk htq hR v hv
      ⟨hm, (fig8ROutBound_iff_dfROutBound w n q v.1).mpr hob⟩
  have hFitsInit : compFitsW w (aEnc ℓ Pt) Ans R_init (.cons ((idA, idB), ()) .nil) :=
    hPhI'.symm ▸ compFitsW_wrapInit hw9 Ans idA idB _ (hFI (.cons () .nil) pkg.fitsInit)
      (fun v hv => by
        rw [hWI (.cons () .nil)] at hv
        exact pkg.reachVal qFuel v.2 le_rfl (pkg.reachInit v hv))
  have hFitsStepFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_hdl
        (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) := by
    rintro k tq ⟨s₀, _ids⟩ hk htq ⟨hs₀, rfl⟩
    let qv := (fig8SmCodecDF ℓ Pt).qenc tq
    have hsVal := pkg.reachVal (k + 1) s₀ (by omega) hs₀
    have hqVal := pkg.qinVal tq htq
    have hIdFits := pkg.fitsStep k tq s₀ hk htq hs₀ hsVal hqVal
    exact hPhH'.symm ▸ compFitsW_wrapHdl hw9 Ans idA idB _ s₀ qv hsVal hqVal
      (hFH (.cons s₀ (.cons qv .nil)) hIdFits)
      (fun v hv => by
        rw [hWH (.cons s₀ (.cons qv .nil))] at hv
        exact compFitsW_val w (aEnc ℓ Pt) Ans c_id_hdl (.cons s₀ (.cons qv .nil))
          ⟨hsVal, hqVal, trivial⟩ hIdFits v hv)
  have hFitsFinFree : ∀ k s b, k ≤ qFuel → Reach_dyn k s →
      compFitsW w (aEnc ℓ Pt) Ans R_fin (.cons s (.cons b .nil)) := by
    rintro k ⟨s₀, _ids⟩ b hk ⟨hs₀, rfl⟩
    have hsVal := pkg.reachVal k s₀ hk hs₀
    have hIdFits := pkg.fitsFin k s₀ b hk hs₀ hsVal
    exact hPhF'.symm ▸ compFitsW_wrapFin hw9 Ans idA idB _ s₀ b hsVal (hFF (.cons s₀ (.cons b .nil)) hIdFits)
  obtain ⟨XI_id, hXI_id, hbI_id⟩ := pkg.xInit
  obtain ⟨XS_id, hXS_id, hbS_id⟩ := pkg.xStep
  obtain ⟨XF_id, hXF_id, hbF_id⟩ := pkg.xFin
  have hXInitEx : ∃ XI, CompXB Ans E_sess EC_re R_re.init XI ∧ XI (.cons ((idA, idB), ()) .nil) ≤ xI := by
    refine ⟨exactX Ans E_sess EC_re R_re.init, compXB_exactX Ans E_sess EC_re hfin R_re.init, ?_⟩
    have h0 : exactX Ans E_sess EC_re R_re.init (.cons ((idA, idB), ()) .nil) ≤
        exactX Ans E_sess EC_re c_id_init (.cons () .nil) :=
      le_of_eq_of_le (congrArg (fun c => exactX Ans E_sess EC_re c
          (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)) hPhI')
        ((exactX_wrapInit_le Ans E_sess EC_re idA idB _).trans (hXI_le (.cons () .nil)))
    exact h0.trans ((exactX_le_of_compXB hXI_id _).trans hbI_id)
  have hXStepEx : ∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
      ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
        XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ xS := by
    refine ⟨exactX Ans E_sess EC_re R_re.handle, compXB_exactX Ans E_sess EC_re hfin R_re.handle, ?_⟩
    rintro k tq ⟨s₀, _ids⟩ hk htq ⟨hs₀, rfl⟩
    let qv := (fig8SmCodecDF ℓ Pt).qenc tq
    have h0 : exactX Ans E_sess EC_re R_re.handle (.cons (s₀, (idA, idB)) (.cons qv .nil)) ≤
        exactX Ans E_sess EC_re c_id_hdl (.cons s₀ (.cons qv .nil)) :=
      le_of_eq_of_le (congrArg (fun c => exactX Ans E_sess EC_re c
          (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB))
            (Env.cons (t := (fig8SmCodecDF ℓ Pt).Q) qv .nil))) hPhH')
        ((exactX_wrapHdl_le Ans E_sess EC_re idA idB _ s₀ qv).trans (hXH_le (.cons s₀ (.cons qv .nil))))
    exact h0.trans ((exactX_le_of_compXB hXS_id _).trans
      (hbS_id k tq s₀ hk htq hs₀ (pkg.reachVal (k + 1) s₀ (by omega) hs₀) (pkg.qinVal tq htq)))
  have hXFinEx : ∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
      ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF := by
    refine ⟨exactX Ans E_sess EC_re R_re.finish, compXB_exactX Ans E_sess EC_re hfin R_re.finish, ?_⟩
    rintro k ⟨s₀, _ids⟩ b hk ⟨hs₀, rfl⟩
    have h0 : exactX Ans E_sess EC_re R_re.finish (.cons (s₀, (idA, idB)) (.cons b .nil)) ≤
        exactX Ans E_sess EC_re c_id_fin (.cons s₀ (.cons b .nil)) :=
      le_of_eq_of_le (congrArg (fun c => exactX Ans E_sess EC_re c
          (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil))) hPhF')
        ((exactX_wrapFin_le Ans E_sess EC_re idA idB _ s₀ b).trans (hXF_le (.cons s₀ (.cons b .nil))))
    exact h0.trans ((exactX_le_of_compXB hXF_id _).trans (hbF_id k s₀ b hk hs₀ (pkg.reachVal k s₀ hk hs₀)))
  have hReachInit : ∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)),
      Reach_dyn qFuel v.2 := fun v hv => by
    rw [hWireInit] at hv
    obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hvEq
    exact ⟨pkg.reachInit w₀ hw₀, rfl⟩
  have hReachStep : ∀ k s, k < qFuel → Reach_dyn (k + 1) s → ∀ tq, Q_in tq → ∀ v ∈ gsupp J_re Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
      Reach_dyn k v.2 := by
    rintro k ⟨s₀, _ids⟩ hk ⟨hs₀, rfl⟩ tq htq v hv
    rw [hWireHdl s₀ ((fig8SmCodecDF ℓ Pt).qenc tq)] at hv
    obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv
    cases mem_gsupp_pure hvEq
    exact ⟨pkg.reachStep k s₀ hk hs₀ tq htq w₀ hw₀, rfl⟩
  exact ⟨Reach_dyn, natCodecHolesRB_df_of_abstract_R_re hWin hLawfulPt hPt hI qc idA idB R_re Reach_dyn hGen
      hQin hQMaxFit htD htS_min htS hLayI hLayS hLayF hHBq hWidth hΔI hΔS hΔF
      hXInitEx hXStepEx hXFinEx hFitsInit hFitsStepFree hFitsFinFree hOutDF
      hReachInit hReachStep,
    hOutFree, hXStepEx, hXFinEx, hFitsStepFree, hFitsFinFree⟩

private theorem elimDynRed_dfSimPkg_to_natCodecHolesRB_of_R_dyn {ℓ w : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt) {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop}
    (idA idB : IdentityKey) (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hR_dyn : R_dyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_id)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc Q_in qFuel xI xS xF R_id)
    (hGen :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))))
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS) (hLay :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS)) (hΔOfCosts :
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost →
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in
        E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧ ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  subst hR_dyn
  exact elimDynRed_dfSimPkg_to_natCodecHolesRB_with_outMatch (Δ := Δ) hWin hLawfulPt hPt hI hfin qc
    idA idB R_ext _ _ _
    (elimDynRed_liftReC_phases_df_gen (K := K) (decT := decT) (pos_of_ramWordWindow hWin) R_ext)
    hNo R_id hInst pkg hGen hQin hQMaxFit htD htS_min htS hLay hWidth hΔOfCosts

/-! ## §5. Standalone `LayoutOK`, `outerDFDelta` Budgets, Query Bounds, & 6-Tuple `NatCodecHolesRB` (`#56` & `#59`) -/

private theorem outerFs_hLay_closed {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_def : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool)
    (hInstDef : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext = R_def)
    (hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
      compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  intro hw0 qcFs f E_sess EC_re R_re
  let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
  let Ans : AnsPred J_re := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
    (fsAnsCap ℓ q n) fsCapNat
  have hfin : GsuppFiniteAll J_re Ans :=
    fs_gsuppFiniteAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
      (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) f
  obtain ⟨_, _, _, hNI, _⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) hw0 hWin Ans hfin qcFs defaultIdKey defaultIdKey R_ext.init hNo.1
  obtain ⟨_, _, _, hNH, _⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) hw0 hWin Ans hfin qcFs defaultIdKey defaultIdKey R_ext.handle hNo.2.1
  obtain ⟨_, _, _, hNF, _⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) hw0 hWin Ans hfin qcFs defaultIdKey defaultIdKey R_ext.finish hNo.2.2
  exact elimDynRed_outerHLay_gen (K := K) (decT := decT) (n := n) hWin
    qcFs (fsOpCap_queryR hw0 (by decide)) R_ext R_def hInstDef hNI hNH hNF hSrcDef

private theorem handle_cost_le_of_totalCost_cap {ℓ q qep_c : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (hq1 : 1 ≤ q) (hq192 : q < 2 ^ 192) (hqep : qep_c ≤ q + 4)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool)
    (hTot : R₀.totalCost q ≤ ratchetCostBudgetN q (qep_c + 1)) : R₀.handle.cost ≤ 206381056 * (q + 2) := by
  have hlog_mono : Nat.log 2 (qep_c + 1) ≤ Nat.log 2 (q + 5) := Nat.log_mono_right (by omega)
  have hlog_lt : Nat.log 2 (q + 5) < 193 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have hmf : maxForwardJumps = 25000 := rfl
  have hb : maxForwardJumps + (Nat.log 2 (qep_c + 1) + 1) ≤ 25193 := by omega
  have hsq : (q + 1) ^ 2 ≤ q * (2 * (q + 2)) := by nlinarith
  have h1 := Nat.mul_le_mul hsq hb
  have h2 : 2 ^ 12 * ((q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 (qep_c + 1) + 1))) ≤
      2 ^ 12 * ((q * (2 * (q + 2))) * 25193) :=
    Nat.mul_le_mul_left (2 ^ 12) h1
  have h3 : 2 ^ 12 * ((q * (2 * (q + 2))) * 25193) = q * (206381056 * (q + 2)) := by ring
  have hBdg : ratchetCostBudgetN q (qep_c + 1) ≤ q * (206381056 * (q + 2)) := by
    unfold ratchetCostBudgetN
    rw [Nat.mul_assoc]
    exact h2.trans_eq h3
  have hStep : R₀.handle.cost ≤ max (withAtomicSmp (fsaeadHeaderIface ℓ Pt)).uCost
        (R₀.handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) :=
    (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hqHdl : q * R₀.handle.cost ≤ q * (206381056 * (q + 2)) := by
    have hm := Nat.mul_le_mul_left q hStep
    unfold CostedReduction.totalCost at hTot
    exact (hm.trans (by omega)).trans (hTot.trans hBdg)
  exact Nat.le_of_mul_le_mul_left hqHdl (by omega)

private theorem ite_red_handle_cost {S : Sig} {O : Ops S} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface S T} {ιS : Type} {Src : OracleSpec ιS} {Cd : GameCodec S Src}
    {rIn aIn aOut out : Ty S} (P : Prop) [instP : Decidable P]
    (R₁ R₂ : CostedReduction O I Src Cd rIn aIn aOut out) :
    (if P then R₁ else R₂).handle.cost = if P then R₁.handle.cost else R₂.handle.cost := by
  cases instP <;> rfl

private theorem dummyFig8SmDFRed_handle_cost_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (ℓ q : ℕ) (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ιT : Type} {T : OracleSpec ιT} (I : Iface (atomicSig ℓ Pt) T) :
    (dummyFig8SmDFRed ℓ C Dh encPt encT lam I).handle.cost ≤ 206381056 * (q + 2) := by
  have hd : (dummyFig8SmDFRed ℓ C Dh encPt encT lam I).handle.cost = 5 := rfl
  rw [hd]; omega

private theorem clamped_B_fs2_handle_cost_le {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
      stage la j (some (t - 2)) t).handle.cost ≤ 206381056 * (q + 2) := by
  have hq1 : 1 ≤ q := by omega
  have hq192 : q < 2 ^ 192 := fig8_q_lt_of_slice hWin hW
  by_cases hqep : qep ≤ q + 4
  · have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q
    have hG := (hB.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la
    have hTot : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).B_fs stage la j (some (t - 2)) t).totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
      rw [← ratchetCostBudget_eq_native]
      exact hG.1
    exact handle_cost_le_of_totalCost_cap hq1 hq192 hqep _ hTot
  · rw [v1SessionRedsHaltedClamped_eq,
      clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
        (Nat.lt_of_not_ge hqep)]
    dsimp only [clampSessionCostedReductions, clampDFFsRed]
    rw [ite_red_handle_cost]
    split_ifs with hc
    · have hClEq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).B_fs stage la j (some (t - 2)) t =
        (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).B_fs stage la j (some (t - 2)) t := by
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam le_rfl]
      rw [← hClEq]
      have ht' : t ∈ Finset.Ico 2 ((q + 4 + 1) + 2) := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, hc⟩
      have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q
      have hG := (hB.2.2.2.2.2.2.2.2.1 t ht').2.2 j hj stage la
      have hTot : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).B_fs stage la j (some (t - 2)) t).totalCost q ≤
          ratchetCostBudgetN q (q + 4 + 1) := by
        rw [← ratchetCostBudget_eq_native]
        exact hG.1
      exact handle_cost_le_of_totalCost_cap hq1 hq192 le_rfl _ hTot
    · exact dummyFig8SmDFRed_handle_cost_le ℓ q C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)

private theorem clamped_B_fs3_handle_cost_le {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
      stage la j (some (t - 3)) t).handle.cost ≤ 206381056 * (q + 2) := by
  have hq1 : 1 ≤ q := by omega
  have hq192 : q < 2 ^ 192 := fig8_q_lt_of_slice hWin hW
  by_cases hqep : qep ≤ q + 4
  · have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q
    have hG := (hB.2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la
    have hTot : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).B_fs stage la j (some (t - 3)) t).totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
      rw [← ratchetCostBudget_eq_native]
      exact hG.1
    exact handle_cost_le_of_totalCost_cap hq1 hq192 hqep _ hTot
  · rw [v1SessionRedsHaltedClamped_eq,
      clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
        (Nat.lt_of_not_ge hqep)]
    dsimp only [clampSessionCostedReductions, clampDFFsRed]
    rw [ite_red_handle_cost]
    split_ifs with hc
    · have hClEq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).B_fs stage la j (some (t - 3)) t =
        (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).B_fs stage la j (some (t - 3)) t := by
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam le_rfl]
      rw [← hClEq]
      have ht' : t ∈ Finset.Ico 3 ((q + 4 + 1) + 2) := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, hc⟩
      have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q
      have hG := (hB.2.2.2.2.2.2.2.2.2.1 t ht').2.2 j hj stage la
      have hTot : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).B_fs stage la j (some (t - 3)) t).totalCost q ≤
          ratchetCostBudgetN q (q + 4 + 1) := by
        rw [← ratchetCostBudget_eq_native]
        exact hG.1
      exact handle_cost_le_of_totalCost_cap hq1 hq192 le_rfl _ hTot
    · exact dummyFig8SmDFRed_handle_cost_le ℓ q C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)

private theorem clamped_B_fs_u_handle_cost_le {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
      stage la j tL par t).handle.cost ≤ 206381056 * (q + 2) := by
  have hq1 : 1 ≤ q := by omega
  have hq192 : q < 2 ^ 192 := fig8_q_lt_of_slice hWin hW
  by_cases hqep : qep ≤ q + 4
  · have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q
    have hG := ((hB.2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la
    have hTot : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep q).B_fs_u stage la j tL par t).totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
      rw [← ratchetCostBudget_eq_native]
      exact hG.1
    exact handle_cost_le_of_totalCost_cap hq1 hq192 hqep _ hTot
  · rw [v1SessionRedsHaltedClamped_eq,
      clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam
        (Nat.lt_of_not_ge hqep)]
    dsimp only [clampSessionCostedReductions]
    rw [ite_red_handle_cost]
    split_ifs with hc
    · have hClEq : (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).B_fs_u stage la j tL par t =
        (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).B_fs_u stage la j tL par t := by
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam le_rfl]
      rw [← hClEq]
      have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q
      have hG := ((hB.2.2.2.2.2.2.2.2.2.2.1 tL hc.1 par).2 t hc.2).2 j hj stage la
      have hTot : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).B_fs_u stage la j tL par t).totalCost q ≤
          ratchetCostBudgetN q (q + 4 + 1) := by
        rw [← ratchetCostBudget_eq_native]
        exact hG.1
      exact handle_cost_le_of_totalCost_cap hq1 hq192 le_rfl _ hTot
    · exact dummyFig8SmDFRed_handle_cost_le ℓ q C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)

private theorem outerPhaseCostCap_of_hdl {c q : ℕ} (hc : c ≤ 20 * (206381056 * (q + 2)) + 32) :
    c ≤ outerPhaseCostCap q := by
  have h1 : 20 * (206381056 * (q + 2)) + 32 ≤ (20 * 206381056 + 32) * (q + 2) := by
    rw [← Nat.mul_assoc, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 32 (Nat.succ_pos (q + 1))) _
  have h2 : 20 * 206381056 + 32 ≤ 2 ^ 40 := by decide
  exact hc.trans (h1.trans (Nat.mul_le_mul_right (q + 2) h2))

private theorem outerDFDelta_of_init {c ℓ n q : ℕ} (hc : c ≤ outerPhaseCostCap q + 32) :
    outerDFTD ℓ n + (35 * c + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q := by
  have hm := Nat.mul_le_mul_left 35 hc
  have h32 : (2 : ℕ) ^ 32 = 4294967296 := by decide
  have h42 : (2 : ℕ) ^ 42 = 4398046511104 := by decide
  dsimp only [outerDFDelta, outerDFXI, outerDFXS]
  rw [h32, h42]; omega

private theorem outerDFDelta_of_hdl {c ℓ n q : ℕ} (hc : c ≤ outerPhaseCostCap q) :
    outerDFTD ℓ n + (35 * c + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q :=
  Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hc) _) _

private theorem outerDFDelta_of_fin {c ℓ n q : ℕ} (hc : c ≤ outerPhaseCostCap q + 32) :
    outerDFTD ℓ n + (35 * c + outerDFXF) ≤ outerDFDelta ℓ n q := by
  have hm := Nat.mul_le_mul_left 35 hc
  have h25 : (2 : ℕ) ^ 25 = 33554432 := by decide
  have h42 : (2 : ℕ) ^ 42 = 4398046511104 := by decide
  dsimp only [outerDFDelta, outerDFXF, outerDFXS]
  rw [h25, h42]; omega

private theorem outerFs_dyn_delta_of_id_costs {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool)
    (R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_id)
    (hIdHCost : OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) R_id)
    (hIdHdlSrc : R_id.handle.cost ≤ 206381056 * (q + 2))
    (hcI : (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost)
    (hcH : (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost)
    (hcF : (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    R_re.handle.cost ≤ outerPhaseCostCap q ∧
    outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q := by
  subst hInst
  intro hw0 f R_re
  let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
  have hIdHdlRe : (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT (instDynRed LiftF idA idB R_ext)))).handle.cost ≤
      20 * (206381056 * (q + 2)) := by
    have hc := atomicSessionOps_cost_pos (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    have hP := postLe_sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    have e2 := liftC_cost_le (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (stbl := ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) hc hP
      (inlOpsC (inlOpsC (instDynRed LiftF idA idB R_ext).handle))
    simp only [inlOpsC_cost] at e2
    dsimp only [reSampR]
    rw [cost_reSampC]
    exact (dropSamplePtC_cost _ _).trans_le (e2.trans (Nat.mul_le_mul_left 20 hIdHdlSrc))
  obtain ⟨hBI0, _, hBF0⟩ := hIdHCost
  obtain ⟨hIdI, hIdH, hIdF⟩ := reSampR_fig8DF_phases_eq_gen (I := fsaeadHeaderIface ℓ Pt)
    (K := K) (decT := decT) hw0 (instDynRed LiftF idA idB R_ext)
  rw [hIdI] at hBI0
  rw [hIdH] at hIdHdlRe
  rw [hIdF] at hBF0
  dsimp only [instDynRed] at hBI0 hIdHdlRe hBF0
  obtain ⟨hdI, hdH, hdF⟩ := elimDynRed_liftReC_cost_le_df_gen (I := fsaeadHeaderIface ℓ Pt)
    (K := K) (decT := decT) hw0 R_ext
  have hI_le : R_re.init.cost ≤ outerPhaseCostCap q + 32 := hdI.trans (Nat.add_le_add_right (hcI.trans hBI0) 32)
  have hH_le : R_re.handle.cost ≤ outerPhaseCostCap q :=
    outerPhaseCostCap_of_hdl (hdH.trans (Nat.add_le_add_right (hcH.trans hIdHdlRe) 32))
  have hF_le : R_re.finish.cost ≤ outerPhaseCostCap q + 32 := hdF.trans (Nat.add_le_add_right (hcF.trans hBF0) 32)
  exact ⟨hH_le, outerDFDelta_of_init hI_le, outerDFDelta_of_hdl hH_le, outerDFDelta_of_fin hF_le⟩

/-! ### Lifted `wOpSamp` & Syntactic / Semantic Target-Query Bounds (`#56` & `#59`) -/

/-- **Lifted `wOpSamp` primitive-query bound (`≤ ratchetCostBudgetN q (qep + 1)`) for `#56`
`dynBFs` (`some (t - 2)`)**. -/
theorem dynBFs2_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (fig8ToSessOps K decT
        (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t))).totalQueries
        (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  have hTot : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).B_fs stage la j (some (t - 2)) t).totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
    rw [← ratchetCostBudget_eq_native]
    exact ((hB.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1
  exact elimDynRed_wOpSamp_le_of_totalCost K decT (fsaeadHeaderIface ℓ Pt) idA idB
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t)
    (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t) rfl
    _ (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 2)) t) hTot

/-- **Lifted `wOpSamp` primitive-query bound (`≤ ratchetCostBudgetN q (qep + 1)`) for `#56`
`dynBFs` (`some (t - 3)`)**. -/
theorem dynBFs3_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (fig8ToSessOps K decT
        (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t))).totalQueries
        (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  have hTot : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).B_fs stage la j (some (t - 3)) t).totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
    rw [← ratchetCostBudget_eq_native]
    exact ((hB.2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1
  exact elimDynRed_wOpSamp_le_of_totalCost K decT (fsaeadHeaderIface ℓ Pt) idA idB
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t)
    (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t) rfl
    _ (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 3)) t) hTot

/-- **Lifted `wOpSamp` primitive-query bound (`≤ ratchetCostBudgetN q (qep + 1)`) for `#59`
`dynBFsU`**. -/
theorem dynBFsU_wOpSamp_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (fig8ToSessOps K decT (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t))).totalQueries
        (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1) := by
  have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  have hTot : ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).B_fs_u stage la j tL par t).totalCost q ≤ ratchetCostBudgetN q (qep + 1) := by
    rw [← ratchetCostBudget_eq_native]
    exact (((hB.2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la).1
  exact elimDynRed_wOpSamp_le_of_totalCost K decT (fsaeadHeaderIface ℓ Pt) idA idB
    (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)
    (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) rfl
    _ (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t) hTot

/-- Exact unlifted `totalQueries` equality between `#56` `dynBFs` and clamped `B_fs` for any
weights `(wQ, wsQ)` and run fuel `qRun`. -/
theorem dynBFs_totalQueries_eq {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (wQ : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (wsQ : (fsaeadHeaderIface ℓ Pt).smp.Samp → ℕ) (qRun : ℕ) :
    (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).totalQueries wQ wsQ qRun =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j tL t).totalQueries wQ wsQ qRun := by
  rw [← dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL t]
  exact elimDynRed_totalQueries_eq (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB wQ wsQ _ qRun

/-- Exact unlifted `totalQueries` equality between `#59` `dynBFsU` and clamped `B_fs_u` for any
weights `(wQ, wsQ)` and run fuel `qRun`. -/
theorem dynBFsU_totalQueries_eq {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (wQ : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (wsQ : (fsaeadHeaderIface ℓ Pt).smp.Samp → ℕ) (qRun : ℕ) :
    (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).totalQueries wQ wsQ qRun =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t).totalQueries wQ wsQ qRun := by
  rw [← dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t]
  exact elimDynRed_totalQueries_eq (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB wQ wsQ _ qRun

private def dummyMlKem : MlKem where
  keyPair _ := List.Vector.replicate 2400 0#8
  encaps1 _ _ := none
  encaps2 _ _ := List.Vector.replicate 128 0#8
  decaps _ _ _ := List.Vector.replicate 32 0#8
  validPk _ _ := false

theorem dynBFs2_totalQueries_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t
    R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  intro R_dyn
  have hTot : R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
    rw [dynBFs_totalQueries_eq C dummyMlKem defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam]
    have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C dummyMlKem defaultIdKey
      defaultIdKey Dh encPt encT (fun _ => none) lam qep q
    exact ((hB.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).2.2.1
  have hqH : q * R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ q * 2 := by
    unfold CostedReduction.totalQueries at hTot
    omega
  exact ⟨hTot, Nat.le_of_mul_le_mul_left hqH (by omega)⟩

/-- Syntactic `(fun _ => 1) (fun _ => 0)` `totalQueries ≤ 2 * q` and `handle.queries ≤ 2` bounds
(matching `StatementComposed.sessionCostedReductionsBounded` and `SessAdv1Spec`'s `Q_step.qGame ≤ 2`)
for `#56` `dynBFs` (`some (t - 3)`). -/
theorem dynBFs3_totalQueries_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t
    R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  intro R_dyn
  have hTot : R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
    rw [dynBFs_totalQueries_eq C dummyMlKem defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam]
    have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C dummyMlKem defaultIdKey
      defaultIdKey Dh encPt encT (fun _ => none) lam qep q
    exact ((hB.2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).2.2.1
  have hqH : q * R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ q * 2 := by
    unfold CostedReduction.totalQueries at hTot
    omega
  exact ⟨hTot, Nat.le_of_mul_le_mul_left hqH (by omega)⟩

/-- Syntactic `(fun _ => 1) (fun _ => 0)` `totalQueries ≤ 2 * q` and `handle.queries ≤ 2` bounds
(matching `StatementComposed.sessionCostedReductionsBounded` and `SessAdv1Spec`'s `Q_step.qGame ≤ 2`)
for `#59` `dynBFsU`. -/
theorem dynBFsU_totalQueries_le {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t
    R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧
    R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 := by
  intro R_dyn
  have hTot : R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
    rw [dynBFsU_totalQueries_eq C dummyMlKem defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam]
    have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C dummyMlKem defaultIdKey
      defaultIdKey Dh encPt encT (fun _ => none) lam qep q
    exact (((hB.2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la).2.2.1
  have hqH : q * R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ q * 2 := by
    unfold CostedReduction.totalQueries at hTot
    omega
  exact ⟨hTot, Nat.le_of_mul_le_mul_left hqH (by omega)⟩

/-- Semantic `fsQ q = min (2 * q) (q + 2)` FS-AEAD target-query bound (`MakesAtMostQueries` and
`IsQueryBoundP` on both `dynBFs` and `fig8ToSessOps K decT (dynBFs ...)`) for `#56` `dynBFs`
(`some (t - 2)`), ready for `SessAdv1Spec` in `BankedSessionSpecsS4`. -/
theorem dynBFs2_eval_isQueryBoundP_fsQ {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (A : Fig8AdvDF Pt ℓ) (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) : MakesAtMostQueries
      ((dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t).eval
        (fun _ => A) ((idA, idB), ()))
      (fsQ q) ∧
    IsQueryBoundP
      ((fig8ToSessOps K decT (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t)).eval
          (fun _ => A) ((idA, idB), ()))
      (fun qy => qy.isRight = true) (fsQ q) := by
  have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  have hQOut := outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q
  have hDF0 : (qbClasses Pt ℓ 0 q).df A :=
    hA.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  refine ⟨?_, ?_⟩
  · rw [dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 2)) t (fun _ => A)]
    exact (hB.2.2.2.2.2.2.2.2.2.2.2.1 t ht A hDF0).2 j hj stage la
  · rw [fig8ToSessOps_eval, dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q
      stage la j (some (t - 2)) t (fun _ => A), ← fig8ToSessOps_eval K decT]
    exact hQOut.B_fs2 t ht j hj stage la A hDF0

/-- Semantic `fsQ q = min (2 * q) (q + 2)` FS-AEAD target-query bound (`MakesAtMostQueries` and
`IsQueryBoundP` on both `dynBFs` and `fig8ToSessOps K decT (dynBFs ...)`) for `#56` `dynBFs`
(`some (t - 3)`), ready for `SessAdv1Spec` in `BankedSessionSpecsS4`. -/
theorem dynBFs3_eval_isQueryBoundP_fsQ {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (A : Fig8AdvDF Pt ℓ) (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) : MakesAtMostQueries
      ((dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t).eval
        (fun _ => A) ((idA, idB), ()))
      (fsQ q) ∧
    IsQueryBoundP
      ((fig8ToSessOps K decT (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t)).eval
          (fun _ => A) ((idA, idB), ()))
      (fun qy => qy.isRight = true) (fsQ q) := by
  have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  have hQOut := outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q
  have hDF0 : (qbClasses Pt ℓ 0 q).df A :=
    hA.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  refine ⟨?_, ?_⟩
  · rw [dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 3)) t (fun _ => A)]
    exact (hB.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht A hDF0).2 j hj stage la
  · rw [fig8ToSessOps_eval, dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q
      stage la j (some (t - 3)) t (fun _ => A), ← fig8ToSessOps_eval K decT]
    exact hQOut.B_fs3 t ht j hj stage la A hDF0

/-- Semantic `fsQ q = min (2 * q) (q + 2)` FS-AEAD target-query bound (`MakesAtMostQueries` and
`IsQueryBoundP` on both `dynBFsU` and `fig8ToSessOps K decT (dynBFsU ...)`) for `#59` `dynBFsU`,
ready for `SessAdv1Spec` in `BankedSessionSpecsS4`. -/
theorem dynBFsU_eval_isQueryBoundP_fsQ {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (A : Fig8AdvDF Pt ℓ) (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) : MakesAtMostQueries
      ((dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).eval (fun _ => A) ((idA, idB), ()))
      (fsQ q) ∧
    IsQueryBoundP
      ((fig8ToSessOps K decT (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)).eval
          (fun _ => A) ((idA, idB), ()))
      (fun qy => qy.isRight = true) (fsQ q) := by
  have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q
  have hQOut := outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q
  have hDF0 : (qbClasses Pt ℓ 0 q).df A :=
    hA.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  refine ⟨?_, ?_⟩
  · rw [dynBFsU_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t (fun _ => A)]
    exact (hB.2.2.2.2.2.2.2.2.2.2.2.2.2 tL htL par t ht A hDF0).2 j hj stage la
  · rw [fig8ToSessOps_eval, dynBFsU_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q
      stage la j tL par t (fun _ => A), ← fig8ToSessOps_eval K decT]
    exact hQOut.B_fs_u tL htL par t ht j hj stage la A hDF0

/-! ### Closed 6-Tuple `NatCodecHolesRB` Theorems (`#56` `dynBFs` & `#59` `dynBFsU`) -/

/-- **`#56` (`dynBFs stage la j (some (t - 2)) t`)**: closed 6-tuple `NatCodecHolesRB` + `outMatch`
+ `InvN`-free step/finish witnesses at `dynOuterDFCompiled` parameters (`outerFB`, `outerHB`,
`outerDst`, `outerDFXI`, `outerDFXS`, `outerDFXF`, `outerDFDelta`, `fsChalAnsA_opCap` at
`sessOpAnsCap ℓ`, `fsAnsCap ℓ q n`, `fsCapNat`). -/
private theorem dynBFs_natCodecHolesRB_of_pkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hDynEq : R_dyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_id R_def : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInstEq : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_id)
    (hInstDef : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext = R_def)
    (hSrcNodes : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧
      compNodes R_def.finish ≤ fig8SrcNodes)
    (hPkg0 : DFSimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
        (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
      (outerDFQinOf Pt ℓ w n) q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF R_id)
    (hGen :
      let hw0 := pos_of_ramWordWindow hWin
      let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
        (fsAnsCap ℓ q n) fsCapNat
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
        (fsaeadHeaderWireBij ℓ Pt)
      let Ans : AnsPred J_re := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qcFs))
        (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))))
    (hCost : OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) R_id)
    (hHdl : R_id.handle.cost ≤ 206381056 * (q + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  obtain ⟨htD, htS_min, htS, hWidth, _, _, _⟩ := outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  let hw0 := pos_of_ramWordWindow hWin
  let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
  have hfin : GsuppFiniteAll _ _ := fs_gsuppFiniteAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
    (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) f
  subst hDynEq
  have hLay := outerFs_hLay_closed (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam R_ext hNo R_def hInstDef hSrcNodes
  exact elimDynRed_dfSimPkg_to_natCodecHolesRB_of_R_dyn (Δ := outerDFDelta ℓ n q)
    hWin hLaw hPt (fsaeadHeaderWireBij ℓ Pt) hfin
    (fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat)
    idA idB R_ext _ rfl hNo R_id hInstEq hPkg0 hGen
    outerDFQinOf_hQin (outerDF_qMaxFit hWin hℓ hW) htD htS_min htS hLay hWidth
    (fun hcI hcH hcF => (outerFs_dyn_delta_of_id_costs hWin C K idA idB Dh encPt encT decT lam
      R_ext R_id hInstEq hCost hHdl hcI hcH hcF).2)

theorem dynBFs2_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t
    let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  have hBDef := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  exact dynBFs_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t) _ rfl
    (noLIdsRed_dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t) _ _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 2)) t)
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j (some (t - 2)) t)
    (B_fs_srcNodes_of_bounds2 hWin hW hBDef t ht j hj stage la)
    (dfPkg_B_fs2 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (dynBFs_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam stage la j (some (t - 2)) t)
    (outerDFHCost_B_fs2 hWin hW C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (clamped_B_fs2_handle_cost_le hWin hW C K idA idB Dh encPt encT decT lam t ht j hj stage la)
/-- **`#56` (`dynBFs stage la j (some (t - 3)) t`)**: closed 6-tuple `NatCodecHolesRB` + `outMatch`
+ `InvN`-free step/finish witnesses at `dynOuterDFCompiled` parameters. -/
theorem dynBFs3_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t
    let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  have hBDef := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  exact dynBFs_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t) _ rfl
    (noLIdsRed_dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t) _ _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 3)) t)
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j (some (t - 3)) t)
    (B_fs_srcNodes_of_bounds3 hWin hW hBDef t ht j hj stage la)
    (dfPkg_B_fs3 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (dynBFs_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam stage la j (some (t - 3)) t)
    (outerDFHCost_B_fs3 hWin hW C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (clamped_B_fs3_handle_cost_le hWin hW C K idA idB Dh encPt encT decT lam t ht j hj stage la)
/-- **`#59` (`dynBFsU stage la j tL par t`)**: closed 6-tuple `NatCodecHolesRB` + `outMatch` +
`InvN`-free step/finish witnesses at `dynOuterDFCompiled` parameters. -/
theorem dynBFsU_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t
    let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q)
    let Ans : AnsPred J_re := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n)
        E_sess EC_re R_re cc (outerFB ℓ n) (outerHB ℓ n) outerDst
        (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
        ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ outerDFXS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ outerDFXF) ∧
      (∀ k tq s, k < q → outerDFQinOf Pt ℓ w n tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  have hBDef := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
  exact dynBFs_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
    (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) _ rfl
    (noLIdsRed_dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) _ _
    (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t)
    (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL par t)
    (B_fs_u_srcNodes_of_bounds hWin hW hBDef tL htL par t ht j hj stage la)
    (dfPkg_B_fs_u hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL par t ht j hj stage la)
    (dynBFsU_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam stage la j tL par t)
    (outerDFHCost_B_fs_u hWin hW C K idA idB Dh encPt encT decT lam tL htL par t ht j hj stage la)
    (clamped_B_fs_u_handle_cost_le hWin hW C K idA idB Dh encPt encT decT lam tL htL par t ht j hj stage la)
private theorem dynBFs_agree_and_congr_of_nat {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT 0))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (rDyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hDynEq : rDyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) R_ext)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInstEq : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) idA idB R_ext = R_stat)
    (hNatEx : let hw0 := pos_of_ramWordWindow hWin
      let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := 0) w hw0 (sessOpAnsCap ℓ)
        (fsAnsCap ℓ q n) fsCapNat
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0
        (fsaeadHeaderWireBij ℓ Pt)
      let Ans : AnsPred J_re := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := 0) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
      ∃ Reach_dyn : ℕ → rDyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n)
          (sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w)
          (reSampEC f (sessBaseExtCodeC w hw0 qcFs))
          (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt)
            (fig8ToSessOps K decT rDyn)))
          (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
          (outerFB ℓ n) (outerHB ℓ n) outerDst
          (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
          ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q)
    (hEval : ∀ Z : Fig8AdvDF Pt ℓ, rDyn.eval (fun _ => Z) ((idA, idB), ()) = R_stat.eval (fun _ => Z) ())
    (hWOp : (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (fig8ToSessOps K decT rDyn)).totalQueries
        (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
          (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0)
          (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
        (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
    (hQOut : ∀ Z : Fig8AdvDF Pt ℓ, IsQueryBoundP Z (fun qy => qy.isRight = true) q →
      IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) (min (2 * q) (q + 2)))
    (hFit : DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q R_stat) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
      (encPt := encPt) (encT := encT) (decT := decT) (lam := 0) w hw0 (sessOpAnsCap ℓ)
      (fsAnsCap ℓ q n) fsCapNat
    let pFs := mkDynOuterDFRedParams C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0 n q qcFs rDyn
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfDF := sharedWF_df Pt ℓ w n q
    let wfFs := sharedWF_fs Pt ℓ w n q
    let runM := fun A => runAdv P_args (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) () w q (min (2 * q) (q + 2))
      (ratchetCostBudgetN q (qep + 1)) (compileFig8Adv w pFs rDyn) (fun _ => A) ((idA, idB), ())
    (∀ X, Kc.df X → AdvEqW wfFs (runM X) (R_stat.eval (fun _ => X) ())) ∧
    (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' → AdvEqW wfFs (runM X) (runM X')) := by
  subst hDynEq
  let rDyn := elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) R_ext
  intro hw0 P_args qcFs pFs Kc wfDF wfFs runM
  let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0
    (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  obtain ⟨Reach_dyn, hNat⟩ := hNatEx
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : pFs.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w)
      (reSampEC (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0)
        (sessBaseExtCodeC w hw0 qcFs))
      (reSampR (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0)
        (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt)
          (fig8ToSessOps K decT rDyn)))
      (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
      (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF := by
    dsimp only [pFs, mkDynOuterDFRedParams, mkSessRedParams]
    exact (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm
  let AnsFs := fsChalAnsA_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := 0) w (sessOpAnsCap ℓ)
    (fsAnsCap ℓ q n) fsCapNat
  have hSim : DynSessAdvSimHolesAt wfFs (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q Kc.df pFs (fig8ToSessOps K decT rDyn) :=
    dynSessAdvSimHolesAt_of_redHolesRB_opCap (fsaeadHeaderWireBij ℓ Pt) (gameOf (Fig8DFG Pt ℓ))
      ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2
      Kc.df pFs rfl (fig8ToSessOps K decT rDyn) AnsFs (outerDFQinOf Pt ℓ w n)
      (fun k snap st => InvN w (aEnc ℓ Pt) (outerHB ℓ n) (outerDFDelta ℓ n q) q rDyn.σ k snap st)
      Reach_dyn
      (by dsimp only [pFs, mkDynOuterDFRedParams, mkSessRedParams] at hprc ⊢; rw [hprc]; exact hRB)
      (fun g' x' y o ho hy => by
        rcases g' with g₁ | (g₂ | _)
        · dsimp only [AnsFs, fsChalAnsA_opCap, sessAnsPred_opCap]; rw [ho]; exact hy
        · dsimp only [AnsFs, fsChalAnsA_opCap, sessAnsPred_opCap]
          have ho' : o = .samplePt := by
            rcases g₂ with ⟨s, h⟩
            rcases s with _ | _ | (_ | _ | _ | _)
            · exact nomatch h
            · exact nomatch h
            · exact nomatch h
            · exact nomatch h
            · exact nomatch h
            · exact Option.some.inj ho.symm
          subst ho'; exact hy
        · cases ho)
      hPtLe
      (fun g₀ x' => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ le_rfl x' default (sharedWF_fs_default ℓ w n q _))
      (fun g₀ x' y hy => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
      outerDFClass_hAdv
  have hAGDF : ∀ Z, Kc.df Z → AllGameQueries (dfQueryFit Pt ℓ n) Z :=
    fun _ hZ => allGameQueries_dfQueryFit_of_sessionClassesAbs hZ
  refine ⟨fun X hX =>
      compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit)
        (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q (min (2 * q) (q + 2))
        (ratchetCostBudgetN q (qep + 1)) Kc.df pFs rDyn R_stat hEval hWOp hSim X hX
        (hQOut X (outerDFClass_hAdv X hX).1),
    fun {X X'} hX' hXX' =>
      compileDynFig8Adv_congrW_at (rIn := dynInTy .unit)
        (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) (gameOf (Fig8DFG Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q (min (2 * q) (q + 2))
        (ratchetCostBudgetN q (qep + 1)) Kc.df pFs rDyn R_stat hEval
        (elimDynRed_echoEval (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) idA idB R_ext R_stat hInstEq)
        hWOp hSim hQOut (dfQueryFit Pt ℓ n) hAGDF hFit hX' hXX'⟩

theorem dynSessionMapsAt_B_fs2_agree_and_congr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun idx => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun idx => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx)) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfDF := sharedWF_df Pt ℓ w n q
    let wfFs := sharedWF_fs Pt ℓ w n q
    (∀ X, Kc.df X → AdvEqW wfFs (M.B_fs stage la j (some (t - 2)) t X) (M_cl.B_fs stage la j (some (t - 2)) t X)) ∧
    (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' → AdvEqW wfFs (M.B_fs stage la j (some (t - 2)) t X)
        (M.B_fs stage la j (some (t - 2)) t X')) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF wfFs
  obtain ⟨Rd, hNat, _, _, _, _, _⟩ := dynBFs2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht j hj stage la
  have hQOut := outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hDF0 : ∀ Z : Fig8AdvDF Pt ℓ, IsQueryBoundP Z (fun qy => qy.isRight = true) q → (qbClasses Pt ℓ 0 q).df Z :=
    fun Z hZ => hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  exact dynBFs_agree_and_congr_of_nat hWin hPtF C K idA idB Dh encPt encT decT
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j (some (t - 2)) t) _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 2)) t) ⟨Rd, hNat⟩
    (fun Z => dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 2)) t (fun _ => Z))
    (dynBFs2_wOpSamp_le C K idA idB Dh encPt encT decT 0 t ht j hj stage la)
    (fun Z hZ => by have h0 := hQOut.B_fs2 t ht j hj stage la Z (hDF0 Z hZ); rwa [fig8ToSessOps_eval] at h0)
    (v1SessionRedsHaltedClamped_B_fs_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 stage la j (some (t - 2)) t)
/-- **Closed end-to-end `#56` (`B_fs`, shifted `some (t - 3)`) dynamic `AdvEqW` agreement + RAM
congruence** on `dynSessionMapsAt … (dynSessionRAMReds …)` (`0` open hypotheses). -/
theorem dynSessionMapsAt_B_fs3_agree_and_congr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun idx => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun idx => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx)) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfDF := sharedWF_df Pt ℓ w n q
    let wfFs := sharedWF_fs Pt ℓ w n q
    (∀ X, Kc.df X → AdvEqW wfFs (M.B_fs stage la j (some (t - 3)) t X) (M_cl.B_fs stage la j (some (t - 3)) t X)) ∧
    (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' → AdvEqW wfFs (M.B_fs stage la j (some (t - 3)) t X)
        (M.B_fs stage la j (some (t - 3)) t X')) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF wfFs
  obtain ⟨Rd, hNat, _, _, _, _, _⟩ := dynBFs3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht j hj stage la
  have hQOut := outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hDF0 : ∀ Z : Fig8AdvDF Pt ℓ, IsQueryBoundP Z (fun qy => qy.isRight = true) q → (qbClasses Pt ℓ 0 q).df Z :=
    fun Z hZ => hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  exact dynBFs_agree_and_congr_of_nat hWin hPtF C K idA idB Dh encPt encT decT
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j (some (t - 3)) t) _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 3)) t) ⟨Rd, hNat⟩
    (fun Z => dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 3)) t (fun _ => Z))
    (dynBFs3_wOpSamp_le C K idA idB Dh encPt encT decT 0 t ht j hj stage la)
    (fun Z hZ => by have h0 := hQOut.B_fs3 t ht j hj stage la Z (hDF0 Z hZ); rwa [fig8ToSessOps_eval] at h0)
    (v1SessionRedsHaltedClamped_B_fs_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 stage la j (some (t - 3)) t)
/-- **Closed end-to-end `#59` (`B_fs_u`) dynamic `AdvEqW` agreement + RAM congruence** on
`dynSessionMapsAt … (dynSessionRAMReds …)` (`0` open hypotheses). -/
theorem dynSessionMapsAt_B_fs_u_agree_and_congr {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun idx => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0
        (extractPtPrfBaseIface ℓ Pt) :=
      fun idx => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx)) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
      hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
    let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
    let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    let Kc := sessionClassesAbs Pt ℓ w n q
    let wfDF := sharedWF_df Pt ℓ w n q
    let wfFs := sharedWF_fs Pt ℓ w n q
    (∀ X, Kc.df X → AdvEqW wfFs (M.B_fs_u stage la j tL par t X) (M_cl.B_fs_u stage la j tL par t X)) ∧
    (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' → AdvEqW wfFs (M.B_fs_u stage la j tL par t X)
        (M.B_fs_u stage la j tL par t X')) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF wfFs
  obtain ⟨Rd, hNat, _, _, _, _, _⟩ := dynBFsU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 tL htL par t ht j hj stage la
  have hQOut := outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hDF0 : ∀ Z : Fig8AdvDF Pt ℓ, IsQueryBoundP Z (fun qy => qy.isRight = true) q → (qbClasses Pt ℓ 0 q).df Z :=
    fun Z hZ => hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  exact dynBFs_agree_and_congr_of_nat hWin hPtF C K idA idB Dh encPt encT decT
    (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j tL par t) _ rfl _
    (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j tL par t) ⟨Rd, hNat⟩
    (fun Z => dynBFsU_eval (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j tL par t (fun _ => Z))
    (dynBFsU_wOpSamp_le C K idA idB Dh encPt encT decT 0 tL htL par t ht j hj stage la)
    (fun Z hZ => by have h0 := hQOut.B_fs_u tL htL par t ht j hj stage la Z (hDF0 Z hZ); rwa [fig8ToSessOps_eval] at h0)
    (v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 stage la j tL par t)
end Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles
