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
import Computational.Proofs.WordRAM.ProofLibBridge
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.ChallSimDFInst
import Computational.Proofs.WordRAM.Session.DynFsHolesBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles
import Computational.Proofs.WordRAM.Session.OuterDFFsPkg
import Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec
import Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore
import Computational.Proofs.WordRAM.Session.OuterDFRedNodes
import Computational.Proofs.WordRAM.Session.OuterDFSimHCost

/-!
# Dynamic `#56` (`dynBFs`) & `#59` (`dynBFsU`) `OuterDF` Closers (`Session/OuterDFDynFsHoles`)

**Not trusted.** Transfers `OuterDFFsPkg.dfPkg_B_fs2`, `OuterDFFsPkg.dfPkg_B_fs3`, and
`OuterDFFsPkg.dfPkg_B_fs_u` along `elimDynRed` via `ElimDynTransfer` +
`Fig8DynFsAuthNoLIds.noLIdsRed_dynBFsExt` / `noLIdsRed_dynBFsUExt` + `QueryR 7` on
`fsSessQueryCode_opCap`, closing `NatCodecHolesRB`, query bounds, and `dynSessionMapsAt`
`AdvEqW` agreement + RAM congruence.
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

open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij liftC_cost_le liftRed withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampSessionCostedReductionFamily_of_gt
  clampSessionCostedReductionFamily_of_le clampSessionCostedReductions dummyFig8SmDFRed)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimDFInst (outerDFBudgetOK_ruled)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.DynFsHolesBase (compNodes_wrapFin compNodes_wrapHdl
  compNodes_wrapInit elimDynRed_liftReC_cost_le_gen elimDynRed_liftReC_phases_gen
  elimDynRed_simPkg_phases_transfer fig8ToSessOps_elimDynRed fig8ToSessOps_instDynRed
  liftReC_elimDynComp_transfers reSampR_phases_eq_gen wrapFin wrapHdl wrapInit)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT PureOpLift defaultIdKey
  dynExtOps dynInTy elimDynComp elimDynExpr elimDynRed elimDynRed_eval instDynComp
  instDynRed liftRed_elimDynRed_totalQueries_eq noLIdsC pureOpLiftFig8 pureOpLiftSession ren3 wkBotVar)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynHop2PrfRedKTier1 dynHop2PrgRedKTier1)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt dynBFsExt_inst dynBFsU
  dynBFsUExt dynBFsUExt_inst dynBFsU_eval dynBFs_eval)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynBFsU_gen_session dynBFs_gen_session
  dynFig8SmDFCodecCode dynFig8XS dynSessionRAMReds mkDynOuterDFRedParams)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (atomicSessionOps_tabled_cost_pos compileFig8Adv
  dropSamplePtC_cost fig8ToSessOps fig8ToSessOps_eval fig8ToSessOps_totalCost
  inlOpsC inlOpsC_cost liftSessBaseRed ptStbl reSampEC sessBaseIface sessReSampFn
  sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds (noLIdsRed_dynBFsExt
  noLIdsRed_dynBFsUExt)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (outerDFQOutBounds_clamped
  ratchetCostBudget_eq_native)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (atomicSessionOps_cost_pos
  liftRed_totalQueries_wOpSamp_le_totalCost postLe_sessTblL wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8DFRMatch)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCost (fig8_q_lt_of_slice)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij fsaeadHeader_fwdU)
open Computational.Proofs.WordRAM.Session.FsCongrInst (sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsAnsCap sessQueryMaxF8 sessionClassesAbs
  sharedWF_df sharedWF_fs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEqW)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (DFSimPkg Fig8DFROutBound
  dfStepTD dfStepTS)
open Computational.Proofs.WordRAM.Session.OuterDFDynSingleHoles (comp_queries_renameM
  dynOuterDF_congr_and_agree_of_nat fig8DFROutBound_iff_fig8ROutBound
  natCodecHolesRB_df_of_abstract_R_re)
open Computational.Proofs.WordRAM.Session.OuterDFFsPkg (dfPkg_B_fs2 dfPkg_B_fs3 dfPkg_B_fs_u)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFCodec (dfQueryFit)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFFsCore (
  v1SessionRedsHaltedClamped_B_fs_dslRedWFit v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFRedNodes (B_fs_srcNodes_of_bounds2
  B_fs_srcNodes_of_bounds3 B_fs_u_srcNodes_of_bounds fsOpCap_queryR outerHLay_of_nodes)
open Computational.Proofs.WordRAM.Session.OuterDFSimHCost (outerDFHCost_B_fs2 outerDFHCost_B_fs3
  outerDFHCost_B_fs_u)
open Computational.Proofs.WordRAM.Session.OuterDFSimResidualInst (OuterDFHCost
  outerDFQinOf outerDFQinOf_hQin outerDF_qMaxFit)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (outerDFDelta outerDFTD outerDFTS
  outerDFXF outerDFXI outerDFXS outerDst outerFB outerHB outerPhaseCostCap outerPrimCap)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (fsChalAnsA_opCap fsSessQueryCode_opCap
  fs_gsuppFiniteAll_opCap sessOpAnsCap sessOpAnsCap_le_primCap)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinSim (mkSpkSessBaseParamsSpqr
  mkSpkSessCoinParamsSpqr)

/-! ## §1. OuterDF Layout, Echo Evaluation, Query Equalities, & Generic `DFSimPkg → NatCodecHolesRB` -/

private theorem dynFsNodes_fits7 : 7 * (9 * (32 * fig8SrcNodes) + 32) + 4 ≤ 2 ^ 36 := by
  simp only [fig8SrcNodes]; bound_solve

section LiftRePhases
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {decT : PublicKey → Option Pt} {lam : Pt} {ιW : Type} {W : OracleSpec ιW}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lRC" => liftReC C K Dh encPt encT decT lam I
local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "LiftF8" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam

private theorem elimDynRed_outerHLay_gen {n : ℕ} (hWin : RAMWordWindow w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryR 7 (reSampQC (sReFn (pos_of_ramWordWindow hWin)) qc))
    (R_ext : CostedReduction (dynExtOps aFig8Ops) (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_def : CostedReduction aFig8Ops (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInstDef : instDynRed LiftF8 defaultIdKey defaultIdKey R_ext = R_def)
    (hI : compNodes (lRC (pos_of_ramWordWindow hWin) (elimDynComp LiftF8 R_ext.init)) ≤
      9 * compNodes (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 defaultIdKey defaultIdKey R_ext.init)))
    (hH : compNodes (lRC (pos_of_ramWordWindow hWin) (elimDynComp LiftF8 R_ext.handle)) ≤
      9 * compNodes (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 defaultIdKey defaultIdKey R_ext.handle)))
    (hF : compNodes (lRC (pos_of_ramWordWindow hWin) (elimDynComp LiftF8 R_ext.finish)) ≤
      9 * compNodes (lRC (pos_of_ramWordWindow hWin) (instDynComp LiftF8 defaultIdKey defaultIdKey R_ext.finish)))
    (hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sReFn hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (elimDynRed LiftF8 R_ext)))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  subst hInstDef; intro hw0 f E_sess EC_re R_re
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0 (instDynRed LiftF8 defaultIdKey defaultIdKey R_ext)
  obtain ⟨hIdI, hIdH, hIdF⟩ := reSampR_phases_eq_gen (K := K) (decT := decT) hw0 (instDynRed LiftF8 defaultIdKey defaultIdKey R_ext)
  rw [hIdI] at hNI; rw [hIdH] at hNH; rw [hIdF] at hNF; dsimp only [instDynRed] at hNI hNH hNF
  obtain ⟨hPhI, hPhH, hPhF⟩ := elimDynRed_liftReC_phases_gen (K := K) (decT := decT) hw0 R_ext
  exact outerHLay_of_nodes (n := n) (C_R := 7) (N := 9 * (32 * fig8SrcNodes) + 32)
    hWin le_rfl dynFsNodes_fits7 qc hqc (elimDynRed LiftF8 R_ext)
    ⟨by rw [hPhI]; exact (compNodes_wrapInit _).trans (Nat.add_le_add_right (hI.trans (Nat.mul_le_mul_left 9 (hNI.trans (Nat.mul_le_mul_left 32 hSrcDef.1)))) 32),
     by rw [hPhH]; exact (compNodes_wrapHdl _).trans (Nat.add_le_add_right (hH.trans (Nat.mul_le_mul_left 9 (hNH.trans (Nat.mul_le_mul_left 32 hSrcDef.2.1)))) 32),
     by rw [hPhF]; exact (compNodes_wrapFin _).trans (Nat.add_le_add_right (hF.trans (Nat.mul_le_mul_left 9 (hNF.trans (Nat.mul_le_mul_left 32 hSrcDef.2.2)))) 32)⟩

end LiftRePhases

private theorem elimDynRed_echoEval {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool)
    (R_stat : CostedReduction O I G Cd .unit .unit .bool .bool) (hInst : instDynRed L idA idB R_ext = R_stat) :
    ∀ Z,
      ({ σ := (elimDynRed L R_ext).σ, init := (elimDynRed L R_ext).init, handle := (elimDynRed L R_ext).handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle, finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd .unit .unit .bool .bool).eval (fun _ => Z) () := by
  subst hInst; intro Z
  let R_echo : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool :=
    { σ := R_ext.σ, init := R_ext.init, handle := R_ext.handle, finish := .ret (.var (.succ .zero)) }
  have hL :
      ({ σ := (elimDynRed L R_ext).σ, init := (elimDynRed L R_ext).init, handle := (elimDynRed L R_ext).handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction O I G Cd (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
      (elimDynRed L R_echo).eval (fun _ => Z) ((idA, idB), ()) := by
    dsimp only [R_echo, elimDynRed, elimDynComp, elimDynExpr, wkBotVar, Comp.renameM, Expr.renameM,
      ren3, CostedReduction.eval, CostedReduction.impl, Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get]
    refine bind_congr fun _ => bind_congr fun _ => ?_; simp only [pure_bind]; rfl
  rw [hL, elimDynRed_eval L idA idB R_echo (fun _ => Z) ()]; rfl

section AutoVars

variable {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι}

local notation "sSig" => atomicSig ℓ Pt

private theorem elimDynComp_queries_eq {O : Ops sSig} (L : PureOpLift ℓ Pt O) {I : Iface sSig T}
    (idA idB : IdentityKey) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
    {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp (dynExtOps O) I Γ t) :
    (elimDynComp L c).queries wQ wsQ = (instDynComp L idA idB c).queries wQ wsQ := by
  induction c <;> simp only [elimDynComp, instDynComp, Comp.queries, *]

/-- Exact per-phase unlifted query-count equality between `elimDynRed` and `instDynRed`. -/
theorem elimDynRed_phases_queries_eq {O : Ops sSig} (L : PureOpLift ℓ Pt O) {κ : Type} {I : Iface sSig T}
    {G : OracleSpec κ} {Cd : GameCodec sSig G} {rIn aIn aOut out : Ty sSig}
    (idA idB : IdentityKey) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) :
    (elimDynRed L R).init.queries wQ wsQ = (instDynRed L idA idB R).init.queries wQ wsQ ∧
    (elimDynRed L R).handle.queries wQ wsQ = (instDynRed L idA idB R).handle.queries wQ wsQ ∧
    (elimDynRed L R).finish.queries wQ wsQ = (instDynRed L idA idB R).finish.queries wQ wsQ := by
  dsimp only [elimDynRed, instDynRed]
  simp only [Comp.queries, comp_queries_renameM, elimDynComp_queries_eq L idA idB wQ wsQ, Nat.zero_add, Nat.add_zero]
  exact ⟨trivial, trivial, trivial⟩

/-- Exact unlifted `totalQueries` equality between `elimDynRed` and `instDynRed`. -/
theorem elimDynRed_totalQueries_eq {O : Ops sSig} (L : PureOpLift ℓ Pt O) {κ : Type} {I : Iface sSig T}
    {G : OracleSpec κ} {Cd : GameCodec sSig G} {rIn aIn aOut out : Ty sSig}
    (idA idB : IdentityKey) (wQ : I.Tag → ℕ) (wsQ : I.smp.Samp → ℕ)
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) (qRun : ℕ) :
    (elimDynRed L R).totalQueries wQ wsQ qRun = (instDynRed L idA idB R).totalQueries wQ wsQ qRun := by
  obtain ⟨hI, hH, hF⟩ := elimDynRed_phases_queries_eq L idA idB wQ wsQ R
  simp only [CostedReduction.totalQueries, hI, hH, hF]

end AutoVars

/-- Exact lifted `totalQueries` equality after `fig8ToSessOps` + `liftRed` on `sessTblL` / `ptStbl`. -/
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

private theorem elimDynRed_wOpSamp_le_of_totalCost {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW κ : Type} {W : OracleSpec ιW}
    {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) G Cd rIn aIn aOut out)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd (dynInTy rIn) aIn aOut out)
    (hR_dyn : R_dyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_stat)
    {qRun c : ℕ} (hc : R_stat.totalCost qRun ≤ c) :
    (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (fig8ToSessOps K decT R_dyn)).totalQueries
        (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))
        (fun _ => 0) qRun ≤ c := by
  subst hR_dyn hInst
  rw [liftRed_fig8ToSessOps_elimDynRed_totalQueries_eq K decT idA idB R_ext]
  refine (liftRed_totalQueries_wOpSamp_le_totalCost
    (fun o ho => atomicSessionOps_tabled_cost_pos (ℓ := ℓ) (Pt := Pt) (W := W) o ho)
    (fun s hs => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | (solve | cases hs) | simp [ReductionDsl.AtomicUnifBase.cost])
    (fig8ToSessOps K decT (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext)) qRun).trans ?_
  rwa [fig8ToSessOps_totalCost]

section NatCodecAssembly

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBase" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" hWin:max => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
local notation "J_reOf" hWin:max => reSampI sBase (sReFn hWin)
local notation "E_s" => sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
local notation "EC_reOf" hWin:max qc:max => reSampEC (sReFn hWin) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)
local notation "LiftF8" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "lRC" hWin:max c:max => liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) c

omit [Inhabited Pt] [OracleRangeCodec W] in
private theorem elimDynRed_dfSimPkg_to_natCodecHolesRB_with_outMatch (hWin : RAMWordWindow w)
    (hLawfulPt : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (J_reOf hWin)} (hfin : GsuppFiniteAll (J_reOf hWin) Ans)
    (qc : QueryCode sBase) {Q_in : (Fig8DFG Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (R_init : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin) [dynInTy .unit] (Ty.prod .unit (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_hdl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin) [Ty.prod R_ext.σ (IdsT ℓ Pt), (fig8SmCodecDF ℓ Pt).Q] (Ty.prod (fig8SmCodecDF ℓ Pt).R (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_fin : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin) [Ty.prod R_ext.σ (IdsT ℓ Pt), .bool] .bool)
    (hPh : R_init = wrapInit (lRC hWin (elimDynComp LiftF8 R_ext.init)) ∧
      R_hdl = wrapHdl (lRC hWin (elimDynComp LiftF8 R_ext.handle)) ∧
      R_fin = wrapFin (lRC hWin (elimDynComp LiftF8 R_ext.finish)))
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool)
    (hInst : instDynRed LiftF8 idA idB R_ext = R_id)
    (pkg : DFSimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc Q_in qFuel xI xS xF R_id)
    (hGen : let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) hI
      let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin)
        (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
        { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
      @RedGenOK1 _ _ _ _ (J_reOf hWin) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none
        (aEnc ℓ Pt) Ans E_s (EC_reOf hWin qc) R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc t ∧ (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : dfStepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → dfStepTS ℓ w n q ≤ tS)
    (hLay : LayoutOK FB HB dst (compReq E_s (EC_reOf hWin qc) R_init) ∧
      LayoutOK FB HB dst (compReq E_s (EC_reOf hWin qc) R_hdl) ∧
      LayoutOK FB HB dst (compReq E_s (EC_reOf hWin qc) R_fin) ∧ sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔOfCosts : (lRC hWin (elimDynComp LiftF8 R_ext.init)).cost ≤ (lRC hWin (instDynComp LiftF8 idA idB R_ext.init)).cost →
      (lRC hWin (elimDynComp LiftF8 R_ext.handle)).cost ≤ (lRC hWin (instDynComp LiftF8 idA idB R_ext.handle)).cost →
      (lRC hWin (elimDynComp LiftF8 R_ext.finish)).cost ≤ (lRC hWin (instDynComp LiftF8 idA idB R_ext.finish)).cost →
      tD + (35 * R_init.cost + xI) ≤ Δ ∧ tD + (35 * R_hdl.cost + xS) ≤ Δ ∧ tD + (35 * R_fin.cost + xF) ≤ Δ) :
    let hw0 := pos_of_ramWordWindow hWin
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (J_reOf hWin)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
      { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
    let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ (J_reOf hWin) _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_s (EC_reOf hWin qc) R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8DFG Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT (J_reOf hWin)))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp (J_reOf hWin) Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))),
          Fig8DFRMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_s (EC_reOf hWin qc) R_re.handle XS ∧ ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_s (EC_reOf hWin qc) R_re.finish XF ∧ ∀ k s b, k ≤ qFuel → Reach_dyn k s →
          XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
          compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodecDF ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  subst hInst; intro hw0 BR R_re _cc
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨⟨hcI, hcH, hcF⟩, hXInitEx, hXStepEx, hXFinEx, hFitsInit, hFitsStepFree, hFitsFinFree,
      hOutDF, hReachInit, hReachStep⟩ :=
    elimDynRed_simPkg_phases_transfer hWin hfin qc idA idB R_ext R_init R_hdl R_fin hPh hNo
      (fun tq r => Fig8DFRMatch tq r ∧ Fig8DFROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      pkg.Reach pkg.reachVal pkg.qinVal pkg.fitsInit pkg.fitsStep pkg.fitsFin
      pkg.xInit pkg.xStep pkg.xFin pkg.reachInit pkg.reachStep
      (fun k tq s hk htq hs hsv hqv v hv =>
        let hm := pkg.outMatch k tq s hk htq hs hsv hqv v hv
        ⟨hm.1, hm.2.1⟩)
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔOfCosts hcI hcH hcF
  exact ⟨fun k s => pkg.Reach k s.1 ∧ s.2 = (idA, idB),
    natCodecHolesRB_df_of_abstract_R_re hWin hLawfulPt hPt hI qc idA idB R_re
      (fun k s => pkg.Reach k s.1 ∧ s.2 = (idA, idB)) hGen
      hQin hQMaxFit htD htS_min htS hLayI hLayS hLayF hHBq hWidth hΔI hΔS hΔF
      hXInitEx hXStepEx hXFinEx hFitsInit hFitsStepFree hFitsFinFree hOutDF hReachInit hReachStep,
    fun k tq s hk htq hR v hv =>
      let ⟨hm, hob⟩ := hOutDF k tq s hk htq hR v hv
      ⟨hm, (fig8DFROutBound_iff_fig8ROutBound v.1).mp hob⟩,
    hXStepEx, hXFinEx, hFitsStepFree, hFitsFinFree⟩

end NatCodecAssembly

/-! ## §5. Standalone `LayoutOK`, `outerDFDelta` Budgets, Query Bounds, & 6-Tuple `NatCodecHolesRB` (`#56` & `#59`) -/

set_option quotPrecheck false in
local notation "FsRedT" ℓV:max PtV:max CV:max DhV:max encPtV:max encTV:max lamV:max rInV:max =>
  CostedReduction (atomicFig8Ops ℓV PtV CV DhV encPtV encTV lamV)
    (withAtomicSmp (fsaeadHeaderIface ℓV PtV)) (Fig8DFG PtV ℓV) (fig8SmCodecDF ℓV PtV) rInV .unit .bool .bool
set_option quotPrecheck false in
local notation "FsExtRedT" ℓV:max PtV:max CV:max DhV:max encPtV:max encTV:max lamV:max =>
  CostedReduction (dynExtOps (atomicFig8Ops ℓV PtV CV DhV encPtV encTV lamV))
    (withAtomicSmp (fsaeadHeaderIface ℓV PtV)) (Fig8DFG PtV ℓV) (fig8SmCodecDF ℓV PtV) .unit .unit .bool .bool
set_option quotPrecheck false in
local notation "FsQC" ℓV:max wV:max nV:max qV:max PtV:max CV:max KV:max DhV:max encPtV:max encTV:max decTV:max lamV:max hw0V:max =>
  fsSessQueryCode_opCap (ℓ := ℓV) (Pt := PtV) (C := CV) (K := KV) (Dh := DhV) (encPt := encPtV)
    (encT := encTV) (decT := decTV) (lam := lamV) wV hw0V (sessOpAnsCap ℓV) (fsAnsCap ℓV qV nV) fsCapNat
set_option quotPrecheck false in
local notation "FsAns" ℓV:max wV:max nV:max qV:max PtV:max CV:max KV:max DhV:max encPtV:max encTV:max decTV:max lamV:max =>
  fsChalAnsA_opCap (ℓ := ℓV) (Pt := PtV) (C := CV) (K := KV) (Dh := DhV) (encPt := encPtV)
    (encT := encTV) (decT := decTV) (lam := lamV) wV (sessOpAnsCap ℓV) (fsAnsCap ℓV qV nV) fsCapNat
set_option quotPrecheck false in
local notation "FsReFn" ℓV:max wV:max PtV:max CV:max KV:max DhV:max encPtV:max encTV:max decTV:max lamV:max hw0V:max =>
  sessReSampFn ℓV PtV (FsG PtV ℓV) CV KV DhV encPtV encTV decTV lamV (fsaeadHeaderIface ℓV PtV) wV hw0V
set_option quotPrecheck false in
local notation "FsLRC" CV:max KV:max DhV:max encPtV:max encTV:max decTV:max lamV:max ℓV:max PtV:max hw0V:max cV:max =>
  liftReC CV KV DhV encPtV encTV decTV lamV (fsaeadHeaderIface ℓV PtV) hw0V cV

private theorem outerFs_hLay_closed {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_ext : FsExtRedT ℓ Pt C Dh encPt encT lam)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_def : FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (hInstDef : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext = R_def)
    (hSrcDef : compNodes R_def.init ≤ fig8SrcNodes ∧
      compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin
    let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT lam hw0
    let f := FsReFn ℓ w Pt C K Dh encPt encT decT lam hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
  intro hw0 qcFs f E_sess EC_re R_re
  let Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f) :=
    FsAns ℓ w n q Pt C K Dh encPt encT decT lam
  have hfin : GsuppFiniteAll _ Ans :=
    fs_gsuppFiniteAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat) (capMax := outerPrimCap ℓ)
      hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) f
  obtain ⟨_, _, _, hNI, _⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin Ans hfin qcFs defaultIdKey defaultIdKey R_ext.init hNo.1
  obtain ⟨_, _, _, hNH, _⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin Ans hfin qcFs defaultIdKey defaultIdKey R_ext.handle hNo.2.1
  obtain ⟨_, _, _, hNF, _⟩ :=
    liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin Ans hfin qcFs defaultIdKey defaultIdKey R_ext.finish hNo.2.2
  exact elimDynRed_outerHLay_gen (K := K) (decT := decT) (n := n) hWin qcFs (fsOpCap_queryR hw0 (by decide))
    R_ext R_def hInstDef hNI hNH hNF hSrcDef

private theorem handle_cost_le_of_totalCost_cap {ℓ q qep_c : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (hq1 : 1 ≤ q) (hq192 : q < 2 ^ 192) (hqep : qep_c ≤ q + 4)
    (R₀ : FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (hTot : R₀.totalCost q ≤ ratchetCostBudgetN q (qep_c + 1)) : R₀.handle.cost ≤ 206381056 * (q + 2) := by
  have h5 : 5 ≤ 2 ^ 192 := Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by bound_solve))
  have hlog : Nat.log 2 (qep_c + 1) < 193 := Nat.log_lt_of_lt_pow (by bound_solve) (by rw [pow_succ]; bound_solve)
  have hb : maxForwardJumps + (Nat.log 2 (qep_c + 1) + 1) ≤ 25193 := by
    have : maxForwardJumps = 25000 := rfl; bound_solve
  have hBdg : ratchetCostBudgetN q (qep_c + 1) ≤ q * (206381056 * (q + 2)) := by
    unfold ratchetCostBudgetN; rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left (2 ^ 12)
      (Nat.mul_le_mul (by nlinarith : (q + 1) ^ 2 ≤ q * (2 * (q + 2))) hb)).trans_eq (by ring)
  have hStep : R₀.handle.cost ≤ max (withAtomicSmp (fsaeadHeaderIface ℓ Pt)).uCost
      (R₀.handle.cost + (fig8SmCodecDF ℓ Pt).codecCost) := (Nat.le_add_right _ _).trans (le_max_right _ _)
  have hqHdl : q * R₀.handle.cost ≤ q * (206381056 * (q + 2)) := by
    have hm := Nat.mul_le_mul_left q hStep; unfold CostedReduction.totalCost at hTot
    exact (hm.trans (by bound_solve)).trans (hTot.trans hBdg)
  exact Nat.le_of_mul_le_mul_left hqHdl (by bound_solve)

private theorem ite_red_handle_cost {S : Sig} {O : Ops S} {ιT : Type} {T : OracleSpec ιT}
    {I : Iface S T} {ιS : Type} {Src : OracleSpec ιS} {Cd : GameCodec S Src}
    {rIn aIn aOut out : Ty S} (P : Prop) [instP : Decidable P]
    (R₁ R₂ : CostedReduction O I Src Cd rIn aIn aOut out) :
    (if P then R₁ else R₂).handle.cost = if P then R₁.handle.cost else R₂.handle.cost := by
  cases instP <;> rfl

private theorem clamped_fs_handle_cost_le_gen {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hq1 : 1 ≤ q)
    (sel : CryptoVerification.E2E.SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam →
      FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (P : Prop) [Decidable P]
    (hLe : ∀ qep', qep' ≤ q + 4 → (qep' = qep ∨ (qep' = q + 4 ∧ P)) →
      (sel (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep' q)).totalCost q ≤
        ratchetCostBudgetN q (qep' + 1))
    (hGt : q + 4 < qep → sel (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q) =
      if P then sel (v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q)
      else dummyFig8SmDFRed ℓ C Dh encPt encT lam (fsaeadHeaderIface ℓ Pt)) :
    (sel (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)).handle.cost ≤
      206381056 * (q + 2) := by
  have hq192 : q < 2 ^ 192 := fig8_q_lt_of_slice hWin hW
  by_cases hqep : qep ≤ q + 4
  · exact handle_cost_le_of_totalCost_cap hq1 hq192 hqep _ (hLe qep hqep (.inl rfl))
  · rw [hGt (Nat.lt_of_not_ge hqep), ite_red_handle_cost]; split_ifs with hc
    · have hClEq : v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q =
          v1SessionRedsHaltedRaw (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam (q + 4) q := by
        rw [v1SessionRedsHaltedClamped_eq,
          clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam le_rfl]
      rw [← hClEq]
      exact handle_cost_le_of_totalCost_cap hq1 hq192 le_rfl _ (hLe (q + 4) le_rfl (.inr ⟨rfl, hc⟩))
    · change 5 ≤ 206381056 * (q + 2); bound_solve

private theorem outerFs_dyn_delta_of_id_costs {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_ext : FsExtRedT ℓ Pt C Dh encPt encT lam) (R_id : FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_id)
    (hIdHCost : OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) R_id)
    (hIdHdlSrc : R_id.handle.cost ≤ 206381056 * (q + 2))
    (hcI : (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost)
    (hcH : (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost)
    (hcF : (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := FsReFn ℓ w Pt C K Dh encPt encT decT lam hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q ∧
    outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q := by
  subst hInst; intro hw0 f R_re
  let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
  have hIdHdlRe : (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT (instDynRed LiftF idA idB R_ext)))).handle.cost ≤
      20 * (206381056 * (q + 2)) := by
    have e2 := liftC_cost_le (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (stbl := ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
      (atomicSessionOps_cost_pos (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
        (encPt := encPt) (encT := encT) (decT := decT) (lam := lam))
      (postLe_sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (inlOpsC (inlOpsC (instDynRed LiftF idA idB R_ext).handle))
    simp only [inlOpsC_cost] at e2; dsimp only [reSampR]; rw [cost_reSampC]
    exact (dropSamplePtC_cost _ _).trans_le (e2.trans (Nat.mul_le_mul_left 20 hIdHdlSrc))
  obtain ⟨hBI0, _, hBF0⟩ := hIdHCost
  obtain ⟨hIdI, hIdH, hIdF⟩ :=
    reSampR_phases_eq_gen (I := fsaeadHeaderIface ℓ Pt) (K := K) (decT := decT) hw0
      (instDynRed LiftF idA idB R_ext)
  rw [hIdI] at hBI0; rw [hIdH] at hIdHdlRe; rw [hIdF] at hBF0
  dsimp only [instDynRed] at hBI0 hIdHdlRe hBF0
  obtain ⟨hdI, hdH, hdF⟩ :=
    elimDynRed_liftReC_cost_le_gen (I := fsaeadHeaderIface ℓ Pt) (K := K) (decT := decT) hw0 R_ext
  have hI_le : R_re.init.cost ≤ outerPhaseCostCap q + 32 :=
    hdI.trans (Nat.add_le_add_right (hcI.trans hBI0) 32)
  have hH_le : R_re.handle.cost ≤ outerPhaseCostCap q := by
    have hc := hdH.trans (Nat.add_le_add_right (hcH.trans hIdHdlRe) 32)
    have h1 : 20 * (206381056 * (q + 2)) + 32 ≤ (20 * 206381056 + 32) * (q + 2) := by
      rw [← Nat.mul_assoc, Nat.add_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 32 (Nat.succ_pos _)) _
    exact hc.trans (h1.trans (Nat.mul_le_mul_right (q + 2) (by decide : 20 * 206381056 + 32 ≤ 2 ^ 40)))
  have hF_le : R_re.finish.cost ≤ outerPhaseCostCap q + 32 :=
    hdF.trans (Nat.add_le_add_right (hcF.trans hBF0) 32)
  exact ⟨by have hm := Nat.mul_le_mul_left 35 hI_le; dsimp only [outerDFDelta, outerDFXI, outerDFXS]; bound_solve,
    Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 35 hH_le) _) _,
    by have hm := Nat.mul_le_mul_left 35 hF_le; dsimp only [outerDFDelta, outerDFXF, outerDFXS]; bound_solve⟩

/-! ### Lifted `wOpSamp` & Syntactic / Semantic Target-Query Bounds (`#56` & `#59`) -/

private theorem dfAdv_of_isQueryBoundP {ℓ q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {A : Fig8AdvDF Pt ℓ}
    (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) : (qbClasses Pt ℓ 0 q).df A :=
  hA.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢

set_option quotPrecheck false in
local notation "FsWOpLe" ℓ:max Pt:max C:max K:max Dh:max encPt:max encT:max decT:max lam:max qep:max q:max R:max =>
  (liftRed (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
    (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
    (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
    (fig8ToSessOps K decT R)).totalQueries
      (wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
        (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)))
      (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1)

section FsQVars
variable {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
include idA idB

theorem dynBFs2_wOpSamp_le
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    FsWOpLe ℓ Pt C K Dh encPt encT decT lam qep q
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t) :=
  elimDynRed_wOpSamp_le_of_totalCost K decT (fsaeadHeaderIface ℓ Pt) idA idB _ _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 2)) t)
    (by rw [← ratchetCostBudget_eq_native]
        exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep q).2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1)

theorem dynBFs3_wOpSamp_le
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    FsWOpLe ℓ Pt C K Dh encPt encT decT lam qep q
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t) :=
  elimDynRed_wOpSamp_le_of_totalCost K decT (fsaeadHeaderIface ℓ Pt) idA idB _ _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 3)) t)
    (by rw [← ratchetCostBudget_eq_native]
        exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep q).2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).1)

theorem dynBFsU_wOpSamp_le
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    FsWOpLe ℓ Pt C K Dh encPt encT decT lam qep q
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) :=
  elimDynRed_wOpSamp_le_of_totalCost K decT (fsaeadHeaderIface ℓ Pt) idA idB _ _ rfl _
    (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t)
    (by rw [← ratchetCostBudget_eq_native]
        exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la).1)

theorem dynBFs_totalQueries_eq (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (wQ : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (wsQ : (fsaeadHeaderIface ℓ Pt).smp.Samp → ℕ) (qRun : ℕ) :
    (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).totalQueries wQ wsQ qRun =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs
        stage la j tL t).totalQueries wQ wsQ qRun := by
  rw [← dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL t]
  exact elimDynRed_totalQueries_eq (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB wQ wsQ _ qRun

theorem dynBFsU_totalQueries_eq (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ)
    (wQ : (fsaeadHeaderIface ℓ Pt).Tag → ℕ) (wsQ : (fsaeadHeaderIface ℓ Pt).smp.Samp → ℕ) (qRun : ℕ) :
    (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).totalQueries wQ wsQ qRun =
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs_u
        stage la j tL par t).totalQueries wQ wsQ qRun := by
  rw [← dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t]
  exact elimDynRed_totalQueries_eq (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB wQ wsQ _ qRun

end FsQVars

private def dummyMlKem : MlKem :=
  ⟨fun _ => List.Vector.replicate 2400 0#8, fun _ _ => none, fun _ _ => List.Vector.replicate 128 0#8,
   fun _ _ _ => List.Vector.replicate 32 0#8, fun _ _ => false⟩

private theorem totalQueries_and_handle_le {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {q : ℕ} (hq : 0 < q) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hTot : R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q) :
    R.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧ R.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
  ⟨hTot, Nat.le_of_mul_le_mul_left (by unfold CostedReduction.totalQueries at hTot; bound_solve) hq⟩

section FsQLeVars
variable {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

theorem dynBFs2_totalQueries_le
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t
    R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧ R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
  totalQueries_and_handle_le (by bound_solve) _ (by
    rw [dynBFs_totalQueries_eq C dummyMlKem defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam]
    exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C dummyMlKem defaultIdKey defaultIdKey
      Dh encPt encT (fun _ => none) lam qep q).2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).2.2.1)

theorem dynBFs3_totalQueries_le
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t
    R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧ R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
  totalQueries_and_handle_le (by bound_solve) _ (by
    rw [dynBFs_totalQueries_eq C dummyMlKem defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam]
    exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C dummyMlKem defaultIdKey defaultIdKey
      Dh encPt encT (fun _ => none) lam qep q).2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la).2.2.1)

theorem dynBFsU_totalQueries_le
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    let R_dyn := dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t
    R_dyn.totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q ∧ R_dyn.handle.queries (fun _ => 1) (fun _ => 0) ≤ 2 :=
  totalQueries_and_handle_le (by bound_solve) _ (by
    rw [dynBFsU_totalQueries_eq C dummyMlKem defaultIdKey defaultIdKey Dh encPt encT (fun _ => none) lam]
    exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C dummyMlKem defaultIdKey defaultIdKey
      Dh encPt encT (fun _ => none) lam qep q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la).2.2.1)

end FsQLeVars

set_option quotPrecheck false in
local notation "FsQPair" KV:max idAV:max idBV:max decTV:max qV:max AV:max RV:max =>
  MakesAtMostQueries (CostedReduction.eval RV (fun _ => AV) ((idAV, idBV), ())) (fsQ qV) ∧
  IsQueryBoundP (CostedReduction.eval (fig8ToSessOps KV decTV RV) (fun _ => AV) ((idAV, idBV), ()))
    (fun qy => qy.isRight = true) (fsQ qV)

section FsQPairVars
variable {ℓ qep q : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

private theorem dynBFs_eval_isQueryBoundP_of {R_dyn : FsRedT ℓ Pt C Dh encPt encT lam (dynInTy .unit)}
    {R_stat : FsRedT ℓ Pt C Dh encPt encT lam .unit} {A : Fig8AdvDF Pt ℓ}
    (hEval : R_dyn.eval (fun _ => A) ((idA, idB), ()) = R_stat.eval (fun _ => A) ())
    (h1 : MakesAtMostQueries (R_stat.eval (fun _ => A) ()) (fsQ q))
    (h2 : IsQueryBoundP ((fig8ToSessOps K decT R_stat).eval (fun _ => A) ()) (fun qy => qy.isRight = true) (fsQ q)) :
    FsQPair K idA idB decT q A R_dyn :=
  ⟨hEval ▸ h1, by rw [fig8ToSessOps_eval, hEval, ← fig8ToSessOps_eval K decT]; exact h2⟩

theorem dynBFs2_eval_isQueryBoundP_fsQ
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (A : Fig8AdvDF Pt ℓ) (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) :
    FsQPair K idA idB decT q A (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t) :=
  dynBFs_eval_isQueryBoundP_of C K idA idB Dh encPt encT decT lam
    (dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 2)) t (fun _ => A))
    (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).2.2.2.2.2.2.2.2.2.2.2.1 t ht A (dfAdv_of_isQueryBoundP hA)).2 j hj stage la)
    ((outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q).B_fs2
      t ht j hj stage la A (dfAdv_of_isQueryBoundP hA))

theorem dynBFs3_eval_isQueryBoundP_fsQ
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (A : Fig8AdvDF Pt ℓ) (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) :
    FsQPair K idA idB decT q A (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t) :=
  dynBFs_eval_isQueryBoundP_of C K idA idB Dh encPt encT decT lam
    (dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - 3)) t (fun _ => A))
    (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).2.2.2.2.2.2.2.2.2.2.2.2.1 t ht A (dfAdv_of_isQueryBoundP hA)).2 j hj stage la)
    ((outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q).B_fs3
      t ht j hj stage la A (dfAdv_of_isQueryBoundP hA))

theorem dynBFsU_eval_isQueryBoundP_fsQ
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (A : Fig8AdvDF Pt ℓ) (hA : IsQueryBoundP A (fun qy => qy.isRight = true) q) :
    FsQPair K idA idB decT q A (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) :=
  dynBFs_eval_isQueryBoundP_of C K idA idB Dh encPt encT decT lam
    (dynBFsU_eval (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t (fun _ => A))
    (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
      qep q).2.2.2.2.2.2.2.2.2.2.2.2.2 tL htL par t ht A (dfAdv_of_isQueryBoundP hA)).2 j hj stage la)
    ((outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT lam qep q).B_fs_u
      tL htL par t ht j hj stage la A (dfAdv_of_isQueryBoundP hA))

end FsQPairVars

/-! ### Closed 6-Tuple `NatCodecHolesRB` & Agreement Theorems (`#56` `dynBFs` & `#59` `dynBFsU`) -/

set_option quotPrecheck false in
local notation "DynFsNat6" ℓ:max w:max n:max q:max Pt:max hWin:max C:max K:max idA:max idB:max Dh:max encPt:max encT:max decT:max lam:max Rd:max =>
  let hw0 := pos_of_ramWordWindow hWin
  let R_dyn := Rd
  let qcFs := fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w hw0 (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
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
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) w (sessOpAnsCap ℓ) (fsAnsCap ℓ q n) fsCapNat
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
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))

section FsNat6Vars
variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hℓ hq32 hW hLaw hPtF

omit [Inhabited Pt] hq32 in
private theorem dynBFs_natCodecHolesRB_of_pkg
    (R_ext : FsExtRedT ℓ Pt C Dh encPt encT lam)
    (R_dyn : FsRedT ℓ Pt C Dh encPt encT lam (dynInTy .unit))
    (hDynEq : R_dyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (R_id R_def : FsRedT ℓ Pt C Dh encPt encT lam .unit)
    (hInstEq : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext = R_id)
    (hInstDef : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext = R_def)
    (hSrcNodes : compNodes R_def.init ≤ fig8SrcNodes ∧
      compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes)
    (hPkg0 : DFSimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (FsAns ℓ w n q Pt C K Dh encPt encT decT lam)
      (FsQC ℓ w n q Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (outerDFQinOf Pt ℓ w n) q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF R_id)
    (hGen : let hw0 := pos_of_ramWordWindow hWin
      let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT lam hw0
      let f := FsReFn ℓ w Pt C K Dh encPt encT decT lam hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
        (fsaeadHeaderWireBij ℓ Pt)
      let Ans : AnsPred J_re := FsAns ℓ w n q Pt C K Dh encPt encT decT lam
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qcFs))
        (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
          (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))))
    (hCost : OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) R_id)
    (hHdl : R_id.handle.cost ≤ 206381056 * (q + 2)) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam R_dyn := by
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  obtain ⟨htD, htS_min, htS, hWidth, _, _, _⟩ := outerDFBudgetOK_ruled hWin hℓ hW (q := q)
  let hw0 := pos_of_ramWordWindow hWin
  let f := FsReFn ℓ w Pt C K Dh encPt encT decT lam hw0
  have hfin : GsuppFiniteAll _ _ := fs_gsuppFiniteAll_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (w := w) (capNat := fsCapNat)
    (capMax := outerPrimCap ℓ) hLaw (sessOpAnsCap_le_primCap ℓ) (fsAnsCap ℓ q n) f
  rcases R_dyn with ⟨σ_d, i_d, h_d, f_d⟩
  have hσ : σ_d = Ty.prod R_ext.σ (IdsT ℓ Pt) := congrArg CostedReduction.σ hDynEq
  subst hσ
  have hmk : i_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).init ∧
      h_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle ∧
      f_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).finish := by
    injection hDynEq with _ h1 h2 h3; exact ⟨h1, h2, h3⟩
  let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT (CostedReduction.mk (Ty.prod R_ext.σ (IdsT ℓ Pt)) i_d h_d f_d)))
  have hPh :
      R_re.init = wrapInit (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ∧
      R_re.handle = wrapHdl (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ∧
      R_re.finish = wrapFin (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) := by
    rcases hmk with ⟨rfl, rfl, rfl⟩
    exact elimDynRed_liftReC_phases_gen (K := K) (decT := decT) hw0 R_ext
  have hLay :
      let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT lam hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qcFs)
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK (outerFB ℓ n) (outerHB ℓ n) outerDst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ outerHB ℓ n := by
    rcases hmk with ⟨rfl, rfl, rfl⟩
    exact outerFs_hLay_closed (n := n) (q := q) hWin hLaw C K Dh encPt encT decT lam
      R_ext hNo R_def hInstDef hSrcNodes
  have hΔ :
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost →
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost →
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
      (FsLRC C K Dh encPt encT decT lam ℓ Pt hw0
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost →
      outerDFTD ℓ n + (35 * R_re.init.cost + outerDFXI ℓ q) ≤ outerDFDelta ℓ n q ∧
      outerDFTD ℓ n + (35 * R_re.handle.cost + outerDFXS ℓ n q) ≤ outerDFDelta ℓ n q ∧
      outerDFTD ℓ n + (35 * R_re.finish.cost + outerDFXF) ≤ outerDFDelta ℓ n q := by
    intro hcI hcH hcF; rcases hmk with ⟨rfl, rfl, rfl⟩
    exact outerFs_dyn_delta_of_id_costs hWin C K idA idB Dh encPt encT decT lam
      R_ext R_id hInstEq hCost hHdl hcI hcH hcF
  exact elimDynRed_dfSimPkg_to_natCodecHolesRB_with_outMatch (Δ := outerDFDelta ℓ n q)
    hWin hLaw hPt (fsaeadHeaderWireBij ℓ Pt) hfin
    (FsQC ℓ w n q Pt C K Dh encPt encT decT lam hw0)
    idA idB R_ext R_re.init R_re.handle R_re.finish hPh
    hNo R_id hInstEq hPkg0 hGen outerDFQinOf_hQin (outerDF_qMaxFit hWin hℓ hW) htD htS_min htS
    hLay hWidth hΔ

omit [Inhabited Pt] in
private theorem dynBFs23_natCodecHolesRB (d t : ℕ) (ht : t ∈ Finset.Ico d (qep + 1 + 2))
    (j : ℕ) (hj : j < q) (stage la : Bool)
    (hSrc : let Rd := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).B_fs stage la j (some (t - d)) t
      compNodes Rd.init ≤ fig8SrcNodes ∧ compNodes Rd.handle ≤ fig8SrcNodes ∧ compNodes Rd.finish ≤ fig8SrcNodes)
    (hPkg : DFSimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (FsAns ℓ w n q Pt C K Dh encPt encT decT lam)
      (FsQC ℓ w n q Pt C K Dh encPt encT decT lam (pos_of_ramWordWindow hWin))
      (outerDFQinOf Pt ℓ w n) q (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j (some (t - d)) t))
    (hCost : OuterDFHCost hWin q (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).B_fs stage la j (some (t - d)) t))
    (hBdg : ∀ qep', t ∈ Finset.Ico d (qep' + 1 + 2) →
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep' q).B_fs stage la j (some (t - d)) t).totalCost q ≤
        ratchetCostBudgetN q (qep' + 1)) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t) := by
  have hNo : noLIdsC (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t).init = true ∧
      noLIdsC (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t).handle = true ∧
      noLIdsC (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t).finish = true :=
    noLIdsRed_dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t
  have hGen := dynBFs_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam stage la j (some (t - d)) t
  have hHdl := clamped_fs_handle_cost_le_gen hWin hW C K idA idB Dh encPt encT decT lam
    (by omega) (fun R => R.B_fs stage la j (some (t - d)) t) (t < (q + 4) + 1 + 2)
    (fun qep' _ h => hBdg qep' (by
      rcases h with rfl | ⟨rfl, hP⟩
      · exact ht
      · exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, by omega⟩))
    (fun hgt => by
      rw [v1SessionRedsHaltedClamped_eq,
        clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam hgt]; rfl)
  with_reducible
    exact dynBFs_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
      (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t)
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - d)) t) rfl
      hNo _ _
      (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j (some (t - d)) t)
      (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j (some (t - d)) t)
      hSrc hPkg hGen hCost hHdl

theorem dynBFs2_natCodecHolesRB
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 2)) t) :=
  dynBFs23_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam 2 t ht j hj stage la
    (B_fs_srcNodes_of_bounds2 hWin hW
      (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
      t ht j hj stage la)
    (dfPkg_B_fs2 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (outerDFHCost_B_fs2 hWin hW C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (fun qep' ht' => by
      rw [← ratchetCostBudget_eq_native]
      exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep' q).2.2.2.2.2.2.2.2.1 t ht').2.2 j hj stage la).1)

theorem dynBFs3_natCodecHolesRB
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j (some (t - 3)) t) :=
  dynBFs23_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam 3 t ht j hj stage la
    (B_fs_srcNodes_of_bounds3 hWin hW
      (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
      t ht j hj stage la)
    (dfPkg_B_fs3 hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (outerDFHCost_B_fs3 hWin hW C K idA idB Dh encPt encT decT lam t ht j hj stage la)
    (fun qep' ht' => by
      rw [← ratchetCostBudget_eq_native]
      exact (((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
        qep' q).2.2.2.2.2.2.2.2.2.1 t ht').2.2 j hj stage la).1)

theorem dynBFsU_natCodecHolesRB
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool) :
    DynFsNat6 ℓ w n q Pt hWin C K idA idB Dh encPt encT decT lam
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  have hNo : noLIdsC (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).init = true ∧
      noLIdsC (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).handle = true ∧
      noLIdsC (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t).finish = true :=
    noLIdsRed_dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t
  have hSrc := B_fs_u_srcNodes_of_bounds hWin hW
    (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q)
    tL htL par t ht j hj stage la
  have hPkg := dfPkg_B_fs_u hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL par t ht j hj stage la
  have hGen := dynBFsU_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam stage la j tL par t
  have hCost := outerDFHCost_B_fs_u hWin hW C K idA idB Dh encPt encT decT lam tL htL par t ht j hj stage la
  have hHdl := clamped_fs_handle_cost_le_gen hWin hW C K idA idB Dh encPt encT decT lam
    (by omega) (fun R => R.B_fs_u stage la j tL par t)
    (tL ∈ admissibleLastLeakGuesses 4 ((q + 4) + 1 + 1) ∧ t ∈ Finset.Ico (healEpoch tL) ((q + 4) + 1 + 2))
    (fun qep' _ h => by
      rw [← ratchetCostBudget_eq_native]
      rcases h with rfl | ⟨rfl, htL', ht'⟩
      · exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          qep' q).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la).1
      · exact ((((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam
          (q + 4) q).2.2.2.2.2.2.2.2.2.2.1 tL htL' par).2 t ht').2 j hj stage la).1)
    (fun hgt => by
      rw [v1SessionRedsHaltedClamped_eq,
        clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam hgt]; rfl)
  with_reducible
    exact dynBFs_natCodecHolesRB_of_pkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam
      (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) rfl
      hNo _ _
      (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL par t)
      (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL par t)
      hSrc hPkg hGen hCost hHdl

end FsNat6Vars

private theorem dynBFs_agree_and_congr_of_nat {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (R_ext : FsExtRedT ℓ Pt C Dh encPt encT 0) (rDyn : FsRedT ℓ Pt C Dh encPt encT 0 (dynInTy .unit))
    (hDynEq : rDyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) R_ext)
    (R_stat : FsRedT ℓ Pt C Dh encPt encT 0 .unit)
    (hInstEq : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) idA idB R_ext = R_stat)
    (hNatEx : let hw0 := pos_of_ramWordWindow hWin
      let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT 0 hw0
      let f := FsReFn ℓ w Pt C K Dh encPt encT decT 0 hw0
      let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt)) f
      let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0
        (fsaeadHeaderWireBij ℓ Pt)
      let Ans : AnsPred J_re := FsAns ℓ w n q Pt C K Dh encPt encT decT 0
      ∃ Reach_dyn : ℕ → rDyn.σ.denote → Prop,
        @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
          35 w RAMMacros.none (aEnc ℓ Pt) Ans (outerDFQinOf Pt ℓ w n)
          (sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w) (reSampEC f (sessBaseExtCodeC w hw0 qcFs))
          (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt)
            (fig8ToSessOps K decT rDyn)))
          (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n) (outerDFTS ℓ n q))
          (outerFB ℓ n) (outerHB ℓ n) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n q) outerDFXF (outerDFDelta ℓ n q)
          ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8DFG Pt ℓ))
            ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
          Reach_dyn ((idA, idB), ()) q)
    (hEval : ∀ Z : Fig8AdvDF Pt ℓ, rDyn.eval (fun _ => Z) ((idA, idB), ()) = R_stat.eval (fun _ => Z) ())
    (hWOp : FsWOpLe ℓ Pt C K Dh encPt encT decT 0 qep q rDyn)
    (hQOut : ∀ Z : Fig8AdvDF Pt ℓ, IsQueryBoundP Z (fun qy => qy.isRight = true) q →
      IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) (min (2 * q) (q + 2)))
    (hFit : DslRedWFit (sharedWF_fs Pt ℓ w n q) (sharedWF_df Pt ℓ w n q) (dfQueryFit Pt ℓ n) q R_stat) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let qcFs := FsQC ℓ w n q Pt C K Dh encPt encT decT 0 hw0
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
  have h := dynOuterDF_congr_and_agree_of_nat (sharedWF_fs Pt ℓ w n q)
    (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt) hWin hPtF C K idA idB Dh encPt encT decT
    (FsQC ℓ w n q Pt C K Dh encPt encT decT 0 (pos_of_ramWordWindow hWin))
    (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) R_ext) R_stat
    (chalA := fun g₀ x y => OuterDFChalAt.fsChalAnsA_at (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := 0) w 0 (fsAnsCap ℓ q n) fsCapNat (.inr (.inr g₀)) x y)
    (fun _ g₀ x' => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ le_rfl x' default
      (sharedWF_fs_default ℓ w n q _))
    (fun _ g₀ x' y hy => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
    hNatEx hEval
    (elimDynRed_echoEval (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) idA idB R_ext R_stat hInstEq)
    hWOp hQOut hFit
  exact ⟨h.2, h.1⟩

set_option quotPrecheck false in
local notation "DynFsAgree" Pt:max ℓ:max w:max n:max qep:max q:max hWin:max C:max K:max idA:max idB:max Dh:max encPt:max encT:max decT:max extraTbl:max hop2PrgParams:max hop2PrfParams:max proj:max =>
  let hw0 := pos_of_ramWordWindow hWin
  let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let R_dyn := dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q extraTbl
    hop2PrgParams hop2PrfParams (dynFig8XS ℓ n q)
  let M := dynSessionMapsAt P_args w q qep idA idB R_dyn
  let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
  let Kc := sessionClassesAbs Pt ℓ w n q
  let wfDF := sharedWF_df Pt ℓ w n q
  let wfFs := sharedWF_fs Pt ℓ w n q
  (∀ X, Kc.df X → AdvEqW wfFs (proj M X) (proj M_cl X)) ∧
  (∀ {X X'}, Kc.df X' → AdvEqW wfDF X X' → AdvEqW wfFs (proj M X) (proj M X'))

section FsAgreeVars
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
include hℓ hq32 hW hLaw hPtF

theorem dynSessionMapsAt_B_fs2_agree_and_congr
    (t : ℕ) (ht : t ∈ Finset.Ico 2 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun idx => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0 (extractPtPrfBaseIface ℓ Pt) :=
      fun idx => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx)) :
    DynFsAgree Pt ℓ w n qep q hWin C K idA idB Dh encPt encT decT extraTbl hop2PrgParams
      hop2PrfParams (fun M X => M.B_fs stage la j (some (t - 2)) t X) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF wfFs
  obtain ⟨Rd, hNat, _, _, _, _, _⟩ :=
    dynBFs2_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht j hj stage la
  exact dynBFs_agree_and_congr_of_nat hWin hPtF C K idA idB Dh encPt encT decT
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j (some (t - 2)) t) _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 2)) t) ⟨Rd, hNat⟩
    (fun Z => dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 2)) t (fun _ => Z))
    (dynBFs2_wOpSamp_le C K idA idB Dh encPt encT decT 0 t ht j hj stage la)
    (fun Z hZ => by
      have h0 := (outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q).B_fs2
        t ht j hj stage la Z (dfAdv_of_isQueryBoundP hZ)
      rwa [fig8ToSessOps_eval] at h0)
    (v1SessionRedsHaltedClamped_B_fs_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 stage la j (some (t - 2)) t)

theorem dynSessionMapsAt_B_fs3_agree_and_congr
    (t : ℕ) (ht : t ∈ Finset.Ico 3 (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun idx => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0 (extractPtPrfBaseIface ℓ Pt) :=
      fun idx => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx)) :
    DynFsAgree Pt ℓ w n qep q hWin C K idA idB Dh encPt encT decT extraTbl hop2PrgParams
      hop2PrfParams (fun M X => M.B_fs stage la j (some (t - 3)) t X) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF wfFs
  obtain ⟨Rd, hNat, _, _, _, _, _⟩ :=
    dynBFs3_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 t ht j hj stage la
  exact dynBFs_agree_and_congr_of_nat hWin hPtF C K idA idB Dh encPt encT decT
    (dynBFsExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j (some (t - 3)) t) _ rfl _
    (dynBFsExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 3)) t) ⟨Rd, hNat⟩
    (fun Z => dynBFs_eval (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j (some (t - 3)) t (fun _ => Z))
    (dynBFs3_wOpSamp_le C K idA idB Dh encPt encT decT 0 t ht j hj stage la)
    (fun Z hZ => by
      have h0 := (outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q).B_fs3
        t ht j hj stage la Z (dfAdv_of_isQueryBoundP hZ)
      rwa [fig8ToSessOps_eval] at h0)
    (v1SessionRedsHaltedClamped_B_fs_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 stage la j (some (t - 3)) t)

theorem dynSessionMapsAt_B_fs_u_agree_and_congr
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 (qep + 1 + 1)) (par : Bool)
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) (j : ℕ) (hj : j < q) (stage la : Bool)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt) := atomicSpqrStateSplitTbl ℓ Pt w)
    (hop2PrgParams : ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT 0 :=
      fun idx => mkSpkSessCoinParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrgRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx))
    (hop2PrfParams : ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT 0 (extractPtPrfBaseIface ℓ Pt) :=
      fun idx => mkSpkSessBaseParamsSpqr ℓ Pt C K Dh encPt encT decT 0 w (pos_of_ramWordWindow hWin) extraTbl n q
        (dynHop2PrfRedKTier1 (Pt := Pt) ℓ C K Dh encPt encT decT 0 qep q idx)) :
    DynFsAgree Pt ℓ w n qep q hWin C K idA idB Dh encPt encT decT extraTbl hop2PrgParams
      hop2PrfParams (fun M X => M.B_fs_u stage la j tL par t X) := by
  intro hw0 P_args R_dyn M M_cl Kc wfDF wfFs
  obtain ⟨Rd, hNat, _, _, _, _, _⟩ :=
    dynBFsU_natCodecHolesRB hWin hℓ hq32 hW hLaw hPtF C K idA idB Dh encPt encT decT 0 tL htL par t ht j hj stage la
  exact dynBFs_agree_and_congr_of_nat hWin hPtF C K idA idB Dh encPt encT decT
    (dynBFsUExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j tL par t) _ rfl _
    (dynBFsUExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j tL par t) ⟨Rd, hNat⟩
    (fun Z => dynBFsU_eval (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j tL par t (fun _ => Z))
    (dynBFsU_wOpSamp_le C K idA idB Dh encPt encT decT 0 tL htL par t ht j hj stage la)
    (fun Z hZ => by
      have h0 := (outerDFQOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q).B_fs_u
        tL htL par t ht j hj stage la Z (dfAdv_of_isQueryBoundP hZ)
      rwa [fig8ToSessOps_eval] at h0)
    (v1SessionRedsHaltedClamped_B_fs_u_dslRedWFit hWin hq32 hW hPtF C K idA idB Dh encPt encT decT 0 stage la j tL par t)

end FsAgreeVars

end Computational.Proofs.WordRAM.Session.OuterDFDynFsHoles
