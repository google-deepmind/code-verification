/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import FsG, Fig8G, advWire, gameOf, and sessionRAMTimeMax appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, and wireEval appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynFig8RedFSAuth and defaultIdKey appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8SmCodecCode, dynFig8HB, dynFig8XI, and dynFig8XS appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, reSampEC, sessBaseIface, sessReSampFn, and sessReSampWireBij appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessBaseExtCodeC and sessPureExtCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8RMatch appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8Delta, fig8Dst, fig8FB, fig8XF, and fsQC appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import fig8QinOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound, fig8StepTD, and fig8StepTS appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsaeadHeaderWireBij appears in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import wireBridgeT appears in public signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReC appears in wireEval_liftReC_elimDynComp_eq
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB appears in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.DynFsHolesBase
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8SimHCost
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.RedFSAuthAdapters
import Computational.Proofs.WordRAM.Session.RedFSAuthInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Dynamic `#47` (`dynFig8RedFSAuth`) `NatCodecHolesRB` Closer (`Session/Fig8DynFsAuthHoles`)

**Not trusted.** Transfers `RedFSAuthInst.redFSAuth_fig8SimPkg` along `elimDynRed` via
`ElimDynTransfer` + `Fig8DynFsAuthNoLIds.noLIdsRed_dynFig8RedFSAuthExt` (`maxLIdsC = 0`, so `+ 0`
extra time and `+ 0` inner phase cost) + `QueryR 7` on `fsQC`, closing
`dynRedFSAuth_natCodecHolesRB` with the exact same 6-tuple shape as `Fig8DynSingleHoles` (`#40–#46,
#48–#49`).

LEAVES: none (infrastructure for `#22` `s3` `BankedSessionSpecsFig8`; `std3` axioms only).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (Fig8G FsG advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow TransducerWireSpec nativeGameCodecR)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (AtomicUnifBase Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSamplers atomicSig fig8SmCodec
  fsaeadHeaderIface liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.DynFsHolesBase (compNodes_wrapFin compNodes_wrapHdl
  compNodes_wrapInit cost_wrapFin cost_wrapHdl cost_wrapInit elimDynRed_liftReC_phases_gen
  elimDynRed_simPkg_phases_transfer liftReC_elimDynComp_transfers wrapFin wrapHdl wrapInit)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv defaultIdKey dynExtOps
  dynInTy elimDynComp elimDynRed instDynComp instDynRed noLIdsC pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuthExt
  dynFig8RedFSAuthExt_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8HB dynFig8RedFSAuth_gen_session
  dynFig8SmCodecCode dynFig8XI dynFig8XS phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtC_cost fig8ToSessOps inlOpsC
  liftSessBaseRed ptStbl reSampEC sessBaseIface sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds (noLIdsRed_dynFig8RedFSAuthExt)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmR_decR_eq_rdec
  fig8SmRTSer fig8SmSer_bool_serNatOKP fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq
  phaseDesCode_bool_desOK)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (compNodes_phases_le_fig8SrcNodes_of_le
  fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8Dst fig8FB fig8HB
  fig8PhaseCostCap fig8TS_ge_142 fig8XF fig8XI fig8XS fig8_hLayHB fig8_hQMaxFit fig8_hWidth
  fig8_hΔ fig8_htD fig8_htS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg fig8StepTD
  fig8StepTS fig8SmRSerCode_serNatOKP_outBound')
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmCodecCode_step_desOK_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthInst (redFSAuth_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (mkSessQueryCodeOfChal_opCap_queryR)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)


/-! ## §1. Public `wireEval_liftReC_elimDynComp_eq` Alias (`DynFsHolesBase`) -/

section LiftReElimDyn
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)

theorem wireEval_liftReC_elimDynComp_eq
    (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t)
    (ρ : Env Γ) :
    wireEval (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c))
      (appendEnv ρ (.cons (idA, idB) .nil)) =
    wireEval (liftReC C K Dh encPt encT decT lam I hw0 (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)) ρ :=
  DynFsHolesBase.wireEval_liftReC_elimDynComp_eq C K Dh encPt encT decT lam I hw0 idA idB c ρ

end LiftReElimDyn

/-! ## §2. Layout, Phase Cost, and Concrete `#47` `NatCodecHolesRB` Closer -/

section PhaseAndHoles
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

private theorem elimDynRed_hLay3_gen {n : ℕ} (hWin : RAMWordWindow w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryR 7 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hI : compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ≤
      9 * compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext.init)))
    (hH : compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ≤
      9 * compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext.handle)))
    (hF : compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) ≤
      9 * compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext.finish)))
    (hSrcDef : let R_def := instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext
      compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) := by
  intro hw0 f E_sess EC_re R_re
  have hFits7 : 7 * (9 * (32 * fig8SrcNodes) + 32) + 4 ≤ 2 ^ 36 := by simp only [fig8SrcNodes]; norm_num
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0 (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext)
  dsimp only [reSampR, liftSessBaseRed, fig8ToSessOps, instDynRed] at hNI hNH hNF
  obtain ⟨hPhI, hPhH, hPhF⟩ := elimDynRed_liftReC_phases_gen (K := K) (decT := decT) hw0 R_ext
  have hIRen : compNodes R_re.init ≤ 9 * (32 * fig8SrcNodes) + 32 := by
    rw [hPhI]; exact (compNodes_wrapInit _).trans (Nat.add_le_add_right (hI.trans (Nat.mul_le_mul_left 9 (hNI.trans (Nat.mul_le_mul_left 32 hSrcDef.1)))) 32)
  have hHRen : compNodes R_re.handle ≤ 9 * (32 * fig8SrcNodes) + 32 := by
    rw [hPhH]; exact (compNodes_wrapHdl _).trans (Nat.add_le_add_right (hH.trans (Nat.mul_le_mul_left 9 (hNH.trans (Nat.mul_le_mul_left 32 hSrcDef.2.1)))) 32)
  have hFRen : compNodes R_re.finish ≤ 9 * (32 * fig8SrcNodes) + 32 := by
    rw [hPhF]; exact (compNodes_wrapFin _).trans (Nat.add_le_add_right (hF.trans (Nat.mul_le_mul_left 9 (hNF.trans (Nat.mul_le_mul_left 32 hSrcDef.2.2)))) 32)
  have hIB : compReq E_sess EC_re R_re.init + 4 ≤ 2 ^ 36 := Nat.add_le_add_right ((sess_compReq_le_nodes hWin.1 le_rfl qc hqc R_re.init).trans (Nat.mul_le_mul_left 7 hIRen)) 4 |>.trans hFits7
  have hHB : compReq E_sess EC_re R_re.handle + 4 ≤ 2 ^ 36 := Nat.add_le_add_right ((sess_compReq_le_nodes hWin.1 le_rfl qc hqc R_re.handle).trans (Nat.mul_le_mul_left 7 hHRen)) 4 |>.trans hFits7
  have hFB : compReq E_sess EC_re R_re.finish + 4 ≤ 2 ^ 36 := Nat.add_le_add_right ((sess_compReq_le_nodes hWin.1 le_rfl qc hqc R_re.finish).trans (Nat.mul_le_mul_left 7 hFRen)) 4 |>.trans hFits7
  have h36pos : 0 < (2 : ℕ) ^ 36 := by decide
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩⟩ <;> dsimp only [dynFig8HB, fig8HB, fig8Dst] <;> omega

private theorem fsAuth_dyn_cost_le_cap {n qep q : ℕ} [Inhabited Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (hcI : (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init)).cost)
    (hcH : (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle)).cost)
    (hcF : (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish)).cost) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧ R_re.finish.cost ≤ fig8PhaseCostCap q := by
  intro hw0 f R_re
  let R_ext := dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t
  have hq : q < 2 ^ 192 := Fig8PhaseCost.fig8_q_lt_of_slice hWin hW
  obtain ⟨hi, hh, hf⟩ := Fig8SimHCost.clamped_redFSAuth_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q stage la j tL t htL
  have hSlack : 20 * (12 * Fig8PhaseCost.fig8SrcCap q) + 32 ≤ fig8PhaseCostCap q := by
    have hb : ReductionDsl.bits (q + 5) ≤ 2 ^ 20 := (ReductionDsl.bits_le_of_lt (k := 193) (by omega) (by omega)).trans (by norm_num)
    unfold Fig8PhaseCost.fig8SrcCap Computational.Proofs.ReductionDsl.Fig8WeightedParts.fig8AtomicStepBound fig8PhaseCostCap
    dsimp only; have hm : maxForwardJumps = 25000 := rfl; rw [hm]
    generalize ReductionDsl.bits (q + 5) = b at hb ⊢
    have h1 := Nat.mul_le_mul_left (q + 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hb) 60); norm_num at h1 ⊢; nlinarith
  have hPhaseB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ u),
      cm.cost ≤ 12 * Fig8PhaseCost.fig8SrcCap q →
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 cm).cost ≤ 20 * (12 * Fig8PhaseCost.fig8SrcCap q) := fun cm hcm => by
    have hc := Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.atomicSessionOps_cost_pos (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    have hP := Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.postLe_sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    have e := Computational.Proofs.ReductionDsl.OpQuery.liftC_cost_le (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (stbl := ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) hc hP (inlOpsC (inlOpsC cm))
    simp only [Fig8Compile.inlOpsC_cost] at e
    change (reSampC f (dropSamplePtC _ _)).cost ≤ _; rw [cost_reSampC]
    exact (dropSamplePtC_cost _ _).trans_le (e.trans (Nat.mul_le_mul_left 20 hcm))
  have hInstEq := dynFig8RedFSAuthExt_inst ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL t
  have hBI := hPhaseB _ hi; have hBH := hPhaseB _ hh; have hBF := hPhaseB _ hf
  rw [← hInstEq] at hBI hBH hBF
  obtain ⟨hPhI, hPhH, hPhF⟩ := elimDynRed_liftReC_phases_gen (I := fsaeadHeaderIface ℓ Pt) (K := K) (decT := decT) hw0 R_ext
  refine ⟨?_, ?_, ?_⟩
  · rw [hPhI]; exact (cost_wrapInit _).trans ((Nat.add_le_add_right (hcI.trans hBI) 32).trans hSlack)
  · rw [hPhH]; exact (cost_wrapHdl _).trans ((Nat.add_le_add_right (hcH.trans hBH) 32).trans hSlack)
  · rw [hPhF]; exact (cost_wrapFin _).trans ((Nat.add_le_add_right (hcF.trans hBF) 32).trans hSlack)

private theorem natCodecHolesRB_of_abstract_R_re [Inhabited Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (Reach_dyn : ℕ → R_re.σ.denote → Prop)
    (hGen : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f; let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qc)) R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧ (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLayI : LayoutOK FB HB dst (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.init))
    (hLayS : LayoutOK FB HB dst (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.handle))
    (hLayF : LayoutOK FB HB dst (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.finish))
    (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB) (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔI : tD + (35 * R_re.init.cost + xI) ≤ Δ) (hΔS : tD + (35 * R_re.handle.cost + xS) ≤ Δ) (hΔF : tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (hXInit : ∃ XI, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.init XI ∧ XI (.cons ((idA, idB), ()) .nil) ≤ xI)
    (hXStep : ∃ XS, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.handle XS ∧ ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ xS)
    (hXFin : ∃ XF, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.finish XF ∧ ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF)
    (hFitsInit : compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons ((idA, idB), ()) .nil))
    (hFitsStepFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)))
    (hFitsFinFree : ∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))
    (hOutFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))), Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
    (hReachInit : ∀ v ∈ gsupp _ Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)), Reach_dyn qFuel v.2)
    (hReachStep : ∀ k s, k < qFuel → Reach_dyn (k + 1) s → ∀ tq, Q_in tq → ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))), Reach_dyn k v.2) :
    let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f; let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in
      E_sess EC_re R_re cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
      Reach_dyn ((idA, idB), ()) qFuel := by
  intro hw0 f J_re BR E_sess EC_re cc; let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨XI, hXI, hbI⟩ := hXInit; obtain ⟨XS, hXS, hbS⟩ := hXStep; obtain ⟨XF, hXF, hbF⟩ := hXFin
  have htD_ge : w + 2 ^ 19 ≤ tD := by dsimp only [fig8StepTD, sessQueryMaxF8] at htD; omega
  have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
  refine
    { hw0 := hw0
      extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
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
  · refine ⟨fun bs v => bs = BitCodec.encode v, phaseDesCode_dynInUnit_desOK (spec := wireSpec J_re) hw0 hWin.1 hPt RAMMacros.none
      (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init R_re.init) 1 HB tD htD_ge
      (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF), rfl, ?_⟩
    have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length, encode_unit_length]
    have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ())); rw [hlen] at hpk
    have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by have := hWin.1; omega)
    exact ⟨by unfold Fits; simp only [advWire, nativeWire, TransducerWireSpec.withBridge, hlen]; exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1),
      by simp only [advWire, nativeWire, TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs vR => ∃ tq : (Fig8G Pt ℓ).Domain, Q_in tq ∧ bs = BitCodec.encode tq ∧ vR = (fig8SmCodec ℓ Pt).qenc tq,
      fig8SmCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).step R_re.handle) 0 HB tD tS Q_in
        (fun tq htq => let ⟨hnf, hlen⟩ := hQin tq htq; ⟨hnf, lt_of_le_of_lt hlen hQMaxFit, by have := Nat.mul_le_mul_left 67 hlen; dsimp only [fig8StepTD] at htD; omega⟩)
        (by omega) (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF), fun tq htq => ?_⟩
    obtain ⟨_, hlen⟩ := hQin tq htq; have hpk := packBits_length_le hw0 (BitCodec.encode tq)
    exact ⟨⟨tq, htq, rfl, rfl⟩,
      by unfold Fits; simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec, TransducerWireSpec.withBridge]; exact lt_of_le_of_lt hlen hQMaxFit,
      by simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec, TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v, phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish) 0 HB tD (by omega)
      (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF), fun b => ⟨rfl, ?_⟩⟩
    have hpk := packBits_length_le hw0 (BitCodec.encode b); rw [encode_bool_length] at hpk
    have h2w : 2 ≤ 2 ^ w := Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
    exact ⟨by unfold Fits; simp only [advWire, nativeWire, TransducerWireSpec.withBridge, encode_bool_length]; omega,
      by simp only [advWire, nativeWire, TransducerWireSpec.withBridge]; omega⟩
  · exact ⟨fun bs v => bs = BitCodec.encode v, fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 (by omega)
      (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF ((hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5))), fun _ r _ => by cases r; rfl⟩
  · intro k tq s hk htq hR
    exact ⟨fun r => Fig8RMatch tq r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r, fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => hOutFree k tq s hk htq hR v hv,
      fig8SmRSerCode_serNatOKP_outBound' (spec := wireSpec J_re) hw0 (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5))),
      fun bs v hv hbs => by subst hbs; exact fig8SmR_decR_eq_rdec hLawfulPt w tq v.1 (hOutFree k tq s hk htq hR v hv).1⟩
  · intro _ _ _ _ _
    exact ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial,
      fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 htS_min
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5))),
      fun bs v _ hbs => by subst hbs; exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v⟩

private theorem elimDynRed_to_natCodecHolesRB_with_outMatch [Inhabited Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (R_init : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) [dynInTy .unit] (Ty.prod .unit (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_hdl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) [Ty.prod R_ext.σ (IdsT ℓ Pt), (fig8SmCodec ℓ Pt).Q] (Ty.prod (fig8SmCodec ℓ Pt).R (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_fin : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) [Ty.prod R_ext.σ (IdsT ℓ Pt), .bool] .bool)
    (hPh : let hw0 := pos_of_ramWordWindow hWin
      R_init = wrapInit (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ∧
      R_hdl = wrapHdl (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ∧
      R_fin = wrapFin (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)))
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc Q_in qFuel xI xS xF (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext))
    (hGen : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f; let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
        { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qc)) R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧ (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      LayoutOK FB HB dst (compReq E_sess EC_re R_init) ∧ LayoutOK FB HB dst (compReq E_sess EC_re R_hdl) ∧ LayoutOK FB HB dst (compReq E_sess EC_re R_fin) ∧ sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔOfCosts :
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost →
      tD + (35 * R_init.cost + xI) ≤ Δ ∧ tD + (35 * R_hdl.cost + xS) ≤ Δ ∧ tD + (35 * R_fin.cost + xF) ≤ Δ) :
    let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f; let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
      { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in
        E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))), Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧ ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧ ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 f J_re BR E_sess EC_re R_re cc
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨⟨hcI, hcH, hcF⟩, hXInitEx, hXStepEx, hXFinEx, hFitsInit, hFitsStepFree, hFitsFinFree,
      hOutFree, hReachInit, hReachStep⟩ :=
    elimDynRed_simPkg_phases_transfer hWin hfin qc idA idB R_ext R_init R_hdl R_fin hPh hNo
      (fun tq r => Fig8RMatch tq r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r)
      pkg.Reach pkg.reachVal pkg.qinVal pkg.fitsInit pkg.fitsStep pkg.fitsFin
      pkg.xInit pkg.xStep pkg.xFin pkg.reachInit pkg.reachStep pkg.outMatch
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔOfCosts hcI hcH hcF
  exact ⟨fun k s => pkg.Reach k s.1 ∧ s.2 = (idA, idB),
    natCodecHolesRB_of_abstract_R_re hWin hLawfulPt hPt hI qc idA idB R_re
      (fun k s => pkg.Reach k s.1 ∧ s.2 = (idA, idB)) hGen
      hQin hQMaxFit htD htS_min htS hLayI hLayS hLayF hHBq hWidth hΔI hΔS hΔF
      hXInitEx hXStepEx hXFinEx hFitsInit hFitsStepFree hFitsFinFree hOutFree hReachInit hReachStep,
    hOutFree, hXStepEx, hXFinEx, hFitsStepFree, hFitsFinFree⟩

private theorem elimDynRed_to_natCodecHolesRB_of_R_dyn {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hR_dyn : R_dyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc Q_in
      qFuel xI xS xF (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext))
    (hGen : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))))
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧ (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧ LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧ sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔOfCosts :
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost →
      let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧ tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧ tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))),
          Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  rcases R_dyn with ⟨σ_d, i_d, h_d, f_d⟩
  have hσ : σ_d = Ty.prod R_ext.σ (IdsT ℓ Pt) := congrArg CostedReduction.σ hR_dyn
  subst hσ
  have hmk : i_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).init ∧
      h_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle ∧
      f_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).finish := by
    injection hR_dyn with _ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hPh : let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (CostedReduction.mk (Ty.prod R_ext.σ (IdsT ℓ Pt)) i_d h_d f_d)))
      R_re.init = wrapInit (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ∧
      R_re.handle = wrapHdl (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ∧
      R_re.finish = wrapFin (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) := by
    rcases hmk with ⟨rfl, rfl, rfl⟩
    exact elimDynRed_liftReC_phases_gen (K := K) (decT := decT) (pos_of_ramWordWindow hWin) R_ext
  exact elimDynRed_to_natCodecHolesRB_with_outMatch (Δ := Δ) hWin hLawfulPt hPt hI hfin qc idA idB R_ext _ _ _
    hPh hNo pkg hGen hQin hQMaxFit htD htS_min htS hLay hWidth hΔOfCosts

private theorem fsAuth_hLay_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (_hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (hSrcDef : let R_def := instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext
      compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ dynFig8HB ℓ n := by
  intro hw0 f E_sess EC_re R_re
  let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  have hfin := @fsCertAns_gsuppFiniteAll ℓ w n q Pt _ _ _ _ hw0 hLaw C K Dh encPt encT decT lam
  have hqc7 : QueryR 7 (reSampQC f qc) :=
    mkSessQueryCodeOfChal_opCap_queryR (C_R := 7) hw0 (by decide) (fsaeadHeaderWireBij ℓ Pt) _ (fun _ => by change 1 + 2 ≤ 7; omega)
  obtain ⟨_, _, _, hNI, _⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin _ hfin qc defaultIdKey defaultIdKey R_ext.init hNo.1
  obtain ⟨_, _, _, hNH, _⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin _ hfin qc defaultIdKey defaultIdKey R_ext.handle hNo.2.1
  obtain ⟨_, _, _, hNF, _⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin _ hfin qc defaultIdKey defaultIdKey R_ext.finish hNo.2.2
  obtain ⟨h1, h2, h3⟩ := elimDynRed_hLay3_gen (K := K) (decT := decT) (n := n) hWin qc hqc7 R_ext hNI hNH hNF hSrcDef
  exact ⟨h1, h2, h3, fig8_hLayHB ℓ n⟩

end PhaseAndHoles

/-- **`#47` (`dynFig8RedFSAuth stage la j tL t`)**: closed `NatCodecHolesRB` + `outMatch` +
`InvN`-free step/finish witnesses at `xS := dynFig8XS ℓ n q`, matching the exact 6-tuple shape of
`Fig8DynSingleHoles.dynRedFSPriv_natCodecHolesRB`. -/
theorem dynRedFSAuth_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (j : ℕ) (hj : j < q + 1) (stage la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := fsCertAns C K Dh encPt encT decT lam w n q
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → fig8QinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))),
          Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → fig8QinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ dynFig8XS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k tq s, k < q → fig8QinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  have hPkg0 := redFSAuth_fig8SimPkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL t ht j hj stage la
  have hInstEq := dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL t
  have hInstDef := dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t
  have hSrcDef0 := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.2.2.1 tL htL t ht j hj stage la)
  have hNo : noLIdsC (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init = true ∧
      noLIdsC (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle = true ∧
      noLIdsC (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish = true :=
    noLIdsRed_dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t
  have hPkg : Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF
      (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)) := by
    rwa [hInstEq]
  have hGen := dynFig8RedFSAuth_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam stage la j tL t
  have hLay := fsAuth_hLay_closed hWin hLaw hW C K Dh encPt encT decT lam _ hNo
    (by change compNodes (instDynRed _ _ _ _).init ≤ _ ∧ compNodes (instDynRed _ _ _ _).handle ≤ _ ∧ compNodes (instDynRed _ _ _ _).finish ≤ _; rwa [hInstDef])
  have hΔ :
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init)).cost →
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle)).cost →
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish)).cost →
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)))
      fig8StepTD ℓ w n + (35 * R_re.init.cost + dynFig8XI ℓ q) ≤ fig8Delta ℓ w n q ∧
      fig8StepTD ℓ w n + (35 * R_re.handle.cost + dynFig8XS ℓ n q) ≤ fig8Delta ℓ w n q ∧
      fig8StepTD ℓ w n + (35 * R_re.finish.cost + fig8XF) ≤ fig8Delta ℓ w n q :=
    fun hcI hcH hcF =>
      let ⟨hC1, hC2, hC3⟩ := fsAuth_dyn_cost_le_cap hWin hW C K idA idB Dh encPt encT decT lam stage la j tL t htL hcI hcH hcF
      fig8_hΔ (ℓ := ℓ) (w := w) (n := n) hC1 hC2 hC3
  have htS_min : 142 ≤ fig8StepTS ℓ w n q := fig8TS_ge_142 ℓ w n q
  have hWidth : Fits w (Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8StepTS ℓ w n q) := fig8_hWidth hWin hℓ hW
  with_reducible
    exact elimDynRed_to_natCodecHolesRB_of_R_dyn
      (tD := fig8StepTD ℓ w n) (tS := fig8StepTS ℓ w n q) (xI := dynFig8XI ℓ q) (xS := dynFig8XS ℓ n q)
      (Δ := fig8Delta ℓ w n q) hWin hLaw hPt (fsaeadHeaderWireBij ℓ Pt)
      (@fsCertAns_gsuppFiniteAll ℓ w n q Pt _ _ _ _ (pos_of_ramWordWindow hWin) hLaw C K Dh encPt encT decT lam)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) idA idB
      (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) rfl hNo
      hPkg hGen
      fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) le_rfl htS_min (fun _ => le_rfl)
      hLay hWidth hΔ

end Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles
