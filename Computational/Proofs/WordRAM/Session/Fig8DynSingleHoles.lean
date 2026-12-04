/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import v1SessionRedsHaltedClamped appears in public signatures
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers  -- proof-setup: allow-public-import compileCkaAtomic, compilePrngAtomic, compileFsAtomic, and fig8CkaOpsShallow appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB and compReq appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import RedGenOK1 appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import QueryCode appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, and wireEval appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import Hmax and LayoutOK appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.ChallSimPkgInst  -- proof-setup: allow-public-import challSim_fig8SimPkg_of_cr, privRedB_fig8SimPkg_of_cr, fig8QC_cr_XQ_le, and smNonCrBound appear in public signatures and exposed defs
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import castOpsComp, dynFig8SingleRed, and dynFig8* reductions appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8SmCodecCode, dynFig8HB, dynFig8XI, and dynFig8XS appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynSessionSlices  -- proof-setup: allow-public-import DynSinglePair appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, reSampEC, sessBaseIface, sessReSampFn, sessReSampWireBij, and withAtomicSmp appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessBaseExtCodeC and sessPureExtCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8RMatch appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import ckaQC, fig8Delta, fig8Dst, fig8FB, fig8QC, fig8XF, fig8XI, fsQC, and prngQC appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import fig8QinOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound, Fig8SimPkg, fig8StepTD, and fig8StepTS appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka  -- proof-setup: allow-public-import ckaCertAns and prngCertAns appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimResidualInst  -- proof-setup: allow-public-import fig8CertAns appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import ckaWireBij, fig8SmWireBij, fsaeadHeaderWireBij, and prngWireBij appear in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import wireBridgeT appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import sessQueryMaxF8 appears in public signatures
public import Computational.Proofs.WordRAM.Session.NatFieldsFit  -- proof-setup: allow-public-import natFieldsFit appears in public signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB appears in public signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.RedCKA
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.RedPRNG
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8SimCkaInst
import Computational.Proofs.WordRAM.Session.Fig8SimFsInst
import Computational.Proofs.WordRAM.Session.Fig8SimHCost
import Computational.Proofs.WordRAM.Session.Fig8SimPrngInst
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.LiftReC
import Computational.Proofs.WordRAM.Session.OuterDFChalAt
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Dynamic Single-Reduction `DynSinglePair`, Tight `#40/#41` `Fig8SimPkg`, and `NatCodecHolesRB` Closers (`Session/Fig8DynSingleHoles`)

**Not trusted.** Discharges the per-reduction dynamic `DynSinglePair` witnesses, tight `#40/#41`
`xS` simulation packages, and `NatCodecHolesRB` + `outMatch` + `InvN`-free step/finish bounds for
all 9 `dynFig8SingleRed` dynamic reductions (`#40–#46, #48–#49`) consumed by `#22` `s3`
(`BankedSessionSpecsFig8`):

1. **`§1. DynSinglePair` for `compileCkaAtomic`, `compilePrngAtomic`, `compileFsAtomic` and all 7
   remaining single-reduction `Fig8` fields (`#42–#46, #48–#49`)**:
   relates `(v1SessionRedsHaltedClamped … defaultIdKey defaultIdKey …).fig8.<field>` and
   `(v1SessionRedsHaltedClamped … idA idB …).fig8.<field>` unconditionally.
2. **`§2. Tight `xS` (`fig8XSTight := 330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)`) `Fig8SimPkg`
   wrappers for `#40` (`challSim`) and `#41` (`privRedB`)**:
   sharpens the `n`-slope from `600 * n` to `330 * n` (`134 + 330 + 192 = 656 ≤ 660`), with
   machine-checked Regime A / B satisfiability and `≥ 4×` slack witnesses.
3. **`§3. Concrete `NatCodecHolesRB` + `outMatch` + `InvN`-free step/finish closers for all 9
   `dynFig8SingleRed` reductions (`#40–#46, #48–#49`)**:
   packages `NatCodecHolesRB` alongside `outMatch` and the `InvN`-free `xStep` / `xFin` /
   `fitsStep` / `fitsFin` witnesses on the shared `Reach_dyn`, matching
   `SessionTouchedSlices34.fig8Slice_{f8,cka,prng,fs}_phases_haltStep_closed`.

LEAVES: none (infrastructure for `#22` `s3` `BankedSessionSpecsFig8`; `std3` axioms only).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (FSAEADScheme Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKAOp DHFun ckaHdrCtTy ckaIface ckaOps ckaSMCodec ckaSchemeOps ckaSig)
open CryptoGames.CKA.DDH (State)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (fsaeadHeaderAdIface prngIface prngSMCodec)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM (admissibleLastLeakGuesses boolEq isSomeE orE otherE pGet posEpoch posIdx
  posTy sendsInE)
open CryptoGames.SM.Construction (Header Mode bucketAuthCfgEC ckaRevealC fsEsTy healEpoch
  hooksCKABucketC hooksCKAC hooksCKAUC hooksFSC hooksPRNGC implUniEC privValidUniE
  redCKAAuthBucketProg redCKAPrivProg redCKAPrivUProg redFSPrivUniCoinProg redFSPrivUniProg
  redPRNGPrivProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy authOutE cAcceptE cAfterCorrE cAuthOKE
  cChallContainsE cCompContainsE cCorrAllowedE cEpMgmtE cGsB cGsEpoch cGsIdx cGsSetStP cGsSetWin
  cGsSt cGsTy cGsWin cInTransitE cMustBeCorrectE cRecMsg cRecPos cRecTy cRecordE cSafeChE cSafeInjE
  cTrivialE challEC commitEC corrDoomE corrEC deliverEC esAbort esG esH esMk esSetAbort esSetG
  esSetH esTy hdrEqE implEC injectEC leakDoomE modeCfgEC optNatLit privOutC privValidE transmitEC
  vRecvC vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTcur vpTcurNat vpTy
  vpVR vpVS vpΓ)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow TransducerWireSpec nativeGameCodecR)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec IdKey Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig ckaTargetIface fig8SmCodec fig8SmIface
  fsaeadHeaderIface liftRen prngTargetIface)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (
  hooksPRNGBucketAuthForgedHdrC hooksPRNGBucketAuthMainC isHonestHdrPRNGBucketE
  prngBucketAuthForgedHdrRevealC prngBucketAuthRevealC redPRNGAuthBucketHybridProg)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_cost idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij liftRed)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle compilePureAuxComp
  compilePureAuxExpr compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (ckaOpMacro ckaPureAuxBundle ckaToFig8Adapters
  compileCkaAtomic compileFsAtomic compilePrngAtomic fig8CkaOpsShallow fsPureAuxBundle
  prngPureAuxBundle)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.ChallSimPkgInst (challSim_fig8SimPkg_of_cr
  fig8QC_cr_XQ_le privRedB_fig8SimPkg_of_cr smNonCrBound)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynInTy)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (auxTailRen castOpsComp castOpsExpr
  dynFig8ChallSim dynFig8PrivRedB dynFig8RedCKAAuth dynFig8RedCKAPriv dynFig8RedCKAPrivU
  dynFig8RedFSPriv dynFig8RedFSPrivCoin dynFig8RedPRNGAuth dynFig8RedPRNGPriv dynFig8SingleRed
  dynPureAuxBind dynPureAuxInit valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8ChallSim_gen_session dynFig8HB
  dynFig8PrivRedB_gen_session dynFig8RedCKAAuth_gen_session dynFig8RedCKAPrivU_gen_session
  dynFig8RedCKAPriv_gen_session dynFig8RedFSPrivCoin_gen_session dynFig8RedFSPriv_gen_session
  dynFig8RedPRNGAuth_gen_session dynFig8RedPRNGPriv_gen_session dynFig8SmCodecCode dynFig8XI
  dynFig8XS phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (DynSinglePair compNodes_dynPureAuxInit_le
  dynFig8SrcNodes_fits32 dynPureAuxInit_lifted_cost_le dynSinglePair_challSim
  dynSinglePair_init_transfer dynSinglePair_privRedB
  reSampR_fig8_hdl_fin_eq sessIdKeyLitExpr sessIdKeyLitExpr_cost sessIdKeyLitExpr_eval
  wireEval_renameM compFitsW_renameM exprFitsW_renameM exprExtra_renameM compXB_renameM)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps inlOpsE inlOpsE_cost
  inlOpsE_eval inlOpsRed liftSessBaseRed reSampEC sessBaseIface sessReSampFn sessReSampWireBij
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmR_decR_eq_rdec
  fig8SmRTSer fig8SmSer_bool_serNatOKP fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq
  phaseDesCode_bool_desOK)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (compNodes_phases_le_fig8SrcNodes_of_le
  fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8Dst fig8FB fig8HB
  fig8PhaseCostCap fig8QC fig8TD fig8TS fig8TS_ge_142 fig8XF fig8XI fig8XS fig8_hLayHB
  fig8_hQMaxFit fig8_hWidth fig8_hΔ fig8_htD fig8_htS fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg fig8StepTD
  fig8StepTS fig8SmRSerCode_serNatOKP_outBound')
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaCertAns ckaQC_queryR prngCertAns
  prngQC_queryR)
open Computational.Proofs.WordRAM.Session.Fig8SimCkaInst (redCKAAuth_fig8SimPkg
  redCKAPrivU_fig8SimPkg redCKAPriv_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimFsInst (redFSPrivCoin_fig8SimPkg
  redFSPriv_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimHCost (fig8SimHCost_challSim fig8SimHCost_privRedB
  fig8SimHCost_redCKAAuth fig8SimHCost_redCKAPriv fig8SimHCost_redCKAPrivU fig8SimHCost_redFSPriv
  fig8SimHCost_redFSPrivCoin fig8SimHCost_redPRNGAuth fig8SimHCost_redPRNGPriv)
open Computational.Proofs.WordRAM.Session.Fig8SimPrngInst (clamped_redPRNGAuth_fig8SimPkg
  clamped_redPRNGPriv_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.Fig8SimResidualInst (fig8CertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmCodecCode_step_desOK_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmWireBij
  fsaeadHeaderWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8AnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.OuterDFChalAt (f8ChalQC_at f8ChalQC_at_rQ_le)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (f8ChalQC_tight35
  mkSessQueryCodeOfChal_opCap_queryR)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)

namespace Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles

/-! ## §1. `DynSinglePair` for `compile{Cka,Prng,Fs}Atomic` and `#42–#46, #48–#49` -/

private def compRetBind? {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} : Comp O I Γ t → Option (Σ a, Expr O Γ a × Comp O I (a :: Γ) t)
  | .bind (.ret e) k => some ⟨_, e, k⟩
  | _ => none

private theorem compRetBind?_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {a : Ty S} {e : Expr O Γ a}
    {k : Comp O I (a :: Γ) t} (h : compRetBind? c = some ⟨a, e, k⟩) : c = .bind (.ret e) k := by
  cases c with
  | bind c0 k0 =>
    cases c0 with
    | ret e0 => dsimp only [compRetBind?] at h; cases h; rfl
    | _ => simp [compRetBind?] at h
  | _ => simp [compRetBind?] at h

private def compRet? {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} : Comp O I Γ t → Option (Expr O Γ t)
  | .ret e => some e
  | _ => none

private theorem compRet?_eq {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {e : Expr O Γ t}
    (h : compRet? c = some e) : c = .ret e := by
  cases c with
  | ret e0 => dsimp only [compRet?] at h; cases h; rfl
  | _ => simp [compRet?] at h

private def dynSinglePair_of_prop {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {idA idB : IdentityKey}
    {R₀ R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool}
    (h : Computational.Proofs.WordRAM.Session.DynIdsCompile.IsFig8SinglePair idA idB R₀ R_id) :
    DynSinglePair idA idB R₀ R_id := by
  unfold Computational.Proofs.WordRAM.Session.DynIdsCompile.IsFig8SinglePair at h
  rcases R₀ with ⟨σ₀, init₀, hdl₀, fin₀⟩
  rcases R_id with ⟨σ₁, init₁, hdl₁, fin₁⟩
  have hσ : σ₁ = σ₀ := by
    rcases h with ⟨_, _, _, _, h0, h1⟩ | ⟨_, _, _, _, h0, h1⟩ <;> cases h0 <;> cases h1 <;> rfl
  subst hσ
  match hrb0 : compRetBind? init₀, hrb1 : compRetBind? init₁ with
  | some ⟨a₀, e₀, tail₀⟩, some ⟨a₁, e₁, tail₁⟩ =>
    have hi0 := compRetBind?_eq hrb0
    have hi1 := compRetBind?_eq hrb1
    subst hi0; subst hi1
    have ha0 : a₀ = .prod .unit (IdsT ℓ Pt) := by
      rcases h with ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, _, h0, _⟩ <;> cases h0; rfl
    have ha1 : a₁ = .prod .unit (IdsT ℓ Pt) := by
      rcases h with ⟨_, _, _, _, h0, h1⟩ | ⟨_, _, _, _, h0, _⟩ <;> cases h0; cases h1; rfl
    subst ha0; subst ha1
    have hall :
        e₀ = .pair .unit (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)
          (idKeyLitExpr ℓ Pt C Dh encPt encT lam defaultIdKey)) ∧
        e₁ = .pair .unit (.pair (idKeyLitExpr ℓ Pt C Dh encPt encT lam idA)
          (idKeyLitExpr ℓ Pt C Dh encPt encT lam idB)) ∧
        tail₁ = tail₀ ∧ hdl₁ = hdl₀ ∧ fin₁ = fin₀ := by
      rcases h with ⟨_, _, _, _, h0, h1⟩ | ⟨_, _, _, _, h0, _⟩
      · cases h0; cases h1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · cases h0
    rcases hall with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact DynSinglePair.splitTail σ₁ tail₁ hdl₁ fin₁
  | none, _ | _, none =>
    match hr0 : compRet? init₀, hr1 : compRet? init₁ with
    | some e₀, some e₁ =>
      have hi0 := compRet?_eq hr0
      have hi1 := compRet?_eq hr1
      subst hi0; subst hi1
      have hσ1 : σ₁ = .unit := by
        rcases h with ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, _, h0, _⟩ <;> cases h0; rfl
      subst hσ1
      have hall : e₀ = .pair .unit .unit ∧ e₁ = .pair .unit .unit ∧
          hdl₁ = hdl₀ ∧ fin₁ = fin₀ ∧ hdl₀.cost ≤ 10 ∧ fin₀.cost ≤ 10 := by
        rcases h with ⟨_, _, _, _, h0, _⟩ | ⟨_, _, hh, hf, h0, h1⟩
        · cases h0
        · cases h0; cases h1; exact ⟨rfl, rfl, rfl, rfl, hh, hf⟩
      rcases hall with ⟨rfl, rfl, rfl, rfl, hh, hf⟩
      exact DynSinglePair.dummyRet hdl₁ fin₁ hh hf
    | none, _ | _, none =>
      exact False.elim (by
        rcases h with ⟨_, _, _, _, h0, h1⟩ | ⟨_, _, _, _, h0, h1⟩ <;> cases h0 <;> cases h1 <;>
          simp [compRetBind?, compRet?] at hrb0 hrb1 hr0 hr1)

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redCKAAuth tL` (`#42`). -/
def dynSinglePair_redCKAAuth {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAAuth tL)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.redCKAAuth tL) :=
  dynSinglePair_of_prop (DynIdsCompile.isFig8SinglePair_redCKAAuth C K idA idB Dh encPt encT decT lam qep q tL)

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redPRNGAuth tL t` (`#45`). -/
def dynSinglePair_redPRNGAuth {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ) :
    DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redPRNGAuth tL t)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.redPRNGAuth tL t) :=
  dynSinglePair_of_prop (DynIdsCompile.isFig8SinglePair_redPRNGAuth C K idA idB Dh encPt encT decT lam qep q tL t)

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redCKAPriv tL i` (`#43`). -/
def dynSinglePair_redCKAPriv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAPriv tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.redCKAPriv tL i) :=
  dynSinglePair_of_prop (DynIdsCompile.isFig8SinglePair_redCKAPriv C K idA idB Dh encPt encT decT lam qep q tL i)

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redCKAPrivU tL i` (`#44`). -/
def dynSinglePair_redCKAPrivU {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :
    DynSinglePair (W := CkaG Pt) (I := ckaTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redCKAPrivU tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.redCKAPrivU tL i) :=
  dynSinglePair_of_prop (DynIdsCompile.isFig8SinglePair_redCKAPrivU C K idA idB Dh encPt encT decT lam qep q tL i)

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redPRNGPriv tL i` (`#46`). -/
def dynSinglePair_redPRNGPriv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (i : ℕ) :
    DynSinglePair (W := PrngG Pt) (I := prngTargetIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redPRNGPriv tL i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.redPRNGPriv tL i) :=
  dynSinglePair_of_prop (DynIdsCompile.isFig8SinglePair_redPRNGPriv C K idA idB Dh encPt encT decT lam qep q tL i)

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redFSPriv i` (`#48`). -/
def dynSinglePair_redFSPriv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q i : ℕ) :
    DynSinglePair (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redFSPriv i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.redFSPriv i) :=
  dynSinglePair_of_prop (DynIdsCompile.isFig8SinglePair_redFSPriv C K idA idB Dh encPt encT decT lam qep q i)

/-- `DynSinglePair` for `v1SessionRedsHaltedClamped.fig8.redFSPrivCoin i` (`#49`). -/
def dynSinglePair_redFSPrivCoin {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q i : ℕ) :
    DynSinglePair (W := FsG Pt ℓ) (I := fsaeadHeaderIface ℓ Pt) (G := Fig8G Pt ℓ)
      (Cd := fig8SmCodec ℓ Pt) idA idB
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT
        lam qep q).fig8.redFSPrivCoin i)
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.redFSPrivCoin i) :=
  dynSinglePair_of_prop (DynIdsCompile.isFig8SinglePair_redFSPrivCoin C K idA idB Dh encPt encT decT lam qep q i)

/-! ## §2. Tight `xS` (`330 * n + …`) `Fig8SimPkg` Wrappers for `#40 challSim` & `#41 privRedB` -/

/-- Tight `xS` step-extra budget (`330 * n` slope vs `600 * n` in `dynFig8XS`) for `#40 challSim`
and `#41 privRedB` so `134 + 330 + 192 = 656 ≤ 660`. -/
@[expose] def fig8XSTight (ℓ n q : ℕ) : ℕ :=
  330 * n + 2 ^ 20 * ℓ + 2 ^ 42 * (q + 2)

theorem fig8XSTight_le_dynFig8XS (ℓ n q : ℕ) :
    fig8XSTight ℓ n q ≤ dynFig8XS ℓ n q := by
  dsimp only [fig8XSTight, dynFig8XS, fig8XS]
  omega

private theorem max_smNonCrBound_le_fig8XSTight (ℓ n q : ℕ) :
    max (smNonCrBound ℓ n q) (2 ^ 42 * (q + 2)) ≤ fig8XSTight ℓ n q := by
  dsimp only [smNonCrBound, fig8XSTight]
  exact max_le (by omega) (by omega)

/-- **`#40` (`challSim`) `Fig8SimPkg` at `xS := fig8XSTight ℓ n q`** (`330 * n + …`). -/
noncomputable def challSim_fig8SimPkg_tight {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q
      (fig8XI ℓ q) (fig8XSTight ℓ n q) fig8XF
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.challSim :=
  (challSim_fig8SimPkg_of_cr hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
    (fig8QC_cr_XQ_le hWin)).mono_bounds le_rfl (max_smNonCrBound_le_fig8XSTight ℓ n q) le_rfl

/-- **`#41` (`privRedB i`) `Fig8SimPkg` at `xS := fig8XSTight ℓ n q`** (`330 * n + …`). -/
noncomputable def privRedB_fig8SimPkg_tight {ℓ w n qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    Fig8SimPkg C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q
      (fig8CertAns C K Dh encPt encT decT lam w n q)
      (fig8QC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q
      (fig8XI ℓ q) (fig8XSTight ℓ n q) fig8XF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT
        lam qep q).fig8.privRedB i) :=
  (privRedB_fig8SimPkg_of_cr hWin hℓ hW hLawfulPt hPt C K idA idB Dh encPt encT decT lam
    (fig8QC_cr_XQ_le hWin) i hi).mono_bounds le_rfl (max_smNonCrBound_le_fig8XSTight ℓ n q) le_rfl


/-! ## §3. Concrete `NatCodecHolesRB` + `outMatch` Closers for All 9 `dynFig8SingleRed` Reductions -/

/-- **Zero-walk `Fig8SimPkg → NatCodecHolesRB + outMatch + InvN-free step/fin` assembly for
`dynFig8SingleRed R_def`** on `dynFig8SmCodecCode` and runtime input `((idA, idB), ())`. -/
theorem dynFig8SimPkg_to_natCodecHolesRB_with_outMatch {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {Q_in : (Fig8G Pt ℓ).Domain → Prop}
    (idA idB : IdentityKey)
    (R_def R_id : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hpPair : DynSinglePair idA idB R_def R_id)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (by omega) n q Ans qc Q_in qFuel xI xS xF
      R_id)
    (_hxI3 : 3 ≤ xI)
    (hGen :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w)
        (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
          (fig8ToSessOps K decT (dynFig8SingleRed R_def)))))
    (hQin : ∀ t, Q_in t →
      natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧
      (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n))
    (htD : fig8StepTD ℓ w n ≤ tD)
    (htS_min : 142 ≤ tS)
    (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧
      sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔ :
      let hw0 : 0 < w := by omega
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧
      tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧
      tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 : 0 < w := by omega
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI J f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R_def)))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → (dynFig8SingleRed R_def).σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge
          (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k t s, k < qFuel → Q_in t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 J f J_re BR E_sess EC_re R_re cc
  let _ := BR.domCodec
  let _ := BR.pairCodec
  obtain ⟨hσ, hHdl, hFin, hWireInit, hFitsInit, XI, hXI, hbI⟩ :=
    dynSinglePair_init_transfer hw0 hw64 (K := K) (decT := decT) (Ans := Ans) (qc := qc)
      hpPair pkg.fitsInit pkg.xInit
  rcases R_id with ⟨σ_id, init_id, hdl_id, fin_id⟩
  dsimp only at hσ hHdl hFin
  let R_dyn := dynFig8SingleRed R_def
  cases hσ
  dsimp only at hHdl hFin hWireInit
  have hWireInit' : wireEval R_re.init (.cons ((idA, idB), ()) .nil) =
      wireEval (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).init (.cons () .nil) :=
    eq_of_heq hWireInit
  have hHdlRe : R_re.handle =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).handle := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).handle = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]
    rw [hHdl]
  have hFinRe : R_re.finish =
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT ⟨R_dyn.σ, init_id, hdl_id, fin_id⟩))).finish := by
    change (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R_dyn))).finish = _
    dsimp only [reSampR, liftSessBaseRed, liftRed, fig8ToSessOps, inlOpsRed]
    rw [hFin]
  obtain ⟨XS, hXS0, hbS⟩ := pkg.xStep
  obtain ⟨XF, hXF0, hbF⟩ := pkg.xFin
  have hXS : CompXB Ans E_sess EC_re R_re.handle XS := by rwa [hHdlRe]
  have hXF : CompXB Ans E_sess EC_re R_re.finish XF := by rwa [hFinRe]
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay
  obtain ⟨hΔI, hΔS, hΔF⟩ := hΔ
  have htD_ge : w + 2 ^ 19 ≤ tD := by
    dsimp only [fig8StepTD, sessQueryMaxF8] at htD
    omega
  have hOutFree : ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s →
      ∀ v ∈ gsupp J_re Ans
        (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
        Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 := fun k t s hk ht hR v hv => by
    rw [hHdlRe] at hv
    exact pkg.outMatch k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht) v hv
  have hFitsStepFree : ∀ k t s, k < qFuel → Q_in t → pkg.Reach (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.handle
        (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) := fun k t s hk ht hR => by
    rw [hHdlRe]
    exact pkg.fitsStep k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)
  have hFitsFinFree : ∀ k s b, k ≤ qFuel → pkg.Reach k s →
      compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)) := fun k s b hk hR => by
    rw [hFinRe]
    exact pkg.fitsFin k s b hk hR (pkg.reachVal k s hk hR)
  refine ⟨pkg.Reach, ?_, hOutFree,
    ⟨XS, hXS, fun k t s hk ht hR =>
      hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩,
    ⟨XF, hXF, fun k s b hk hR =>
      hbF k s b hk hR (pkg.reachVal k s hk hR)⟩,
    hFitsStepFree, hFitsFinFree⟩
  refine
    { hw0 := hw0
      extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k t _ s hk ht _ hR =>
        hbS k t s hk ht hR (pkg.reachVal (k + 1) s (by omega) hR) (pkg.qinVal t ht)⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR =>
        hbF k s b hk hR (pkg.reachVal k s hk hR)⟩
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
      fitsStep := fun k t _ s hk ht _ hR => hFitsStepFree k t s hk ht hR
      fitsFin := fun k _ s b hk _ hR => hFitsFinFree k s b hk hR
      reachInit := fun v hv => by
        rw [hWireInit'] at hv
        exact pkg.reachInit v hv
      reachStep := fun k s hk hR t ht v hv => by
        rw [hHdlRe] at hv
        exact pkg.reachStep k s hk hR t ht v hv }
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, rfl, ?_⟩
    · exact phaseDesCode_dynInUnit_desOK (spec := wireSpec J_re) hw0 hw64 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init
          R_re.init) 1 HB tD htD_ge
        (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by
        rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length,
          encode_unit_length]
      have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ()))
      rw [hlen] at hpk
      have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by omega)
      have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
      refine ⟨?_, ?_⟩
      · unfold Fits
        simp only [advWire, nativeWire, TransducerWireSpec.withBridge, hlen]
        exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
      · simp only [advWire, nativeWire, TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs vR => ∃ t : (Fig8G Pt ℓ).Domain,
      Q_in t ∧ bs = BitCodec.encode t ∧ vR = (fig8SmCodec ℓ Pt).qenc t, ?_, ?_⟩
    · exact fig8SmCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).step
          R_re.handle) 0 HB tD tS Q_in
        (fun t ht => by
          obtain ⟨hnf, hlen⟩ := hQin t ht
          have hfit : Fits w (BitCodec.encode t).length := lt_of_le_of_lt hlen hQMaxFit
          have htB : 67 * (BitCodec.encode t).length + w + 2098 ≤ tD := by
            have hm := Nat.mul_le_mul_left 67 hlen
            dsimp only [fig8StepTD] at htD
            omega
          exact ⟨hnf, hfit, htB⟩)
        (by omega)
        (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · intro t ht
      obtain ⟨_, hlen⟩ := hQin t ht
      have hpk := packBits_length_le hw0 (BitCodec.encode t)
      refine ⟨⟨t, ht, rfl, rfl⟩, ?_, ?_⟩
      · unfold Fits
        simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec,
          TransducerWireSpec.withBridge]
        exact lt_of_le_of_lt hlen hQMaxFit
      · simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec,
          TransducerWireSpec.withBridge]
        omega
  · refine ⟨fun bs v => bs = BitCodec.encode v, ?_, fun b => ⟨rfl, ?_⟩⟩
    · exact phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin
          R_re.finish) 0 HB tD (by omega)
        (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF)
    · have hpk := packBits_length_le hw0 (BitCodec.encode b)
      rw [encode_bool_length] at hpk
      have h2w : 2 ≤ 2 ^ w :=
        Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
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
  · intro k t s hk ht hR
    refine ⟨fun r => Fig8RMatch t r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r,
      fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => hOutFree k t s hk ht hR v hv,
      ?_, ?_⟩
    · exact fig8SmRSerCode_serNatOKP_outBound' (spec := wireSpec J_re) hw0
        (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5)))
    · intro bs v hv hbs
      subst hbs
      exact fig8SmR_decR_eq_rdec hLawfulPt w t v.1 (hOutFree k t s hk ht hR v hv).1
  · intro _ _ _ _ _
    refine ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial, ?_,
      fun bs v _ hbs => ?_⟩
    · exact fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 htS_min
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF
          ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5)))
    · subst hbs
      exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v

private theorem dynHLay3_of_srcNodes {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryR 32
      (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))
        qc))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hSrc : compNodes R₀.init ≤ fig8SrcNodes ∧ compNodes R₀.handle ≤ fig8SrcNodes ∧
      compNodes R₀.finish ≤ fig8SrcNodes) :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (fig8ToSessOps K decT (dynFig8SingleRed R₀)))
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) := by
  intro hw0 f E_sess EC_re R_re
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0
    (dynFig8SingleRed R₀)
  have hDI : compNodes (dynFig8SingleRed R₀).init ≤ fig8SrcNodes + 9 :=
    (compNodes_dynPureAuxInit_le R₀.init).trans (Nat.add_le_add_right hSrc.1 9)
  have hI : compNodes R_re.init ≤ 32 * (fig8SrcNodes + 9) :=
    hNI.trans (Nat.mul_le_mul_left 32 hDI)
  have hH : compNodes R_re.handle ≤ 32 * (fig8SrcNodes + 9) :=
    hNH.trans (Nat.mul_le_mul_left 32 (hSrc.2.1.trans (Nat.le_add_right _ 9)))
  have hF : compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) :=
    hNF.trans (Nat.mul_le_mul_left 32 (hSrc.2.2.trans (Nat.le_add_right _ 9)))
  have hI' : compReq E_sess EC_re R_re.init ≤ 32 * compNodes R_re.init :=
    sess_compReq_le_nodes hWin.1 (by decide) qc hqc R_re.init
  have hH' : compReq E_sess EC_re R_re.handle ≤ 32 * compNodes R_re.handle :=
    sess_compReq_le_nodes hWin.1 (by decide) qc hqc R_re.handle
  have hF' : compReq E_sess EC_re R_re.finish ≤ 32 * compNodes R_re.finish :=
    sess_compReq_le_nodes hWin.1 (by decide) qc hqc R_re.finish
  have hIB : compReq E_sess EC_re R_re.init + 4 ≤ 2 ^ 36 :=
    Nat.add_le_add_right (hI'.trans (Nat.mul_le_mul_left 32 hI)) 4 |>.trans dynFig8SrcNodes_fits32
  have hHB : compReq E_sess EC_re R_re.handle + 4 ≤ 2 ^ 36 :=
    Nat.add_le_add_right (hH'.trans (Nat.mul_le_mul_left 32 hH)) 4 |>.trans dynFig8SrcNodes_fits32
  have hFB : compReq E_sess EC_re R_re.finish + 4 ≤ 2 ^ 36 :=
    Nat.add_le_add_right (hF'.trans (Nat.mul_le_mul_left 32 hF)) 4 |>.trans dynFig8SrcNodes_fits32
  have h36pos : 0 < (2 : ℕ) ^ 36 := by decide
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩⟩ <;>
    dsimp only [dynFig8HB, fig8HB, fig8Dst] <;> omega

private theorem fig8QC_queryR32 {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR 32
      (reSampQC (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
        hw0) (fig8QC C K Dh encPt encT decT lam w hw0 n q)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 (by decide) (fig8SmWireBij ℓ Pt) _ fun g₀ => by
    have h0 := f8ChalQC_at_rQ_le (ℓ := ℓ) (Pt := Pt) (capNat := fig8CapNat)
      hw0 (fig8AnsCap ℓ q n) g₀
    have heq : (f8ChalQC_tight35 (ℓ := ℓ) (Pt := Pt) w hw0 (fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ =
        (f8ChalQC_at (ℓ := ℓ) (Pt := Pt) w hw0 (fig8AnsCap ℓ q n) fig8CapNat).rQ g₀ := by
      cases g₀ <;> rfl
    omega

private theorem fsQC_queryR32 {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw0 : 0 < w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    QueryR 32
      (reSampQC (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        w hw0) (fsQC C K Dh encPt encT decT lam w hw0 n q)) :=
  mkSessQueryCodeOfChal_opCap_queryR hw0 (by decide) (fsaeadHeaderWireBij ℓ Pt) _
    (fun _ => by change 1 + 2 ≤ 32; omega)

private theorem fig8_hΔ_tight {ℓ w n q cI cS cF : ℕ}
    (hI : cI ≤ fig8PhaseCostCap q) (hS : cS ≤ fig8PhaseCostCap q) (hF : cF ≤ fig8PhaseCostCap q) :
    fig8StepTD ℓ w n + (35 * cI + dynFig8XI ℓ q) ≤ fig8Delta ℓ w n q ∧
    fig8StepTD ℓ w n + (35 * cS + fig8XSTight ℓ n q) ≤ fig8Delta ℓ w n q ∧
    fig8StepTD ℓ w n + (35 * cF + fig8XF) ≤ fig8Delta ℓ w n q := by
  obtain ⟨h1, h2, h3⟩ := fig8_hΔ (ℓ := ℓ) (w := w) (n := n) hI hS hF
  have hle := fig8XSTight_le_dynFig8XS ℓ n q
  dsimp only [fig8TD, dynFig8XI, dynFig8XS] at h1 h2 h3 hle ⊢
  exact ⟨h1, by omega, h3⟩

/-- **`1 / 9` (`#40 dynFig8ChallSim`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := fig8XSTight ℓ n q`. -/
theorem dynChallSim_natCodecHolesRB_tight {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      w hw0 (fig8SmWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (fig8QC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := fig8CertAns C K Dh encPt encT decT lam w n q
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (fig8XSTight ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (Fig8G Pt ℓ) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ fig8XSTight ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.challSim
  let R_id := (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.challSim
  have hPair := dynSinglePair_challSim (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam qep q
  have hPkg := challSim_fig8SimPkg_tight hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT decT lam
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW hBDef.1
  obtain ⟨hL1, hL2, hL3⟩ := dynHLay3_of_srcNodes (K := K) (decT := decT) (n := n) hWin
    (fig8QC C K Dh encPt encT decT lam w hw0 n q) (fig8QC_queryR32 hw0) R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_challSim hWin hW C K idA idB Dh encPt encT decT lam
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  have hGen := dynFig8ChallSim_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (fig8SmWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ_tight hC1 hC2 hC3)

/-- **`2 / 9` (`#41 dynFig8PrivRedB i`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := fig8XSTight ℓ n q`. -/
theorem dynPrivRedB_natCodecHolesRB_tight {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i
    let f := sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      w hw0 (fig8SmWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (fig8QC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := fig8CertAns C K Dh encPt encT decT lam w n q
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (fig8XSTight ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (Fig8G Pt ℓ) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ fig8XSTight ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.privRedB i)
  let R_id := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.privRedB i)
  have hPair := dynSinglePair_privRedB (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q i
  have hPkg := privRedB_fig8SimPkg_tight hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT decT lam
    i hi
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hBDef.2.1 i hi)
  obtain ⟨hL1, hL2, hL3⟩ := dynHLay3_of_srcNodes (K := K) (decT := decT) (n := n) hWin
    (fig8QC C K Dh encPt encT decT lam w hw0 n q) (fig8QC_queryR32 hw0) R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_privRedB hWin hW C K idA idB Dh encPt encT decT lam i hi
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  have hGen := dynFig8PrivRedB_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam i
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (fig8SmWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ_tight hC1 hC2 hC3)

/-- **`3 / 9` (`#42 dynFig8RedCKAAuth tL`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedCKAAuth_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8RedCKAAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 (ckaWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (ckaQC C K Dh encPt encT decT lam w hw0))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := ckaCertAns C K Dh encPt encT decT lam
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (CkaG Pt) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ dynFig8XS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.redCKAAuth tL)
  let R_id := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.redCKAAuth tL)
  have hPair := dynSinglePair_redCKAAuth (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q tL
  have hPkg := redCKAAuth_fig8SimPkg hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT decT lam
    tL htL
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hBDef.2.2.1 tL htL)
  obtain ⟨hL1, hL2, hL3⟩ := dynHLay3_of_srcNodes (K := K) (decT := decT) (n := n) hWin
    (ckaQC C K Dh encPt encT decT lam w hw0) (ckaQC_queryR hw0 (by decide)) R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_redCKAAuth hWin hW C K idA idB Dh encPt encT decT lam tL htL
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  have hGen := @dynFig8RedCKAAuth_gen_session ℓ w Pt _ ⟨0⟩ _ _ _ hWin hLaw hPtF hℓ
    C K Dh encPt encT decT lam qep q tL
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (ckaWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ hC1 hC2 hC3)

/-- **`4 / 9` (`#43 dynFig8RedCKAPriv tL i`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedCKAPriv_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8RedCKAPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 (ckaWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (ckaQC C K Dh encPt encT decT lam w hw0))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := ckaCertAns C K Dh encPt encT decT lam
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (CkaG Pt) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ dynFig8XS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i)
  let R_id := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.redCKAPriv tL i)
  have hPair := dynSinglePair_redCKAPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q tL i
  have hPkg := redCKAPriv_fig8SimPkg hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT decT lam
    i hi tL htL
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    (hBDef.2.2.2.2.2.1 i hi tL htL)
  obtain ⟨hL1, hL2, hL3⟩ := dynHLay3_of_srcNodes (K := K) (decT := decT) (n := n) hWin
    (ckaQC C K Dh encPt encT decT lam w hw0) (ckaQC_queryR hw0 (by decide)) R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_redCKAPriv hWin hW C K idA idB Dh encPt encT decT lam tL i hi htL
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  have hGen := @dynFig8RedCKAPriv_gen_session ℓ w Pt _ ⟨0⟩ _ _ _ hWin hLaw hPtF hℓ
    C K Dh encPt encT decT lam qep q tL i
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (ckaWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ hC1 hC2 hC3)

/-- **`5 / 9` (`#44 dynFig8RedCKAPrivU tL i`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedCKAPrivU_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8RedCKAPrivU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i
    let f := sessReSampFn ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 (ckaWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (ckaQC C K Dh encPt encT decT lam w hw0))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (CkaG Pt) C K Dh encPt encT decT lam
      (ckaTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := ckaCertAns C K Dh encPt encT decT lam
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (CkaG Pt) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ dynFig8XS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i)
  let R_id := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.redCKAPrivU tL i)
  have hPair := dynSinglePair_redCKAPrivU (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q tL i
  have hPkg := redCKAPrivU_fig8SimPkg hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT decT lam
    i hi tL htL
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    (hBDef.2.2.2.2.2.2.1 i hi tL htL)
  obtain ⟨hL1, hL2, hL3⟩ := dynHLay3_of_srcNodes (K := K) (decT := decT) (n := n) hWin
    (ckaQC C K Dh encPt encT decT lam w hw0) (ckaQC_queryR hw0 (by decide)) R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_redCKAPrivU hWin hW C K idA idB Dh encPt encT decT lam tL i hi htL
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  have hGen := @dynFig8RedCKAPrivU_gen_session ℓ w Pt _ ⟨0⟩ _ _ _ hWin hLaw hPtF hℓ
    C K Dh encPt encT decT lam qep q tL i
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (ckaWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ hC1 hC2 hC3)

/-- **`6 / 9` (`#45 dynFig8RedPRNGAuth tL t`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedPRNGAuth_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8RedPRNGAuth (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 (prngWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (prngQC C K Dh encPt encT decT lam w hw0))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := prngCertAns C K Dh encPt encT decT lam
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (PrngG Pt) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t' s, k < q → fig8QinOf Pt ℓ w n t' → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t') .nil))),
          Fig8RMatch t' v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t' s, k < q → fig8QinOf Pt ℓ w n t' → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t') .nil)) ≤ dynFig8XS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t' s, k < q → fig8QinOf Pt ℓ w n t' → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t') .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t)
  let R_id := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.redPRNGAuth tL t)
  have hPair := dynSinglePair_redPRNGAuth (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q tL t
  have hPkg := clamped_redPRNGAuth_fig8SimPkg hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT
    decT lam tL htL t ht
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW (hBDef.2.2.2.1 tL htL t ht)
  obtain ⟨hL1, hL2, hL3⟩ := dynHLay3_of_srcNodes (K := K) (decT := decT) (n := n) hWin
    (prngQC C K Dh encPt encT decT lam w hw0) (prngQC_queryR hw0 (by decide)) R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_redPRNGAuth hWin hW C K idA idB Dh encPt encT decT lam tL htL t ht
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  have hGen := dynFig8RedPRNGAuth_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q
    tL t
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (prngWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ hC1 hC2 hC3)

/-- **`7 / 9` (`#46 dynFig8RedPRNGPriv tL i`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedPRNGPriv_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) i) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8RedPRNGPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL i
    let f := sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 (prngWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (prngQC C K Dh encPt encT decT lam w hw0))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam
      (prngTargetIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := prngCertAns C K Dh encPt encT decT lam
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (PrngG Pt) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ dynFig8XS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i)
  let R_id := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.redPRNGPriv tL i)
  have hPair := dynSinglePair_redPRNGPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q tL i
  have hPkg := clamped_redPRNGPriv_fig8SimPkg hWin hℓ hW hLaw hPtLe C K idA idB Dh encPt encT
    decT lam i hi tL htL
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    (hBDef.2.2.2.2.2.2.2.1 i hi tL htL)
  obtain ⟨hL1, hL2, hL3⟩ := dynHLay3_of_srcNodes (K := K) (decT := decT) (n := n) hWin
    (prngQC C K Dh encPt encT decT lam w hw0) (prngQC_queryR hw0 (by decide)) R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_redPRNGPriv hWin hW C K idA idB Dh encPt encT decT lam tL i hi htL
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  have hGen := dynFig8RedPRNGPriv_gen_session hWin hLaw hPtF hℓ C K Dh encPt encT decT lam qep q
    tL i
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (prngWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ hC1 hC2 hC3)

/-- **`8 / 9` (`#48 dynFig8RedFSPriv i`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedFSPriv_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := fsCertAns C K Dh encPt encT decT lam w n q
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ dynFig8XS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  let R_def := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.redFSPriv i)
  let R_id := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.redFSPriv i)
  have hPair := dynSinglePair_redFSPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q i
  have hPkg := redFSPriv_fig8SimPkg hWin hLaw hPtF C K idA idB Dh encPt encT decT lam qep q
    hℓ hq32 hW i hi
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    (hBDef.2.2.2.2.2.2.2.2.1 i hi)
  obtain ⟨hL1, hL2, hL3⟩ := dynHLay3_of_srcNodes (K := K) (decT := decT) (n := n) hWin
    (fsQC C K Dh encPt encT decT lam w hw0 n q) (fsQC_queryR32 hw0) R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_redFSPriv hWin hW C K idA idB Dh encPt encT decT lam i hi
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  have hGen := dynFig8RedFSPriv_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam i
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (fsaeadHeaderWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ hC1 hC2 hC3)

/-- **`9 / 9` (`#49 dynFig8RedFSPrivCoin i`)**: closed `NatCodecHolesRB` + `outMatch` + `InvN`-free
step/finish witnesses at `xS := dynFig8XS ℓ n q`. -/
theorem dynRedFSPrivCoin_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (i : ℕ) (hi : i < qep + 1 + 1) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := fsCertAns C K Dh encPt encT decT lam w n q
    ∃ Reach_dyn : ℕ → R_dyn.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans
          (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))),
          Fig8RMatch t v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil)) ≤ dynFig8XS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k t s, k < q → fig8QinOf Pt ℓ w n t → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle
          (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc t) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 R_dyn f J_re BR E_sess EC_re R_re cc Ans
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  let R_def := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i)
  let R_id := ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB
    Dh encPt encT decT lam qep q).fig8.redFSPrivCoin i)
  have hPair := dynSinglePair_redFSPrivCoin (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT lam
    qep q i
  have hPkg := redFSPrivCoin_fig8SimPkg hWin hℓ hq32 hW hLaw hPtLe C K idA idB Dh encPt encT
    decT lam i hi
  have hBDef := (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey
    Dh encPt encT decT lam qep q).2.1
  have hSrcDef := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    (hBDef.2.2.2.2.2.2.2.2.2.1 i hi)
  obtain ⟨hL1, hL2, hL3⟩ := dynHLay3_of_srcNodes (K := K) (decT := decT) (n := n) hWin
    (fsQC C K Dh encPt encT decT lam w hw0 n q) (fsQC_queryR32 hw0) R_def hSrcDef
  have hCap8 : 8 ≤ fig8PhaseCostCap q := by unfold fig8PhaseCostCap; omega
  have hCostId := fig8SimHCost_redFSPrivCoin hWin hW C K idA idB Dh encPt encT decT lam i hi
  obtain ⟨hC1, hC2, hC3⟩ := dynPureAuxInit_lifted_cost_le hw0 (K := K) (decT := decT) hPair
    hCap8 hCostId
  have hxI3 : 3 ≤ dynFig8XI ℓ q := by dsimp only [dynFig8XI, fig8XI]; omega
  have hGen := dynFig8RedFSPrivCoin_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT
    lam i
  exact dynFig8SimPkg_to_natCodecHolesRB_with_outMatch (Δ := fig8Delta ℓ w n q)
    hWin.1 hWin.2 hLaw hPt (fsaeadHeaderWireBij ℓ Pt) idA idB R_def R_id hPair hPkg hxI3 hGen
    fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) (fig8_htD ℓ w n) (fig8TS_ge_142 ℓ w n q)
    (fig8_htS ℓ w n q q) ⟨hL1, hL2, hL3, fig8_hLayHB ℓ n⟩ (fig8_hWidth hWin hℓ hW)
    (fig8_hΔ hC1 hC2 hC3)

end Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles
