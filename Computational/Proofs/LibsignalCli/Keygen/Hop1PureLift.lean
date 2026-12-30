/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (RAMNative types used in Hop1PureLift public signatures)
public import Computational.Proofs.IntermediateSpecs.MainSecurity.RAMNative
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.AtomicLiftDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs
import Computational.Proofs.E2E.Dsl.CliAdapterTblByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs
import Computational.Proofs.WordRAM.Compile.Auto.AstMetric
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic
import Computational.Proofs.WordRAM.Compile.Auto.StaticCaps
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.BlobCopy
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport
import Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.MapsCongr

/-!
# Pure-Op Lift, `.sample`-Aware Transfer, & Per-Kind Cost Bounds for `keygen` Hop-1

Lifts `Hop1FixA.cliAdapterHop1KeygenProg` onto `atomicPureOps ℓ X25519Pt` and
`adapterCompileIfaceR S ℓ w hw0` (with saturating `e2eBhAdapterCodecSat`), extending the `SimpleComp`
transfer and total-compilation layers of `CliHop1PureBoundsActive` / `CliHop1QueryTotal` to support
its single `Comp.sample (.base E2EUnifBase.bv256) .unit` draw (compiled macro-free via
`UnifSampRandAtomic.atomicSampCodeR`):
1. `cliAdapterHop1KeygenPureR` / `cliAdapterHop1KeygenPureSat`, `RedOps IsInlOp`,
   `RedQueriesIn hop1ActiveTag`, and `SimpleCompWithSamp`.
2. `.sample`-aware `fullLiftC` transfer lemmas (`gsupp`, `compFitsW`, `WireQDom`, `dynX`, `SitesOK`).
3. Distributional equivalence `deqOnAnsPred_cliDslBA_hop1Keygen_pureSat` via `ReSampDist.eval_reSampR`
   and `atomicSampFn_deq`.
4. `.sample`-aware total compilation `simpleCompWithSamp_totalGenOKCF` (deriving `none ∉ support`
   and `RightQueriesWithin _ 0` directly from `SampCodeOK`).
5. Exact phase metrics, `costAtS ≤ 200` on `.roQuery`, `size ≤ 50000`, `handle.cost ≤ 2^6 * P_inner`,
   `hop1Keygen_split_cost_le_two_stepCostMin`, and `hop1Keygen_stepMax_and_time_bounds`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift

open scoped BigOperators
open Computational.Proofs.E2E.Dsl.AtomicLiftDefs (
  GameCodecHom IfaceHom OpsHom adapterCodecHom adapterIfaceHom adapterOpsHom castComp castCompCtx
  castComp_queries castDen castDen_toVal_ιSort_eq_cast castExpr castExpr_eval cast_toVal_ιSort
  mapComp mapComp_cost mapComp_size mapCostedReduction mapEnv mapExpr mapTy mapTy_ιSort_denote
  pureOp_dom_eq pureOp_eval_eq toAtomicVal toAtomicVal_surjective toDen toVal ιPureOp ιSort
)
open Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs (cliQuery)
open Computational.Proofs.E2E.Dsl.CliAdapterTblByKind (isRoQueryExpr)
open Computational.Proofs.E2E.Dsl.TablesHonest (
  adapterCrArm adapterCrArm_cost adapterCrArm_size adapterNoneSmRespExpr
)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (
  cliAdapterChArmKeygen cliAdapterDlArmKeygen cliAdapterHop1KeygenAtomic cliAdapterHop1KeygenHandle
  cliAdapterHop1KeygenProg cliAdapterIjArmKeygen cliAdapterKeygenStateTy
  cliAdapterKiOrCtlArmHop1Keygen cliAdapterSmDispatchKeygen cliAdapterTrArmKeygen
  cliDslBA_hop1Keygen drvMirrorKeygenTy guardPromoteKeygenExpr stepBaseMirrorKeygenNonInitExpr
  translateKeyIndQDownExpr translateKeyIndRUpExpr
)
open Computational.Proofs.MainSecurity.BitCodecProofs (encodeRawBits encode_bitVec_length)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (
  Comp.inlR Comp.inlR_eval OpQTbl TEmbed inlRed_eval liftC liftRed qFree simulateQ_anyML
  simulateQ_consumeFirstML simulateQ_findML simulateQ_foldML simulateQ_iterM simulateQ_mapML
  simulateQ_run_hom withOpQ
)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterRest)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelAdapterTbl modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (
  OpQTbl.none' OpQTbl.sum adapterTbl curveTbl noStbl
)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.PqAstSpecs (
  comp_cost_eq_astW comp_size_eq_astM dslCostSpec dslSizeSpec
)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (
  AstCostSpec astCompM astCompM_reSampC astExprM astExprW badOpSpec compOps_of_badOp_zero
  loopCtrlSpec
)
open Computational.Proofs.WordRAM.Compile.Auto.StaticCaps (
  liftE_eq_ret_of_exprOps qFree_of_exprOps
)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes compNodes_le)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (
  CompOps ExprOps RedOps compSize_le_two_dslCompSize
)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz encode_plain_length)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (
  ExtCode Gen GenOK blockAt_cast codeCaseOpt codeCaseSum codeIte codeLet compileExpr exprExtra
  exprLen exprReq
)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (
  QueryCode SampCode SampCodeOK asmExtCodeC concreteCompMapCfmCode
)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (
  gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure
)
open Computational.Proofs.WordRAM.Compile.Interface (
  AnsPred EnvFitsW ValFitsW ansGuard compSize exprFitsW exprSize gsupp guardRun numRegs opFitsK
  wireCoins wireEval wireEvalA wireSpec
)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (
  CompOps.mono compOps_inlR compOps_liftC_of_untabled redOps_inlRed redOps_liftRed
  tblPostOps_of_opFree
)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (envHead envHead_cons)
open Computational.Proofs.WordRAM.Compile.ReSamp (
  SampFn compOps_reSampC cost_reSampC pureEval?_reSampC_apply reSampC reSampI reSampR size_reSampC
)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (CompOKG_ret_of)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (encode_eq_fl fl_length)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (
  caseOptArm caseSumArm iteHead_length payloadCopy_length sumHead_length
)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (
  CompOKG_bind_of CompOKG_caseOpt_of CompOKG_caseSum_of CompOKG_ite_of armBindModel bindModel
  caseGenModel caseOptModel caseSumModel iteModel
)
open Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan (
  encode_ghostState_eq encode_list_cons encode_list_nil encode_messageKey_eq encode_pk_len
  encode_receiverChain_eq
)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin_length)
open Computational.Proofs.WordRAM.Compile.UnifSamp (
  support_simulateQ_wireCoins wireEvalA_sample
)
open Computational.Proofs.WordRAM.Form1.AutoV3.PipelineTransport (
  SimplePipeline astCompM_compSizeSpec astCompM_inlR astCompM_mapComp castCompCtx_eq_self
  castDen_symm_cancel compFitsW_castComp_iff compOps_mono compSizeSpec compUnInl_congr
  compUnInl_costAtS dynX_castComp exprFitsW_castExpr_iff exprOps_castExpr_iff exprOps_mono
  exprUnInl_castExpr exprWork_castExpr gsupp_query_iff inlR_metrics mapComp_costAtS
  mem_gsupp_bind_iff mem_gsupp_castDen_map_iff mem_gsupp_pure_iff valFitsW_castDen
  wireEval_castComp wireQDom_castDen_map_iff
)
open Computational.Proofs.WordRAM.Form1.AutoV3.TotalPhase (TotalGenOKCF TotalPrimOKC)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Analysis (
  BundleBytesBounded HdrBytesBounded Hop1WidthCore IsPureLeftOp e2eEnc e2eOpWeight ofAtomicVal
)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Inst (
  adapterCompileIfaceR e2eBhAdapterCodecSat e2eBhAdapterIfaceR hop1ActiveTag hop1KFuel1
  hop1PureOpOK pureAdapterRedOf pureAdapterRedOf_queriesIn_active redOps_isInl_liftRestAdapter
  withAdapterCodecSat
)
open Computational.Proofs.WordRAM.Form1.Cli.Hop1AdapterList (
  M_id_on M_on M_opk_on M_send_on M_spk_on
)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (
  deqOnAnsPred restrictAnsPred specAnsPred
)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (
  IsInlOp compOpSizeCap compUnInl compUnInl_cost compUnInl_eval compUnInl_size exprUnInl
  redOps_opSize_le redOps_redUnInl redUnInl_eval
)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (
  costAtS costAtS_le_cost eq_of_mem_gsupp_of_pureEval?
)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.KindFuel (stepFuel_cons withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (dslCompSize_le_size)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (
  RightQueriesWithin rightQueriesWithin_bind rightQueriesWithin_mono
)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere specWhere)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.RamLib.Run (obind)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT)
open CryptoVerification.E2E (
  BHDRCtlQuery Bytes CliGameAdversary bhAdapterCostBudget bhAdapterCostBudgetByKind bhCtlUnStart
  bhKindCounts bhQueryKind bhTargetGameSpec cliGameAdversaryReassoc e2eBhAdapterCodec
  e2eBhAdapterIface toU8 vecU8
)
open CryptoVerification.E2E.Abstract (
  BhCliGA BhGA ModelPrimBundle cliAdapterStepCostMin sessionAnsSlack sessionGameAnsBound
  sessionIOBound simMPrimAdv
)
open CryptoVerification.E2E.Costed (
  BV512 E2EAdapterTag E2EPureOp E2ESort FinT PB PU32 PlainT bundleT bundleV e2eAdapterCodec
  e2eAdapterIface e2eAdapterOps e2eDecodePreKeyMsg e2eHdrOfPreKeyMsg e2ePartneredInnerBytes
  e2ePureOps e2eSig hdrT hdrV keyIndQT keyIndQenc keyIndRT sidT sidV smQenc
)
open CryptoVerification.E2E.RAM (BhCliG BhG MPrimG ModelPrimArgs SessG adapterWire)
open CryptoVerification.SignalSession (stdinCapBytes)
open OracleComp (construct_query_bind support_eq_of_evalDistEq support_liftM)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.LibsignalSession (GhostState MessageKeyGenerator ReceiverChain)
open _root_.MainSecurity (
  BitCodec Fits OracleRAMTransducer RAMInstr RAMMacros RAMProgram RAMWordWindow natToBits
  ramQueryIOK ramTime ramTime0 ramTimeK runnerIOK stepFuel
)
open _root_.MainSecurity.RAMBound (ramKindIO)
open _root_.ReductionDsl (
  AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty Var anyML atomicAdapterOps
  atomicCurveCheckOps atomicPureOps atomicSig binStIo bits consumeFirstML e2eEncodeSessionRecord
  findML foldML ghostStIo handlerImpl iterM mapML reductionSizeBudget
)
open _root_.SignalPqxdh (
  HandshakeHdr KeyIndQuery PreKeyBundleInput QueryBudget SessionId Setup SetupFits32
)

/-! ## §1. Pure-Projected Fix-A `keygen` Adapter, Op Restriction, & `SimpleCompWithSamp` -/

section PureDefs

/-- Pure-projected Fix-A `keygen` Hop-1 CLI adapter over `adapterCompileIfaceR` (unsaturated). -/
@[expose] noncomputable def cliAdapterHop1KeygenPureR (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool :=
  pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)

/-- Pure-projected Fix-A `keygen` Hop-1 CLI adapter over `adapterCompileIfaceR` and saturating
`e2eBhAdapterCodecSat`, ready for `compileRedB 35` at `w ∈ [64, 192]`. -/
@[expose] noncomputable def cliAdapterHop1KeygenPureSat (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool :=
  withAdapterCodecSat w (cliAdapterHop1KeygenPureR S ℓ b qStart w hw0)

/-- Loop-free `Comp` fragment (`ret`, `bind`, `ite`, `caseOpt`, `caseSum`, `query`, `sample`):
extends `SimpleComp` to allow uniform `.sample` draws. -/
@[expose] def SimpleCompWithSamp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} : {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .query _ _ | _, _, .sample _ _ => True
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      SimpleCompWithSamp c ∧ SimpleCompWithSamp k
  | _, _, .iter _ _ _ | _, _, .findM _ _ _ | _, _, .anyM _ _ _
  | _, _, .mapM _ _ _ | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => False

/-- Per-kind fuel cap for kind `0` (online/SM queries) of `cliAdapterHop1KeygenProg`. -/
@[expose] def hop1KeygenKFuel0 (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart nIO : ℕ) : ℕ :=
  16384 * (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost +
    600 * (nIO + 1)

/-- Per-kind step-time caps `[kind0, kind1]` for `cliAdapterHop1KeygenProg`. -/
@[expose] def hop1KeygenStepMax (w : ℕ) (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart nIO : ℕ) : Fin 2 → ℕ :=
  ![hop1KeygenKFuel0 S ℓ b qStart nIO + ramKindIO w nIO, hop1KFuel1 nIO + ramKindIO w nIO]

private theorem astExprM_rename {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (sp : AstCostSpec S₀ O I) :
    ∀ {Γ Δ : List (Ty S₀)} (r : ∀ {u}, Var Γ u → Var Δ u) {t : Ty S₀} (e : Expr O Γ t),
      astExprM sp (e.rename r) = astExprM sp e := by
  intro Γ Δ r t e
  revert r
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil =>
    intro _
    rfl
  | _ =>
    intro r
    dsimp only [Expr.rename, astExprM]
    simp only [*]

private theorem astExprW_rename {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (sp : AstCostSpec S₀ O I) :
    ∀ {Γ Δ : List (Ty S₀)} (r : ∀ {u}, Var Γ u → Var Δ u) {t : Ty S₀} (e : Expr O Γ t),
      astExprW sp (e.rename r) = astExprW sp e := by
  intro Γ Δ r t e
  revert r
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil =>
    intro _
    rfl
  | _ =>
    intro r
    dsimp only [Expr.rename, astExprW]
    simp only [*]

private theorem simpleCompWithSamp_of_loopZero {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      astCompM (loopCtrlSpec S₀ O I) c ≤ 0 → SimpleCompWithSamp c := by
  intro Γ t c h
  induction c with
  | ret _ | sample _ _ | query _ _ => trivial
  | bind _ _ i1 i2 =>
    change 0 + astCompM (loopCtrlSpec S₀ O I) _ + astCompM (loopCtrlSpec S₀ O I) _ ≤ 0 at h
    exact ⟨i1 (by omega), i2 (by omega)⟩
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    change 0 + astExprM (loopCtrlSpec S₀ O I) _ + astCompM (loopCtrlSpec S₀ O I) _ +
      astCompM (loopCtrlSpec S₀ O I) _ ≤ 0 at h
    exact ⟨i1 (by omega), i2 (by omega)⟩
  | iter _ _ _ _ | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _
  | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
    dsimp only [astCompM, loopCtrlSpec] at h
    omega

private theorem redOps_mapCostedReduction_local {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {P₁ : O₁.Op → Prop} {P₂ : O₂.Op → Prop}
    {ι κ : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (HC : GameCodecHom S₁ S₂ C₁ C₂ H.fSort H.toDen) (hf : ∀ o, P₁ o → P₂ (H.fOp o))
    {R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool} (hR : RedOps P₁ R) :
    RedOps P₂ (mapCostedReduction H HI HC R) := by
  have hCCtx : ∀ {Γ₁ Γ₂} {u₁ u₂ : Ty S₂} (hΓ : Γ₁ = Γ₂) (hu : u₁ = u₂) (c : Comp O₂ I₂ Γ₁ u₁),
      CompOps P₂ (castCompCtx hΓ hu c) ↔ CompOps P₂ c := by
    intro _ _ _ _ hΓ hu _
    cases hΓ
    cases hu
    exact Iff.rfl
  have hE : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t},
      ExprOps P₁ e → ExprOps P₂ (mapExpr H e) := fun {Γ t e} he => by
    induction e with
    | op o _ ih =>
      exact (exprOps_castExpr_iff _ _).2 ⟨hf o he.1, (exprOps_castExpr_iff _ _).2 (ih he.2)⟩
    | _ => simp_all [mapExpr, ExprOps]
  have hC : ∀ {Γ : List (Ty S₁)} {t : Ty S₁} {c : Comp O₁ I₁ Γ t},
      CompOps P₁ c → CompOps P₂ (mapComp H HI c) := fun {Γ t c} hc => by
    induction c with
    | sample _ _ | query _ _ =>
      exact (hCCtx rfl _ _).2 ((exprOps_castExpr_iff _ _).2 (hE hc))
    | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
    | _ => simp_all [mapComp, CompOps]
  exact ⟨hC hR.1, (hCCtx _ _ _).2 (hC hR.2.1), hC hR.2.2⟩

private def isPureLeftOpB {ℓ : ℕ} :
    (e2eAdapterOps ℓ x25519DecT x25519EncT).Op → Bool
  | .inl .spqrStateSplit => false
  | .inl _ => true
  | .inr _ => false

theorem redOps_isLeft_cliAdapterHop1KeygenProg (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    RedOps (IsPureLeftOp ℓ) (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT) := by
  have hImp : ∀ o, isPureLeftOpB (ℓ := ℓ) o = true → IsPureLeftOp ℓ o := by
    rintro (p | _) ho
    · cases p
      all_goals first
        | exact trivial
        | cases ho
    · cases ho
  have hRen := @astExprM_rename _ _ _ _ _
    (badOpSpec (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (isPureLeftOpB (ℓ := ℓ)))
  have hInit : astCompM
      (badOpSpec (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (isPureLeftOpB (ℓ := ℓ)))
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init ≤ 0 := by
    auto_ast
  have hHandle : astCompM
      (badOpSpec (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) (isPureLeftOpB (ℓ := ℓ)))
      (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT) ≤ 0 := by
    auto_ast
  exact ⟨compOps_mono hImp _ (compOps_of_badOp_zero _ _ hInit),
    compOps_mono hImp _ (compOps_of_badOp_zero _ _ hHandle), trivial⟩

theorem redOps_isInl_cliAdapterHop1KeygenAtomic (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    RedOps IsInlOp (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT) := by
  refine redOps_mapCostedReduction_local (adapterOpsHom ℓ x25519DecT x25519EncT)
    (adapterIfaceHom S ℓ X25519Pt) (adapterCodecHom S ℓ X25519Pt) ?_
    (redOps_isLeft_cliAdapterHop1KeygenProg S ℓ b qStart)
  rintro (p | _) ho
  · cases p
    all_goals trivial
  · exact nomatch ho

theorem cliAdapterHop1KeygenPureSat_queriesIn_active (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    RedQueriesIn hop1ActiveTag (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0) :=
  pureAdapterRedOf_queriesIn_active S ℓ (adapterBaseMP ℓ) w hw0
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart)

theorem simpleCompWithSamp_cliAdapterHop1KeygenProg (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    let R := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    SimpleCompWithSamp R.init ∧ SimpleCompWithSamp R.handle ∧ SimpleCompWithSamp R.finish :=
  ⟨trivial, simpleCompWithSamp_of_loopZero _ (by auto_ast), trivial⟩

theorem compOps_cliAdapterHop1KeygenProg (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    let R := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    CompOps (IsPureLeftOp ℓ) R.init ∧ CompOps (IsPureLeftOp ℓ) R.handle ∧ CompOps (IsPureLeftOp ℓ) R.finish :=
  redOps_isLeft_cliAdapterHop1KeygenProg S ℓ b qStart

theorem ofAtomicVal_toAtomicVal (ℓ : ℕ) (Pt : Type) (t : Ty (e2eSig ℓ)) (x : t.denote) :
    ofAtomicVal ℓ Pt t (toAtomicVal ℓ Pt t x) = x :=
  cast_toVal_ιSort ℓ Pt t x

theorem toAtomicVal_ofAtomicVal (ℓ : ℕ) (Pt : Type) (t : Ty (e2eSig ℓ))
    (y : (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort t).denote) :
    toAtomicVal ℓ Pt t (ofAtomicVal ℓ Pt t y) = y :=
  eq_of_heq
    (((cast_heq _ _).symm.trans
      (heq_of_eq (cast_toVal_ιSort ℓ Pt t (ofAtomicVal ℓ Pt t y)))).trans (cast_heq _ _))

private theorem cliAdapterHop1KeygenAtomic_handle_eq_local (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart : ℕ) :
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle =
      mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle := by
  dsimp only [cliAdapterHop1KeygenAtomic, mapCostedReduction]
  exact castCompCtx_eq_self _ _ _

private theorem liftRestC_isInlOp (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ X25519Pt))} {t : Ty (atomicSig ℓ X25519Pt)}
    (c : Comp (atomicAdapterOps ℓ x25519DecT x25519EncT) (e2eBhAdapterIface S ℓ X25519Pt) Γ t) :
    CompOps IsInlOp
      (Comp.inlR
        (withOpQ (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (modelE ℓ X25519Pt (BhG S ℓ))
          (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) (noStbl _))
        (adapterRest ℓ X25519Pt (BhG S ℓ))
        (liftC (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0) (modelE ℓ X25519Pt (BhG S ℓ))
          (modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)) (noStbl _)
          (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) c))) := by
  refine (compOps_inlR _ _ _).2 (compOps_liftC_of_untabled
    (tblPostOps_of_opFree fun o _ he => ?_) (fun o hNone => ?_) _)
  · rcases o with _ | o₂
    · simp [modelAdapterTbl, adapterTbl, OpQTbl.sum, OpQTbl.none'] at he
    · cases o₂
      all_goals cases he
      all_goals rfl
  · rcases o with _ | o₂
    · trivial
    · cases o₂
      all_goals simp [modelAdapterTbl, adapterTbl, curveTbl, OpQTbl.sum] at hNone

private noncomputable def cliHop1KeygenPipeline (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    SimplePipeline where
  S₁ := e2eSig ℓ
  S₂ := atomicSig ℓ X25519Pt
  O₁ := e2eAdapterOps ℓ x25519DecT x25519EncT
  O₂ := atomicPureOps ℓ X25519Pt
  O₃ := atomicCurveCheckOps ℓ x25519DecT x25519EncT
  ι := _
  T := unifSpec + BhG S ℓ
  ι' := _
  To := unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)
  I₁ := e2eAdapterIface S ℓ BHDRCtlQuery.startDR
  I₂ := e2eBhAdapterIface S ℓ X25519Pt
  H := adapterOpsHom ℓ x25519DecT x25519EncT
  HI := adapterIfaceHom S ℓ X25519Pt
  PLeft := IsPureLeftOp ℓ
  fLeftOp := fun o ho =>
    match o, ho with
    | .inl p, _ => ιPureOp p
    | .inr _, ho => False.elim ho
  hLeftOp := fun o ho => by
    rcases o with p | _
    · cases p
      all_goals first
        | exact False.elim ho
        | rfl
    · exact False.elim ho
  ofDen := fun b y => cast (mapTy_ιSort_denote ℓ X25519Pt (.base b)) y
  ofDen_toDen := fun b x => cast_toVal_ιSort ℓ X25519Pt (.base b) x
  toDen_ofDen := fun b y => toAtomicVal_ofAtomicVal ℓ X25519Pt (.base b) y
  fS := atomicSampFn ℓ X25519Pt w hw0
  Emb := modelE ℓ X25519Pt (BhG S ℓ)
  tbl := modelAdapterTbl (BhG S ℓ) (adapterBaseMP ℓ)
  stbl := noStbl (e2eBhAdapterIfaceR S ℓ X25519Pt w hw0)
  Rt := adapterRest ℓ X25519Pt (BhG S ℓ)
  hTblNone := fun o ho => by
    rcases o with _ | _
    · rfl
    · exact nomatch ho
  hPostInl := fun c => liftRestC_isInlOp S ℓ w hw0 c

/-- Full 5-stage lowering from `e2eAdapterOps` / `e2eAdapterIface` into
`atomicPureOps` / `adapterCompileIfaceR`. -/
noncomputable def fullLiftC (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t) :
    Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (Γ.map (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort))
      (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort t) :=
  (cliHop1KeygenPipeline S ℓ w hw0).liftComp c

theorem valFitsW_toAtomicVal_iff (ℓ w : ℕ) (t : Ty (e2eSig ℓ)) (x : t.denote) :
    ValFitsW w (@sEnc (atomicSig ℓ X25519Pt) _)
      (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort t) (toAtomicVal ℓ X25519Pt t x) ↔
    ValFitsW w (e2eEnc ℓ) t x :=
  (cliHop1KeygenPipeline ⟨0, 0, 0, 0, 0, 0⟩ ℓ 64 (by decide)).valFitsW_toVal_iff
    (w := w) (enc₁ := e2eEnc ℓ) (enc₂ := @sEnc (atomicSig ℓ X25519Pt) _) (fun _ _ => rfl) t x

private theorem ty_io_toAtomicVal_local (ℓ : ℕ) :
    ∀ (t : Ty (e2eSig ℓ)) (x : t.denote),
      (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort t).io
        (toAtomicVal ℓ X25519Pt t x) = t.io x
  | .base b₀, _ => by
      cases b₀
      all_goals rfl
  | .unit, _ | .bool, _ | .nat, _ | .tbl _, _ | .opt _, none => rfl
  | .opt t, some a => congrArg (1 + ·) (ty_io_toAtomicVal_local ℓ t a)
  | .prod t u, (a, b) =>
      congrArg₂ (fun x y => 1 + x + y)
        (ty_io_toAtomicVal_local ℓ t a) (ty_io_toAtomicVal_local ℓ u b)
  | .sum t _, .inl a => congrArg (1 + ·) (ty_io_toAtomicVal_local ℓ t a)
  | .sum _ u, .inr b => congrArg (1 + ·) (ty_io_toAtomicVal_local ℓ u b)
  | .list t, xs => by
      dsimp only [mapTy, toAtomicVal, toVal, Ty.io]
      rw [List.map_map]
      exact congrArg (fun l => 1 + l.sum)
        (List.map_congr_left fun a _ => ty_io_toAtomicVal_local ℓ t a)

theorem pureOp_ioW_eq (ℓ : ℕ) (p : E2EPureOp) (x : ((e2ePureOps ℓ).dom p).denote) :
    (atomicPureOps ℓ X25519Pt).ioW (ιPureOp p)
      (castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)) =
    (e2ePureOps ℓ).ioW p x := by
  have hCastIo : ∀ {t₁ t₂ : Ty (atomicSig ℓ X25519Pt)} (h : t₁ = t₂) (v : t₁.denote),
      t₂.io (castDen h v) = t₁.io v := by
    intro _ _ h _
    cases h
    rfl
  let x' := castDen (pureOp_dom_eq ℓ X25519Pt p) (toAtomicVal ℓ X25519Pt _ x)
  change ((atomicPureOps ℓ X25519Pt).dom (ιPureOp p)).io x' +
    ((atomicPureOps ℓ X25519Pt).cod (ιPureOp p)).io
      ((atomicPureOps ℓ X25519Pt).eval (ιPureOp p) x') = _
  rw [pureOp_eval_eq ℓ X25519Pt p x]
  dsimp only [x']
  rw [hCastIo, ty_io_toAtomicVal_local, hCastIo, ty_io_toAtomicVal_local]
  rfl

@[expose] def toAtTag : E2EAdapterTag → _root_.ReductionDsl.E2EAdapterTag
  | .ki => .ki | .ctl => .ctl | .tr => .tr | .ch => .ch | .dl => .dl | .ij => .ij | .cr => .cr

@[expose] def toCompTag (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (g : E2EAdapterTag) :
    (adapterCompileIfaceR S ℓ w hw0).Tag := .inl (.inr (.inr (toAtTag g)))

theorem toCompTag_dom_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (g : E2EAdapterTag) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g) =
    (adapterCompileIfaceR S ℓ w hw0).dom (toCompTag S ℓ w hw0 g) := by cases g <;> rfl

theorem toCompTag_cod_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (g : E2EAdapterTag) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g) =
    (adapterCompileIfaceR S ℓ w hw0).cod (toCompTag S ℓ w hw0 g) := by cases g <;> rfl

@[expose] noncomputable def e2eAnsPred (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) : AnsPred (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) :=
  fun g x y => A (toCompTag S ℓ w hw0 g)
    (castDen (toCompTag_dom_eq S ℓ w hw0 g) (toAtomicVal ℓ X25519Pt _ x))
    (castDen (toCompTag_cod_eq S ℓ w hw0 g) (toAtomicVal ℓ X25519Pt _ y))

@[expose] noncomputable def e2eQDom (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag, ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop) :
    ∀ g : E2EAdapterTag, ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g).denote → Prop :=
  fun g x => Q (toCompTag S ℓ w hw0 g) (castDen (toCompTag_dom_eq S ℓ w hw0 g) (toAtomicVal ℓ X25519Pt _ x))

@[expose] noncomputable def e2eSiteD (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (wq : (g : (adapterCompileIfaceR S ℓ w hw0).Tag) → ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → ℕ) :
    SiteD (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) where
  f := e2eOpWeight ℓ w; s := fun _ _ => 6
  q := fun g x => wq (toCompTag S ℓ w hw0 g) (castDen (toCompTag_dom_eq S ℓ w hw0 g) (toAtomicVal ℓ X25519Pt _ x))

private theorem e2eAnsPred_tag_iff {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (adapterCompileIfaceR S ℓ w hw0)} (g : E2EAdapterTag)
    (hD : ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g).denote =
      ((adapterCompileIfaceR S ℓ w hw0).dom (toCompTag S ℓ w hw0 g)).denote)
    (hC : ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).cod g).denote =
      ((adapterCompileIfaceR S ℓ w hw0).cod (toCompTag S ℓ w hw0 g)).denote) (x y) :
    e2eAnsPred S ℓ w hw0 A g x y ↔ A (toCompTag S ℓ w hw0 g) (cast hD x) (cast hC y) :=
  iff_of_eq (congrArg₂ (A (toCompTag S ℓ w hw0 g))
    (castDen_toVal_ιSort_eq_cast ℓ X25519Pt _ (toCompTag_dom_eq S ℓ w hw0 g) hD x)
    (castDen_toVal_ιSort_eq_cast ℓ X25519Pt _ (toCompTag_cod_eq S ℓ w hw0 g) hC y))

private theorem e2eQDom_tag_iff {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w}
    {Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop}
    (g : E2EAdapterTag)
    (hD : ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g).denote =
      ((adapterCompileIfaceR S ℓ w hw0).dom (toCompTag S ℓ w hw0 g)).denote) (x) :
    e2eQDom S ℓ w hw0 Q g x ↔ Q (toCompTag S ℓ w hw0 g) (cast hD x) :=
  iff_of_eq (congrArg (Q (toCompTag S ℓ w hw0 g))
    (castDen_toVal_ιSort_eq_cast ℓ X25519Pt _ (toCompTag_dom_eq S ℓ w hw0 g) hD x))

private theorem e2eSiteD_tag_eq {S : Setup} {ℓ w : ℕ} {hw0 : 0 < w}
    {wq : (g : (adapterCompileIfaceR S ℓ w hw0).Tag) →
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → ℕ}
    (g : E2EAdapterTag)
    (hD : ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g).denote =
      ((adapterCompileIfaceR S ℓ w hw0).dom (toCompTag S ℓ w hw0 g)).denote) (x) :
    (e2eSiteD S ℓ w hw0 wq).q g x = wq (toCompTag S ℓ w hw0 g) (cast hD x) :=
  congrArg (wq (toCompTag S ℓ w hw0 g))
    (castDen_toVal_ιSort_eq_cast ℓ X25519Pt _ (toCompTag_dom_eq S ℓ w hw0 g) hD x)

theorem e2eAnsPred_ki_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .ki x y ↔ A (.inl (.inr (.inr .ki))) x y :=
  e2eAnsPred_tag_iff .ki rfl rfl x y

theorem e2eAnsPred_ctl_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .ctl x y ↔ A (.inl (.inr (.inr .ctl))) x y :=
  e2eAnsPred_tag_iff .ctl rfl rfl x y

theorem e2eAnsPred_tr_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .tr x y ↔ A (.inl (.inr (.inr .tr))) x y :=
  e2eAnsPred_tag_iff .tr rfl rfl x y

theorem e2eAnsPred_ch_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .ch x y ↔ A (.inl (.inr (.inr .ch))) x y :=
  e2eAnsPred_tag_iff .ch rfl rfl x y

theorem e2eAnsPred_dl_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .dl x y ↔ A (.inl (.inr (.inr .dl))) x y :=
  e2eAnsPred_tag_iff .dl rfl rfl x y

theorem e2eAnsPred_ij_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .ij x y ↔ A (.inl (.inr (.inr .ij))) x y :=
  e2eAnsPred_tag_iff .ij rfl rfl x y

theorem e2eAnsPred_cr_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) (x y) :
    e2eAnsPred S ℓ w hw0 A .cr x y ↔ A (.inl (.inr (.inr .cr))) x y :=
  e2eAnsPred_tag_iff .cr rfl rfl x y

theorem e2eQDom_ki_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .ki x ↔
    Q (.inl (.inr (.inr .ki))) x :=
  e2eQDom_tag_iff .ki rfl x

theorem e2eQDom_ctl_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .ctl x ↔
    Q (.inl (.inr (.inr .ctl))) x :=
  e2eQDom_tag_iff .ctl rfl x

theorem e2eQDom_tr_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .tr x ↔
    Q (.inl (.inr (.inr .tr))) x :=
  e2eQDom_tag_iff .tr rfl x

theorem e2eQDom_ch_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .ch x ↔
    Q (.inl (.inr (.inr .ch))) x :=
  e2eQDom_tag_iff .ch rfl x

theorem e2eQDom_dl_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .dl x ↔
    Q (.inl (.inr (.inr .dl))) x :=
  e2eQDom_tag_iff .dl rfl x

theorem e2eQDom_ij_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .ij x ↔
    Q (.inl (.inr (.inr .ij))) x :=
  e2eQDom_tag_iff .ij rfl x

theorem e2eQDom_cr_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (Q) (x) : e2eQDom S ℓ w hw0 Q .cr x ↔
    Q (.inl (.inr (.inr .cr))) x :=
  e2eQDom_tag_iff .cr rfl x

theorem e2eSiteD_ki_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .ki x =
    wq (.inl (.inr (.inr .ki))) x :=
  e2eSiteD_tag_eq .ki rfl x

theorem e2eSiteD_ctl_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .ctl x =
    wq (.inl (.inr (.inr .ctl))) x :=
  e2eSiteD_tag_eq .ctl rfl x

theorem e2eSiteD_tr_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .tr x =
    wq (.inl (.inr (.inr .tr))) x :=
  e2eSiteD_tag_eq .tr rfl x

theorem e2eSiteD_ch_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .ch x =
    wq (.inl (.inr (.inr .ch))) x :=
  e2eSiteD_tag_eq .ch rfl x

theorem e2eSiteD_dl_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .dl x =
    wq (.inl (.inr (.inr .dl))) x :=
  e2eSiteD_tag_eq .dl rfl x

theorem e2eSiteD_ij_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .ij x =
    wq (.inl (.inr (.inr .ij))) x :=
  e2eSiteD_tag_eq .ij rfl x

theorem e2eSiteD_cr_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (wq) (x) : (e2eSiteD S ℓ w hw0 wq).q .cr x =
    wq (.inl (.inr (.inr .cr))) x :=
  e2eSiteD_tag_eq .cr rfl x

@[expose] def clampSatGq {S : Setup} {ℓ : ℕ} (w : ℕ) : (BhCliGA S ℓ).Domain → (BhCliGA S ℓ).Domain
  | .inl q => .inl q
  | .inr ⟨i, sq⟩ => .inr ⟨min i (2 ^ (w - 2)), sq⟩

theorem qenc_sat_eq_toAtomicVal (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain) :
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq =
      toAtomicVal ℓ X25519Pt (e2eAdapterCodec S ℓ bhCtlUnStart).Q
        ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) := by
  have hsat : (e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc gq =
      (e2eBhAdapterCodec S ℓ X25519Pt).qenc (clampSatGq w gq) := by cases gq <;> rfl
  have h0 := (adapterCodecHom S ℓ X25519Pt).qenc_eq (clampSatGq w gq)
  rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).Q_eq rfl] at h0
  exact hsat.trans h0

theorem rdec_sat_toAtomicVal (S : Setup) (ℓ w : ℕ) (gq : (BhCliGA S ℓ).Domain)
    (r : (e2eAdapterCodec S ℓ bhCtlUnStart).R.denote) :
    (e2eBhAdapterCodecSat S ℓ X25519Pt w).rdec gq (toAtomicVal ℓ X25519Pt (e2eAdapterCodec S ℓ bhCtlUnStart).R r) =
    (e2eAdapterCodec S ℓ bhCtlUnStart).rdec gq r := by
  have h0 := (adapterCodecHom S ℓ X25519Pt).rdec_eq gq r
  rw [Subsingleton.elim (adapterCodecHom S ℓ X25519Pt).R_eq rfl] at h0
  exact h0

theorem pSatKeygen_init_eq_fullLiftC (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).init =
      fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init := by rfl

theorem pSatKeygen_handle_eq_fullLiftC (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle =
      fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle := by
  change (cliHop1KeygenPipeline S ℓ w hw0).liftMidComp
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle = _
  rw [cliAdapterHop1KeygenAtomic_handle_eq_local]
  rfl

theorem pSatKeygen_finish_eq_fullLiftC (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart w : ℕ) (hw0 : 0 < w) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).finish =
      fullLiftC S ℓ w hw0 (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish := by rfl

end PureDefs

/-! ## §2. `.sample`-Aware `SimpleCompWithSamp` & `fullLiftC` Transfer Layer -/

section SampleAwareTransfer

private theorem adapterIfaceHom_fTag_eq_local (S : Setup) (ℓ : ℕ) (g : E2EAdapterTag) :
    (adapterIfaceHom S ℓ X25519Pt).fTag g = toAtTag g := by
  let codRank : Ty (atomicSig ℓ X25519Pt) → ℕ
    | .sum _ _ => 0
    | .opt .nat => 1
    | .opt (.base (.bytes _)) => 2
    | .opt (.sum _ _) => 3
    | .opt (.base .ghostSt) => 4
    | _ => 5
  let domRank : Ty (atomicSig ℓ X25519Pt) → ℕ
    | .prod .nat (.prod .bool (.prod (.base .plain) (.opt _))) => 1
    | .prod .nat (.prod .bool (.prod (.base .plain) (.prod _ _))) => 2
    | _ => 0
  let dlProbe : QueryImpl (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) Option :=
    QueryImpl.mk fun
      | .inr (.inr (_, .inl (.inl (.inr _)))) => some none
      | _ => none
  have hDlIj : ∀ (g₀ : E2EAdapterTag) (t₀ : _root_.ReductionDsl.E2EAdapterTag)
      (hDom : ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g₀).denote = (ℕ × Bool × Bytes)),
      (adapterIfaceHom S ℓ X25519Pt).fTag g₀ = t₀ →
      (g₀ = .dl ∧ t₀ = .ij ∨ g₀ = .ij ∧ t₀ = .dl) → False := by
    intro g₀ t₀ hDom hft hSwap
    have hq := congrArg (fun oa => (simulateQ dlProbe oa).isSome)
      ((adapterIfaceHom S ℓ X25519Pt).query_eq g₀ (cast hDom.symm ((0 : ℕ), (false, ([] : Bytes)))))
    generalize (adapterIfaceHom S ℓ X25519Pt).qDom_eq g₀ = hd' at hq
    generalize (adapterIfaceHom S ℓ X25519Pt).qCod_eq g₀ = hc' at hq
    revert hd' hc' hq
    rw [hft]
    intro hd' _ hq
    rcases hSwap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      rw [Subsingleton.elim hd' rfl] at hq
      dsimp only [e2eBhAdapterIface, _root_.ReductionDsl.e2eAdapterIface, e2eAdapterIface] at hq
      simp only [simulateQ_map, simulateQ_query, dlProbe] at hq
      exact nomatch hq
  have hd := congrArg domRank ((adapterIfaceHom S ℓ X25519Pt).qDom_eq g)
  have hc := congrArg codRank ((adapterIfaceHom S ℓ X25519Pt).qCod_eq g)
  cases g with
  | ki | ctl | cr =>
    cases h : (adapterIfaceHom S ℓ X25519Pt).fTag _
    all_goals
      rw [h] at hc
      first
      | rfl
      | exact nomatch hc
  | tr | ch =>
    cases h : (adapterIfaceHom S ℓ X25519Pt).fTag _
    all_goals
      rw [h] at hd
      first
      | rfl
      | exact nomatch hd
  | dl =>
    cases h : (adapterIfaceHom S ℓ X25519Pt).fTag .dl
    case dl => rfl
    case ij => exact False.elim (hDlIj .dl .ij rfl h (Or.inl ⟨rfl, rfl⟩))
    all_goals
      rw [h] at hc
      exact nomatch hc
  | ij =>
    cases h : (adapterIfaceHom S ℓ X25519Pt).fTag .ij
    case ij => rfl
    case dl => exact False.elim (hDlIj .ij .dl rfl h (Or.inr ⟨rfl, rfl⟩))
    all_goals
      rw [h] at hc
      exact nomatch hc

private theorem fullLiftC_query_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} (g : E2EAdapterTag)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ
      ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).dom g))
    (he : ExprOps (IsPureLeftOp ℓ) e) :
    fullLiftC S ℓ w hw0 (.query g e) =
      castComp (toCompTag_cod_eq S ℓ w hw0 g).symm
        (Comp.query (I := adapterCompileIfaceR S ℓ w hw0) (toCompTag S ℓ w hw0 g)
          (castExpr (toCompTag_dom_eq S ℓ w hw0 g)
            ((cliHop1KeygenPipeline S ℓ w hw0).liftExpr e he))) := by
  let P := cliHop1KeygenPipeline S ℓ w hw0
  have hq := P.liftComp_query g e he
  have hTag : P.toCompTag g = toCompTag S ℓ w hw0 g :=
    congrArg (fun t => (Sum.inl (Sum.inr (Sum.inr t)) : (adapterCompileIfaceR S ℓ w hw0).Tag))
      (adapterIfaceHom_fTag_eq_local S ℓ g)
  generalize P.toCompTag_dom_eq g = hDom at hq
  generalize P.toCompTag_cod_eq g = hCod at hq
  revert hDom hCod hq
  rw [hTag]
  intro hDom hCod hq
  rw [Subsingleton.elim hDom (toCompTag_dom_eq S ℓ w hw0 g),
    Subsingleton.elim hCod (toCompTag_cod_eq S ℓ w hw0 g)] at hq
  exact hq

private theorem fullLiftC_sample_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (e2eSig ℓ))} (s : (e2eAdapterIface S ℓ BHDRCtlQuery.startDR).smp.Samp)
    (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ
      ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).smp.sDom s))
    (he : ExprOps (IsPureLeftOp ℓ) e) :
    fullLiftC S ℓ w hw0 (.sample s e) =
      castComp ((adapterIfaceHom S ℓ X25519Pt).sTy_eq s).symm
        (Comp.sample (I := adapterCompileIfaceR S ℓ w hw0) ((adapterIfaceHom S ℓ X25519Pt).fSamp s)
          (castExpr ((adapterIfaceHom S ℓ X25519Pt).sDom_eq s)
            ((cliHop1KeygenPipeline S ℓ w hw0).liftExpr e he))) := by
  let P := cliHop1KeygenPipeline S ℓ w hw0
  change P.liftMidComp (castComp (P.HI.sTy_eq s).symm
    (.sample (P.HI.fSamp s) (castExpr (P.HI.sDom_eq s) (mapExpr P.H e)))) = _
  rw [P.liftMidComp_castComp]
  refine congrArg (castComp _) ?_
  have heInl : ExprOps IsInlOp (castExpr (P.HI.sDom_eq s) (mapExpr P.H e)) :=
    (exprOps_castExpr_iff _ _).2 (P.mapExpr_isInlOp e he)
  have hq : qFree P.tbl (castExpr (P.HI.sDom_eq s) (mapExpr P.H e)) = true :=
    qFree_of_exprOps P.tbl _ (exprOps_mono P.hTblNone _ heInl)
  have hstep :
      Comp.inlR (withOpQ (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl) P.Rt
        (liftC (reSampI P.I₂ P.fS) P.Emb P.tbl P.stbl
          (reSampC P.fS (.sample (P.HI.fSamp s) (castExpr (P.HI.sDom_eq s) (mapExpr P.H e))))) =
      Comp.sample (I := P.IComp) (P.HI.fSamp s) (castExpr (P.HI.sDom_eq s) (mapExpr P.H e)) := by
    have hns : (P.stbl (P.HI.fSamp s)).isSome = false := rfl
    change Comp.inlR _ _ (if h : (P.stbl (P.HI.fSamp s)).isSome then _
      else if qFree P.tbl (castExpr (P.HI.sDom_eq s) (mapExpr P.H e)) then _ else _) = _
    simp only [hns, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
    rfl
  exact (compUnInl_congr hstep (P.hPostInl _) heInl).trans
    (congrArg (Comp.sample _) (exprUnInl_castExpr _ _ _))

private theorem gsupp_sample_iff {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) {Γ : List (Ty S₀)} (s : I.smp.Samp)
    (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ) (y : (I.smp.sTy s).denote) :
    y ∈ gsupp I A (wireEval (.sample s e) ρ) ↔ y ∈ support (I.smp.samp s (e.eval ρ)) := by
  change some y ∈ support (wireEvalA I A (.sample s e) ρ) ↔ _
  rw [wireEvalA_sample, support_map]
  refine ⟨fun ⟨_, hz, hzy⟩ => ?_, fun hy => ⟨y, (support_simulateQ_wireCoins I _).symm ▸ hy, rfl⟩⟩
  cases hzy
  exact (support_simulateQ_wireCoins I _) ▸ hz

private theorem fullLiftC_samp_transfer_local (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag,
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop)
    (wq : (g : (adapterCompileIfaceR S ℓ w hw0).Tag) →
      ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT)
      (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t)
    (hs : SimpleCompWithSamp c) (hc : CompOps (IsPureLeftOp ℓ) c) :
    SimpleCompWithSamp (fullLiftC S ℓ w hw0 c) ∧
    (fullLiftC S ℓ w hw0 c).queries (fun _ => 1) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) ∧
    ∀ (ρ : Env Γ),
      (∀ y',
        y' ∈ gsupp (adapterCompileIfaceR S ℓ w hw0) A
          (wireEval (fullLiftC S ℓ w hw0 c)
            (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ)) ↔
        ∃ y ∈ gsupp _ (e2eAnsPred S ℓ w hw0 A) (wireEval c ρ),
          y' = toAtomicVal ℓ X25519Pt t y) ∧
      (compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A (fullLiftC S ℓ w hw0 c)
          (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) ↔
        compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A) c ρ) ∧
      (WireQDom (adapterCompileIfaceR S ℓ w hw0) A Q
          (wireEval (fullLiftC S ℓ w hw0 c)
            (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ)) ↔
        WireQDom _ (e2eAnsPred S ℓ w hw0 A) (e2eQDom S ℓ w hw0 Q) (wireEval c ρ)) ∧
      (dynX A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) wq)
          (fullLiftC S ℓ w hw0 c)
          (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) =
        dynX (e2eAnsPred S ℓ w hw0 A) (e2eSiteD S ℓ w hw0 wq) c ρ) := by
  let P := cliHop1KeygenPipeline S ℓ w hw0
  have hEv : ∀ {Γ' t'} (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t')
      (he : ExprOps (IsPureLeftOp ℓ) e) (ρ : Env Γ'),
      (P.liftExpr e he).eval
        (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) =
      toAtomicVal ℓ X25519Pt t' (e.eval ρ) :=
    fun e he ρ => P.liftExpr_eval e he ρ
  have hFit : ∀ {Γ' t'} (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t')
      (he : ExprOps (IsPureLeftOp ℓ) e) (ρ : Env Γ'),
      exprFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) (P.liftExpr e he)
        (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) ↔
      exprFitsW w (e2eEnc ℓ) e ρ :=
    fun e he ρ => P.exprFitsW_liftExpr_iff (fun _ _ => rfl)
      (fun o ho x => by
        cases o with
        | inl p => exact pureOp_ioW_eq ℓ p x
        | inr _ => exact False.elim ho) e he ρ
  have hWk : ∀ {Γ' t'} (e : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ' t')
      (he : ExprOps (IsPureLeftOp ℓ) e) (ρ : Env Γ'),
      exprWork
        (fun o x => 1600 * (atomicPureOps ℓ X25519Pt).cost o + 1600 * compSz ℓ X25519Pt w o x)
        (P.liftExpr e he)
        (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) =
      exprWork (e2eOpWeight ℓ w) e ρ :=
    fun e he ρ => P.exprWork_liftExpr_eq (e2eOpWeight ℓ w) _
      (fun o ho _ => by
        cases o with
        | inl _ => rfl
        | inr _ => exact False.elim ho) e he ρ
  have hCastS : ∀ {Γ'} {t₁ t₂ : Ty (atomicSig ℓ X25519Pt)} (ht : t₁ = t₂)
      (c' : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) Γ' t₁),
      SimpleCompWithSamp (castComp ht c') ↔ SimpleCompWithSamp c' := by
    intro _ _ _ ht _
    cases ht
    exact Iff.rfl
  induction c with
  | ret e =>
      rw [show fullLiftC S ℓ w hw0 (.ret e) = .ret (P.liftExpr e hc) from P.liftComp_ret e hc]
      refine ⟨trivial, rfl, fun ρ => ⟨fun y' => ?_, hFit e hc ρ, Iff.rfl, hWk e hc ρ⟩⟩
      dsimp only [wireEval]
      rw [mem_gsupp_pure_iff]
      erw [hEv e hc ρ]
      exact ⟨fun h => ⟨e.eval ρ, (mem_gsupp_pure_iff _ _).2 rfl, h⟩,
        fun ⟨_, hy, h⟩ => h.trans (congrArg _ ((mem_gsupp_pure_iff _ _).1 hy))⟩
  | query g e =>
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      let hCod := toCompTag_cod_eq S ℓ w hw0 g
      rw [fullLiftC_query_local S ℓ w hw0 g e he]
      refine ⟨(hCastS _ _).2 trivial, by
          erw [castComp_queries]
          rfl,
        fun ρ => ⟨fun y' => ?_, ?_, ?_, ?_⟩⟩
      · erw [wireEval_castComp, mem_gsupp_castDen_map_iff]
        dsimp only [wireEval]
        erw [gsupp_query_iff, castExpr_eval, hEv e he ρ]
        erw [show ∀ z, castDen hCod.symm.symm z = castDen hCod z from fun _ => rfl]
        refine ⟨fun hy' => ⟨ofAtomicVal ℓ X25519Pt _ y', ?_,
          (toAtomicVal_ofAtomicVal ℓ X25519Pt _ y').symm⟩, fun ⟨_, hy, h⟩ => ?_⟩
        · erw [gsupp_query_iff]
          dsimp only [e2eAnsPred]
          erw [toAtomicVal_ofAtomicVal]
          exact hy'
        · subst h
          erw [gsupp_query_iff] at hy
          exact hy
      · erw [compFitsW_castComp_iff]
        dsimp only [compFitsW]
        erw [exprFitsW_castExpr_iff, hFit e he ρ, castExpr_eval, hEv e he ρ]
        refine and_congr_right fun _ =>
          ⟨fun h y hy => (valFitsW_toAtomicVal_iff ℓ w _ y).1 ((valFitsW_castDen hCod _).1 (h _ hy)),
            fun h y' hy' => ?_⟩
        have hy : e2eAnsPred S ℓ w hw0 A g (e.eval ρ)
            (ofAtomicVal ℓ X25519Pt _ (castDen hCod.symm y')) := by
          dsimp only [e2eAnsPred]
          erw [toAtomicVal_ofAtomicVal, castDen_symm_cancel hCod y']
          exact hy'
        have hv := (valFitsW_castDen hCod _).2 ((valFitsW_toAtomicVal_iff ℓ w _ _).2 (h _ hy))
        erw [toAtomicVal_ofAtomicVal, castDen_symm_cancel hCod y'] at hv
        exact hv
      · erw [wireEval_castComp, wireQDom_castDen_map_iff]
        dsimp only [wireEval]
        erw [castExpr_eval, hEv e he ρ]
        change (Q _ _ ∧ ∀ a, A _ _ a → True) ↔ (e2eQDom S ℓ w hw0 Q g (e.eval ρ) ∧ ∀ a, _ → True)
        simp [e2eQDom]
      · erw [dynX_castComp]
        dsimp only [dynX, SiteD.ofSize, e2eSiteD]
        erw [exprWork_castExpr, hWk e he ρ, castExpr_eval, hEv e he ρ]
  | sample s e =>
      let he : ExprOps (IsPureLeftOp ℓ) e := hc
      let hTy := (adapterIfaceHom S ℓ X25519Pt).sTy_eq s
      have hSupp : ∀ x,
          support ((adapterCompileIfaceR S ℓ w hw0).smp.samp ((adapterIfaceHom S ℓ X25519Pt).fSamp s)
              (castDen ((adapterIfaceHom S ℓ X25519Pt).sDom_eq s) (toAtomicVal ℓ X25519Pt _ x))) =
            (fun y => castDen hTy (toAtomicVal ℓ X25519Pt _ y)) ''
              support ((e2eAdapterIface S ℓ BHDRCtlQuery.startDR).smp.samp s x) := fun x => by
        erw [support_eq_of_evalDistEq (atomicSampFn_deq ℓ X25519Pt w hw0 _ _)]
        exact (congrArg support ((adapterIfaceHom S ℓ X25519Pt).samp_eq s x)).trans (support_map _ _)
      have hWQD : ∀ {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
          (A' : AnsPred I) (Q' : ∀ g : I.Tag, (I.dom g).denote → Prop) {α : Type}
          (p : ProbComp α), WireQDom I A' Q' (simulateQ (wireCoins I) p) := by
        intro _ _ _ _ _ _ _ p
        induction p using OracleComp.inductionOn with
        | pure _ => trivial
        | query_bind _ _ ih =>
          simp only [simulateQ_bind]
          exact ih
      rw [fullLiftC_sample_eq S ℓ w hw0 s e he]
      refine ⟨(hCastS _ _).2 trivial, by
          erw [castComp_queries]
          rfl,
        fun ρ => ⟨fun y' => ?_, ?_, ?_, ?_⟩⟩
      · erw [wireEval_castComp, mem_gsupp_castDen_map_iff, gsupp_sample_iff,
          castExpr_eval, hEv e he ρ, hSupp (e.eval ρ)]
        refine ⟨fun ⟨y, hy, hyEq⟩ => ⟨y, (gsupp_sample_iff _ _ _ _ _).2 hy, ?_⟩,
          fun ⟨y, hy, h⟩ => ?_⟩
        · simpa [castDen_symm_cancel] using (congrArg (castDen hTy.symm) hyEq).symm
        · subst h
          exact ⟨y, (gsupp_sample_iff _ _ _ _ _).1 hy, rfl⟩
      · erw [compFitsW_castComp_iff]
        dsimp only [compFitsW]
        erw [exprFitsW_castExpr_iff, hFit e he ρ, castExpr_eval, hEv e he ρ, hSupp (e.eval ρ)]
        exact and_congr_right fun _ =>
          ⟨fun h y hy =>
            (valFitsW_toAtomicVal_iff ℓ w _ y).1 ((valFitsW_castDen hTy _).1 (h _ ⟨y, hy, rfl⟩)),
           fun h _ ⟨y, hy, hEq⟩ =>
            hEq ▸ (valFitsW_castDen hTy _).2 ((valFitsW_toAtomicVal_iff ℓ w _ y).2 (h y hy))⟩
      · erw [wireEval_castComp, wireQDom_castDen_map_iff]
        dsimp only [wireEval]
        exact ⟨fun _ => hWQD _ _ _, fun _ => hWQD _ _ _⟩
      · erw [dynX_castComp]
        dsimp only [dynX, SiteD.ofSize, e2eSiteD]
        erw [exprWork_castExpr, hWk e he ρ]
  | bind c k ihc ihk =>
      obtain ⟨sc, qc, rc⟩ := ihc hs.1 hc.1
      obtain ⟨sk, qk, rk⟩ := ihk hs.2 hc.2
      rw [show fullLiftC S ℓ w hw0 (.bind c k) =
          .bind (fullLiftC S ℓ w hw0 c) (fullLiftC S ℓ w hw0 k) from P.liftComp_bind c k]
      refine ⟨⟨sc, sk⟩, congrArg₂ (· + ·) qc qk, fun ρ => ?_⟩
      obtain ⟨gsc, fc, wqc, dc⟩ := rc ρ
      refine ⟨fun y' => ?_, ?_, ?_, ?_⟩
      · dsimp only [wireEval]
        simp only [mem_gsupp_bind_iff]
        refine ⟨fun ⟨x', hx', hy'⟩ => ?_, fun ⟨y, ⟨x, hx, hy⟩, h⟩ => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := (gsc x').1 hx'
          obtain ⟨y, hy, rfl⟩ := ((rk (.cons x ρ)).1 y').1 hy'
          exact ⟨y, ⟨x, hx, hy⟩, rfl⟩
        · subst h
          exact ⟨toAtomicVal ℓ X25519Pt _ x, (gsc _).2 ⟨x, hx, rfl⟩,
            ((rk (.cons x ρ)).1 _).2 ⟨y, hy, rfl⟩⟩
      · dsimp only [compFitsW]
        refine and_congr fc ⟨fun h x hx => ?_, fun h x' hx' => ?_⟩
        · obtain ⟨hxV, hkF⟩ := h (toAtomicVal ℓ X25519Pt _ x) ((gsc _).2 ⟨x, hx, rfl⟩)
          exact ⟨(valFitsW_toAtomicVal_iff ℓ w _ x).1 hxV, (rk (.cons x ρ)).2.1.1 hkF⟩
        · obtain ⟨x, hx, rfl⟩ := (gsc x').1 hx'
          obtain ⟨hxV, hkF⟩ := h x hx
          exact ⟨(valFitsW_toAtomicVal_iff ℓ w _ x).2 hxV, (rk (.cons x ρ)).2.1.2 hkF⟩
      · dsimp only [wireEval]
        rw [wireQDom_bind_iff, wireQDom_bind_iff]
        refine and_congr wqc ⟨fun h x hx => ?_, fun h x' hx' => ?_⟩
        · exact (rk (.cons x ρ)).2.2.1.1 (h _ ((gsc _).2 ⟨x, hx, rfl⟩))
        · obtain ⟨x, hx, rfl⟩ := (gsc x').1 hx'
          exact (rk (.cons x ρ)).2.2.1.2 (h x hx)
      · dsimp only [dynX]
        refine congrArg₂ (· + ·) dc (congrArg sSup ?_)
        ext v
        simp only [Set.mem_image]
        refine ⟨fun ⟨x', hx', h⟩ => ?_, fun ⟨x, hx, h⟩ => ?_⟩
        · subst h
          obtain ⟨x, hx, rfl⟩ := (gsc x').1 hx'
          exact ⟨x, hx, (rk (.cons x ρ)).2.2.2.symm⟩
        · subst h
          exact ⟨toAtomicVal ℓ X25519Pt _ x, (gsc _).2 ⟨x, hx, rfl⟩, (rk (.cons x ρ)).2.2.2⟩
  | ite b c d ihc ihd =>
      obtain ⟨sc, qc, rc⟩ := ihc hs.1 hc.2.1
      obtain ⟨sd, qd, rd⟩ := ihd hs.2 hc.2.2
      rw [show fullLiftC S ℓ w hw0 (.ite b c d) =
          .ite (P.liftExpr b hc.1) (fullLiftC S ℓ w hw0 c) (fullLiftC S ℓ w hw0 d) from
        P.liftComp_ite b hc.1 c d]
      refine ⟨⟨sc, sd⟩, congrArg₂ max qc qd, fun ρ => ?_⟩
      have hbf := hFit b hc.1 ρ
      dsimp only [wireEval, compFitsW, dynX, SiteD.ofSize, e2eSiteD]
      erw [hEv b hc.1 ρ, hWk b hc.1 ρ]
      cases b.eval ρ
      · obtain ⟨g, f, wq', d'⟩ := rd ρ
        exact ⟨g, and_congr hbf f, wq', congrArg (_ + ·) d'⟩
      · obtain ⟨g, f, wq', d'⟩ := rc ρ
        exact ⟨g, and_congr hbf f, wq', congrArg (_ + ·) d'⟩
  | caseOpt e n s ihn ihs =>
      obtain ⟨sn, qn, rn⟩ := ihn hs.1 hc.2.1
      obtain ⟨ss, qs, rs⟩ := ihs hs.2 hc.2.2
      rw [show fullLiftC S ℓ w hw0 (.caseOpt e n s) =
          .caseOpt (P.liftExpr e hc.1) (fullLiftC S ℓ w hw0 n) (fullLiftC S ℓ w hw0 s) from
        P.liftComp_caseOpt e hc.1 n s]
      refine ⟨⟨sn, ss⟩, congrArg₂ max qn qs, fun ρ => ?_⟩
      have hef := hFit e hc.1 ρ
      dsimp only [wireEval, compFitsW, dynX, SiteD.ofSize, e2eSiteD]
      erw [hEv e hc.1 ρ, hWk e hc.1 ρ]
      cases e.eval ρ with
      | none =>
        obtain ⟨g, f, wq', d'⟩ := rn ρ
        exact ⟨g, and_congr hef f, wq', congrArg (_ + ·) d'⟩
      | some x =>
        obtain ⟨g, f, wq', d'⟩ := rs (.cons x ρ)
        exact ⟨g, and_congr hef f, wq', congrArg (_ + ·) d'⟩
  | caseSum e l r ihl ihr =>
      obtain ⟨sl, ql, rl⟩ := ihl hs.1 hc.2.1
      obtain ⟨sr, qr, rr⟩ := ihr hs.2 hc.2.2
      rw [show fullLiftC S ℓ w hw0 (.caseSum e l r) =
          .caseSum (P.liftExpr e hc.1) (fullLiftC S ℓ w hw0 l) (fullLiftC S ℓ w hw0 r) from
        P.liftComp_caseSum e hc.1 l r]
      refine ⟨⟨sl, sr⟩, congrArg₂ max ql qr, fun ρ => ?_⟩
      have hef := hFit e hc.1 ρ
      dsimp only [wireEval, compFitsW, dynX, SiteD.ofSize, e2eSiteD]
      erw [hEv e hc.1 ρ, hWk e hc.1 ρ]
      cases e.eval ρ with
      | inl x =>
        obtain ⟨g, f, wq', d'⟩ := rl (.cons x ρ)
        exact ⟨g, and_congr hef f, wq', congrArg (_ + ·) d'⟩
      | inr x =>
        obtain ⟨g, f, wq', d'⟩ := rr (.cons x ρ)
        exact ⟨g, and_congr hef f, wq', congrArg (_ + ·) d'⟩
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact nomatch hs

theorem simpleCompWithSamp_fullLiftC (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → SimpleCompWithSamp (fullLiftC S ℓ w hw0 c)
  | _, _, c, hs, hc =>
      (fullLiftC_samp_transfer_local S ℓ w hw0 (fun _ _ _ => True)
        (fun _ _ => True) (fun _ _ => 0) c hs hc).1

/-- Query count preservation across `fullLiftC` on the `SimpleCompWithSamp` fragment. -/
theorem fullLiftC_queries_of_simple (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c →
      (fullLiftC S ℓ w hw0 c).queries (fun _ => 1) (fun _ => 0) = c.queries (fun _ => 1) (fun _ => 0)
  | _, _, c, hs, hc =>
      (fullLiftC_samp_transfer_local S ℓ w hw0 (fun _ _ _ => True)
        (fun _ _ => True) (fun _ _ => 0) c hs hc).2.1

/-- `.sample`-aware version of `compFitsW_gsupp_valFitsW`. -/
theorem compFitsW_gsupp_valFitsW_samp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t), SimpleCompWithSamp c → ∀ (ρ : Env Γ),
      EnvFitsW w enc ρ → compFitsW w enc A c ρ → ∀ y ∈ gsupp I A (wireEval c ρ), ValFitsW w enc t y
  | _, _, .ret e, _, ρ, hρ, hF, _, hy => by
      cases mem_gsupp_pure hy
      exact exprFitsW_val w enc e ρ hρ hF
  | _, _, .query g e, _, ρ, _, hF, y, hy => hF.2 y (gsupp_query_inr_subset A g (e.eval ρ) hy)
  | _, _, .sample s e, _, ρ, _, hF, y, hy => hF.2 y ((gsupp_sample_iff A s e ρ y).1 hy)
  | _, _, .bind c k, hc, ρ, hρ, hF, y, hy => by
      obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy
      obtain ⟨hxV, hkF⟩ := hF.2 x hx
      exact compFitsW_gsupp_valFitsW_samp k hc.2 (.cons x ρ) ⟨hxV, hρ⟩ hkF y hyk
  | _, _, .ite b c d, hc, ρ, hρ, hF, y, hy => by
      dsimp only [wireEval] at hy
      dsimp only [compFitsW] at hF
      split at hy
      · next hbt =>
          rw [ite_eq_left hbt] at hF
          exact compFitsW_gsupp_valFitsW_samp c hc.1 ρ hρ hF.2 y hy
      · next hbf =>
          rw [ite_eq_right hbf] at hF
          exact compFitsW_gsupp_valFitsW_samp d hc.2 ρ hρ hF.2 y hy
  | _, _, .caseOpt e n s, hc, ρ, hρ, hF, y, hy => by
      have heV := exprFitsW_val w enc e ρ hρ hF.1
      have h2 := hF.2
      dsimp only [wireEval] at hy
      cases he : e.eval ρ with
      | none =>
        rw [he] at h2 hy
        exact compFitsW_gsupp_valFitsW_samp n hc.1 ρ hρ h2 y hy
      | some x =>
        rw [he] at heV h2 hy
        exact compFitsW_gsupp_valFitsW_samp s hc.2 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
  | _, _, .caseSum e l r, hc, ρ, hρ, hF, y, hy => by
      have heV := exprFitsW_val w enc e ρ hρ hF.1
      have h2 := hF.2
      dsimp only [wireEval] at hy
      cases he : e.eval ρ with
      | inl x =>
        rw [he] at heV h2 hy
        exact compFitsW_gsupp_valFitsW_samp l hc.1 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
      | inr x =>
        rw [he] at heV h2 hy
        exact compFitsW_gsupp_valFitsW_samp r hc.2 (.cons x ρ) ⟨heV, hρ⟩ h2 y hy
  | _, _, .iter _ _ _, hc, _, _, _, _, _ | _, _, .findM _ _ _, hc, _, _, _, _, _
  | _, _, .anyM _ _ _, hc, _, _, _, _, _ | _, _, .mapM _ _ _, hc, _, _, _, _, _
  | _, _, .consumeFirstM _ _ _ _, hc, _, _, _, _, _ | _, _, .foldM _ _ _ _, hc, _, _, _, _, _ =>
      nomatch hc

/-- `.sample`-aware `gsupp_fullLiftC_iff`. -/
theorem gsupp_fullLiftC_samp_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → ∀ (ρ : Env Γ) (y' : _),
      y' ∈ gsupp (adapterCompileIfaceR S ℓ w hw0) A
        (wireEval (fullLiftC S ℓ w hw0 c)
          (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ)) ↔
      ∃ y ∈ gsupp _ (e2eAnsPred S ℓ w hw0 A) (wireEval c ρ), y' = toAtomicVal ℓ X25519Pt t y
  | _, _, c, hs, hc, ρ, y' =>
      ((fullLiftC_samp_transfer_local S ℓ w hw0 A
        (fun _ _ => True) (fun _ _ => 0) c hs hc).2.2 ρ).1 y'

/-- `.sample`-aware `compFitsW_fullLiftC_iff`. -/
theorem compFitsW_fullLiftC_samp_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0)) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → ∀ (ρ : Env Γ),
      compFitsW w (@sEnc (atomicSig ℓ X25519Pt) _) A (fullLiftC S ℓ w hw0 c)
        (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) ↔
      compFitsW w (e2eEnc ℓ) (e2eAnsPred S ℓ w hw0 A) c ρ
  | _, _, c, hs, hc, ρ =>
      ((fullLiftC_samp_transfer_local S ℓ w hw0 A
        (fun _ _ => True) (fun _ _ => 0) c hs hc).2.2 ρ).2.1

/-- `.sample`-aware `wireQDom_fullLiftC_iff`. -/
theorem wireQDom_fullLiftC_samp_iff (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (Q : ∀ g : (adapterCompileIfaceR S ℓ w hw0).Tag, ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → Prop) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → ∀ (ρ : Env Γ),
      WireQDom (adapterCompileIfaceR S ℓ w hw0) A Q
        (wireEval (fullLiftC S ℓ w hw0 c)
          (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ)) ↔
      WireQDom _ (e2eAnsPred S ℓ w hw0 A) (e2eQDom S ℓ w hw0 Q) (wireEval c ρ)
  | _, _, c, hs, hc, ρ =>
      ((fullLiftC_samp_transfer_local S ℓ w hw0 A Q (fun _ _ => 0) c hs hc).2.2 ρ).2.2.1

/-- `.sample`-aware `dynX_fullLiftC_eq`. -/
theorem dynX_fullLiftC_samp_eq (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (adapterCompileIfaceR S ℓ w hw0))
    (wq : (g : (adapterCompileIfaceR S ℓ w hw0).Tag) → ((adapterCompileIfaceR S ℓ w hw0).dom g).denote → ℕ) :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (c : Comp (e2eAdapterOps ℓ x25519DecT x25519EncT) (e2eAdapterIface S ℓ BHDRCtlQuery.startDR) Γ t),
      SimpleCompWithSamp c → CompOps (IsPureLeftOp ℓ) c → ∀ (ρ : Env Γ),
      dynX A (SiteD.ofSize 1600 1600 (compSz ℓ X25519Pt w) (fun _ _ => 6) wq) (fullLiftC S ℓ w hw0 c)
        (mapEnv (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort (toDen ℓ X25519Pt) ρ) =
      dynX (e2eAnsPred S ℓ w hw0 A) (e2eSiteD S ℓ w hw0 wq) c ρ
  | _, _, c, hs, hc, ρ =>
      ((fullLiftC_samp_transfer_local S ℓ w hw0 A (fun _ _ => True) wq c hs hc).2.2 ρ).2.2.2

/-- `SitesOK A (fun _ _ => True)` holds on every `SimpleCompWithSamp` computation. -/
theorem sitesOK_true_of_simpleCompWithSamp {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t), SimpleCompWithSamp c →
      ∀ (ρ : Env Γ), SitesOK A (fun _ _ => True) c ρ
  | _, _, .ret _, _, _ | _, _, .query _ _, _, _ | _, _, .sample _ _, _, _ => trivial
  | _, _, .bind c k, hs, ρ =>
      ⟨sitesOK_true_of_simpleCompWithSamp A c hs.1 ρ,
        fun x _ => sitesOK_true_of_simpleCompWithSamp A k hs.2 (.cons x ρ)⟩
  | _, _, .ite _ c d, hs, ρ =>
      ⟨trivial, fun _ => sitesOK_true_of_simpleCompWithSamp A c hs.1 ρ,
        fun _ => sitesOK_true_of_simpleCompWithSamp A d hs.2 ρ⟩
  | _, _, .caseOpt e n s, hs, ρ =>
      ⟨trivial, by
        cases e.eval ρ with
        | none => exact sitesOK_true_of_simpleCompWithSamp A n hs.1 ρ
        | some x => exact sitesOK_true_of_simpleCompWithSamp A s hs.2 (.cons x ρ)⟩
  | _, _, .caseSum e l r, hs, ρ =>
      ⟨trivial, by
        cases e.eval ρ with
        | inl x => exact sitesOK_true_of_simpleCompWithSamp A l hs.1 (.cons x ρ)
        | inr x => exact sitesOK_true_of_simpleCompWithSamp A r hs.2 (.cons x ρ)⟩
  | _, _, .iter _ _ _, hs, _ | _, _, .findM _ _ _, hs, _ | _, _, .anyM _ _ _, hs, _
  | _, _, .mapM _ _ _, hs, _ | _, _, .consumeFirstM _ _ _ _, hs, _
  | _, _, .foldM _ _ _ _, hs, _ =>
      nomatch hs

end SampleAwareTransfer

/-! ## §3. Distributional Equivalence (`deqOnAnsPred`) for `cliAdapterHop1KeygenPureSat` -/

section DistributionalEquiv

private theorem modelAdapterTbl_eq_none_of_isInl {S : Setup} {ℓ : ℕ}
    {MP₀ : ModelPrimArgs ℓ X25519Pt}
    {o : (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT).Op} (h : IsInlOp o) :
    modelAdapterTbl (BhG S ℓ) MP₀ o = none := by
  cases o with
  | inl _ => rfl
  | inr _ => exact nomatch h

private theorem liftC_eval_of_untabled_any {S₀ : Sig} {O : Ops S₀}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t),
      CompOps (fun o => tbl o = none) c →
      ∀ ρ : Env Γ, (liftC I Emb tbl (noStbl I) c).eval ρ = simulateQ Emb.impl (c.eval ρ)
  | _, _, .ret e, hp, _ => by
      rw [liftC, liftE_eq_ret_of_exprOps Emb tbl (noStbl I) e hp]
      simp [Comp.eval]
  | _, _, .sample s e, hp, ρ => by
      have hq := qFree_of_exprOps tbl e hp
      dsimp only [liftC, noStbl]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte, Comp.eval]
      have hLift : ∀ {α : Type} (c : OracleComp unifSpec α),
          (withOpQ I Emb tbl (noStbl I)).liftP c = simulateQ Emb.impl (I.liftP c) := by
        intro α c
        induction c using OracleComp.inductionOn with
        | pure _ => simp [Iface.liftP]
        | query_bind _ _ ih =>
          simp only [Iface.liftP, simulateQ_bind, simulateQ_query, simulateQ_map, withOpQ]
          exact bind_congr ih
      exact hLift (I.smp.samp s (e.eval ρ))
  | _, _, .query _ e, hp, _ => by
      simp only [liftC, qFree_of_exprOps tbl e hp, ↓reduceIte, Comp.eval, withOpQ, simulateQ_map,
        TEmbed.impl, simulateQ_query]
      simp [Functor.map_map]
  | _, _, .bind c k, hp, ρ => by
      simp only [liftC, Comp.eval, simulateQ_bind, liftC_eval_of_untabled_any I Emb tbl c hp.1 ρ]
      exact bind_congr fun x => liftC_eval_of_untabled_any I Emb tbl k hp.2 (.cons x ρ)
  | _, _, .ite b c d, hp, ρ => by
      simp only [liftC, qFree_of_exprOps tbl b hp.1, ↓reduceIte, Comp.eval]
      cases b.eval ρ
      · exact liftC_eval_of_untabled_any I Emb tbl d hp.2.2 ρ
      · exact liftC_eval_of_untabled_any I Emb tbl c hp.2.1 ρ
  | _, _, .caseOpt e n s, hp, ρ => by
      simp only [liftC, qFree_of_exprOps tbl e hp.1, ↓reduceIte, Comp.eval]
      cases e.eval ρ with
      | none => exact liftC_eval_of_untabled_any I Emb tbl n hp.2.1 ρ
      | some x => exact liftC_eval_of_untabled_any I Emb tbl s hp.2.2 (.cons x ρ)
  | _, _, .caseSum e l r, hp, ρ => by
      simp only [liftC, qFree_of_exprOps tbl e hp.1, ↓reduceIte, Comp.eval]
      cases e.eval ρ with
      | inl x => exact liftC_eval_of_untabled_any I Emb tbl l hp.2.1 (.cons x ρ)
      | inr y => exact liftC_eval_of_untabled_any I Emb tbl r hp.2.2 (.cons y ρ)
  | _, _, .iter n e body, hp, ρ => by
      simp only [liftC, qFree_of_exprOps tbl e hp.1, ↓reduceIte, Comp.eval, simulateQ_iterM]
      exact congrArg (fun f => iterM f n (e.eval ρ))
        (funext fun a => liftC_eval_of_untabled_any I Emb tbl body hp.2 (.cons a ρ))
  | _, _, .findM K l p, hp, ρ => by
      simp only [liftC, qFree_of_exprOps tbl l hp.1, ↓reduceIte, Comp.eval, simulateQ_findML]
      exact congrArg (fun f => findML f ((l.eval ρ).take K))
        (funext fun x => liftC_eval_of_untabled_any I Emb tbl p hp.2 (.cons x ρ))
  | _, _, .anyM K l p, hp, ρ => by
      simp only [liftC, qFree_of_exprOps tbl l hp.1, ↓reduceIte, Comp.eval, simulateQ_anyML]
      exact congrArg (fun f => anyML f ((l.eval ρ).take K))
        (funext fun x => liftC_eval_of_untabled_any I Emb tbl p hp.2 (.cons x ρ))
  | _, _, .mapM K l f, hp, ρ => by
      simp only [liftC, qFree_of_exprOps tbl l hp.1, ↓reduceIte, Comp.eval, simulateQ_mapML]
      exact congrArg (fun g => mapML g ((l.eval ρ).take K))
        (funext fun x => liftC_eval_of_untabled_any I Emb tbl f hp.2 (.cons x ρ))
  | _, _, .consumeFirstM K l p mk, hp, ρ => by
      have hq : (qFree tbl l && qFree tbl mk) = true := by
        simp [qFree_of_exprOps tbl l hp.1, qFree_of_exprOps tbl mk hp.2.2]
      simp only [liftC, hq, ↓reduceIte, Comp.eval, simulateQ_consumeFirstML]
      exact congrArg (fun f => consumeFirstML f (fun x => mk.eval (.cons x ρ)) ((l.eval ρ).take K))
        (funext fun x => liftC_eval_of_untabled_any I Emb tbl p hp.2.1 (.cons x ρ))
  | _, _, .foldM K l z f, hp, ρ => by
      have hq : (qFree tbl l && qFree tbl z) = true := by
        simp [qFree_of_exprOps tbl l hp.1, qFree_of_exprOps tbl z hp.2.1]
      simp only [liftC, hq, ↓reduceIte, Comp.eval, simulateQ_foldML]
      exact congrArg (fun g => foldML g (z.eval ρ) ((l.eval ρ).take K))
        (funext fun x => funext fun acc =>
          liftC_eval_of_untabled_any I Emb tbl f hp.2.2 (.cons x (.cons acc ρ)))

private theorem liftRed_eval_of_untabled_any {S₀ : Sig} {O : Ops S₀}
    {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (R : CostedReduction O I G Cd .unit .unit .bool .bool)
    (hOp : RedOps (fun o => tbl o = none) R)
    (Adv : Unit → OracleComp (unifSpec + G) Bool) (x : Unit) :
    (liftRed I Emb tbl (noStbl I) R).eval Adv x = simulateQ Emb.impl (R.eval Adv x) := by
  dsimp only [liftRed, CostedReduction.eval, CostedReduction.impl]
  rw [simulateQ_bind, liftC_eval_of_untabled_any I Emb tbl R.init hOp.1]
  refine bind_congr fun p => ?_
  rw [simulateQ_bind, (simulateQ_run_hom (ans := Emb.impl) (impl' := handlerImpl R.handle)
    (fun q s => by
      rcases q with _ | _
      · simp [handlerImpl, withOpQ, StateT.run_lift]
      · simp [handlerImpl, StateT.run_mk, liftC_eval_of_untabled_any I Emb tbl R.handle hOp.2.1])
    (Adv p.1) p.2).symm]
  exact bind_congr fun _ => liftC_eval_of_untabled_any I Emb tbl R.finish hOp.2.2 _

/-- Exact `OracleComp` equality: `pureAdapterRedOf` evaluates identically to `Emb.impl` applied to
`reSampR (atomicSampFn ...) R_orig` (no `NoSamples` needed!). -/
theorem pureAdapterRedOf_eval_eq_reSampR (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hOp : RedOps IsInlOp R_orig) (Adv : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool) (x : Unit) :
    (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig).eval Adv x =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
        ((reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig).eval Adv x) := by
  dsimp only [pureAdapterRedOf]
  rw [redUnInl_eval]
  let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
  have hNone : ∀ {Γ t} (c : Comp _ (e2eBhAdapterIface S ℓ X25519Pt) Γ t), CompOps IsInlOp c →
      CompOps (fun o => modelAdapterTbl (BhG S ℓ) MP₀ o = none)
        (reSampC (atomicSampFn ℓ X25519Pt w hw0) c) :=
    fun c hc => compOps_mono (fun _ h => modelAdapterTbl_eq_none_of_isInl h) _
      ((compOps_reSampC _ _ c).2 hc)
  exact (inlRed_eval _ _ _).trans (liftRed_eval_of_untabled_any _ _ _ R₀
    ⟨hNone R_orig.init hOp.1, hNone R_orig.handle hOp.2.1, hNone R_orig.finish hOp.2.2⟩ Adv x)

private theorem pureAdapterRedOf_handle_eval_eq_reSamp (S : Setup) (ℓ : ℕ)
    (MP₀ : ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt)
      .unit .unit .bool .bool)
    (hOpH : CompOps IsInlOp R_orig.handle)
    (ρ : Env [R_orig.σ, (e2eBhAdapterCodec S ℓ X25519Pt).Q]) :
    (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig).handle.eval ρ =
      simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl
        ((reSampC (I := e2eBhAdapterIface S ℓ X25519Pt)
          (atomicSampFn ℓ X25519Pt w hw0) R_orig.handle).eval ρ) :=
  (compUnInl_eval _ _ ρ).trans
    ((Comp.inlR_eval _ ρ).trans
      (liftC_eval_of_untabled_any _ _ _ _
        (compOps_mono (fun _ h => modelAdapterTbl_eq_none_of_isInl h) _
          ((compOps_reSampC _ _ R_orig.handle).2 hOpH)) ρ))

/-- Saturating-`idx` invariance of `cliAdapterHop1KeygenPureSat` on `.eval` whenever `qStart ≤ 2 ^ (w - 2)`. -/
theorem cliAdapterHop1KeygenPureSat_eval_eq_pureR (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    {qStart w : ℕ} (hw0 : 0 < w) (hq : qStart ≤ 2 ^ (w - 2))
    (Adv : Unit → OracleComp (unifSpec + BhCliG S ℓ) Bool) (x : Unit) :
    (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).eval Adv x =
      (cliAdapterHop1KeygenPureR S ℓ b qStart w hw0).eval Adv x := by
  obtain ⟨_, opH, _⟩ := redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart
  dsimp only [cliAdapterHop1KeygenPureSat, withAdapterCodecSat, CostedReduction.eval,
    CostedReduction.impl]
  refine bind_congr fun _ => ?_
  have hHandler : handlerImpl (C := e2eBhAdapterCodecSat S ℓ X25519Pt w)
        (cliAdapterHop1KeygenPureR S ℓ b qStart w hw0).handle =
      handlerImpl (C := e2eBhAdapterCodec S ℓ X25519Pt)
        (cliAdapterHop1KeygenPureR S ℓ b qStart w hw0).handle := by
    apply QueryImpl.ext; intro q
    rcases q with _ | _ | ⟨idx, sq⟩
    · rfl
    · rfl
    · simp only [handlerImpl, QueryImpl.mk_apply, e2eBhAdapterCodecSat]
      apply congrArg StateT.mk
      funext s
      apply congrArg (· >>= _)
      by_cases hlt : idx < qStart
      · rw [Nat.min_eq_left (by omega)]
      · have hOut : ∀ (s0 : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).σ.denote)
            (j : ℕ), ¬ (j < qStart) →
            (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
              (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT) (adapterIfaceHom S ℓ X25519Pt)
                (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle)).eval
              (.cons s0 (.cons (.inr (j, smQenc sq)) .nil)) =
            pure ((Sum.inr (none, (none, none)) : (e2eBhAdapterCodec S ℓ X25519Pt).R.denote), s0) := by
          intro s0 j hj
          dsimp only [cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle, mapComp, reSampC,
            Comp.eval]
          have hdec : (decide (j < qStart)) = false := decide_eq_false hj
          change (if decide (j < qStart) = true then _ else _) = _
          rw [hdec]
          rfl
        let s0 : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).σ.denote := s
        let ρSat : Env [_, _] := .cons s0
          (.cons ((e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨min idx (2 ^ (w - 2)), sq⟩)) .nil)
        let ρRaw : Env [_, _] := .cons s0
          (.cons ((e2eBhAdapterCodec S ℓ X25519Pt).qenc (.inr ⟨idx, sq⟩)) .nil)
        have hCore : (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
              (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle).eval ρSat =
            (reSampC (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
              (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).handle).eval ρRaw := by
          dsimp only [ρSat, ρRaw]
          rw [cliAdapterHop1KeygenAtomic_handle_eq_local]
          exact (hOut s0 _ (by omega)).trans (hOut s0 idx hlt).symm
        exact (pureAdapterRedOf_handle_eval_eq_reSamp S ℓ (adapterBaseMP ℓ) w hw0 _ opH ρSat).trans
          ((congrArg (simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl) hCore).trans
            (pureAdapterRedOf_handle_eval_eq_reSamp S ℓ (adapterBaseMP ℓ) w hw0 _ opH ρRaw).symm)
  rw [hHandler]

/-- Exact simulation identity: simulating `cliAdapterHop1KeygenPureSat` under `simMPrimAdv` equals
the re-sampled `cliAdapterHop1KeygenAtomic` computation. -/
theorem simulateQ_simMPrimAdv_cliAdapterHop1KeygenPureSat_eq_reSampR
    (S : Setup) (ℓ : ℕ) (b : QueryBudget) {qStart w : ℕ} (hw0 : 0 < w)
    (hq : qStart ≤ 2 ^ (w - 2)) (MP : ModelPrimBundle ℓ X25519Pt) (A : CliGameAdversary S ℓ (BitVec 512)) :
    simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        ((cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).eval (fun _ => cliGameAdversaryReassoc A) ()) =
      (reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0)
        (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)).eval (fun _ =>
          cliGameAdversaryReassoc A) () := by
  rw [cliAdapterHop1KeygenPureSat_eval_eq_pureR S ℓ b hw0 hq]
  dsimp only [cliAdapterHop1KeygenPureR]
  rw [pureAdapterRedOf_eval_eq_reSampR S ℓ (adapterBaseMP ℓ) w hw0 _
    (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart)]
  have hSimId : ∀ {α : Type} (m : OracleComp (unifSpec + BhG S ℓ) α),
      simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        (simulateQ (modelE ℓ X25519Pt (BhG S ℓ)).impl m) = m := by
    intro α m
    induction m using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q _ ih =>
        simp only [simulateQ_bind]
        have hq' : simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
            ((modelE ℓ X25519Pt (BhG S ℓ)).impl q) = liftM (OracleSpec.query q) := by
          rcases q with _ | _
          all_goals
            dsimp only [TEmbed.impl, modelE, TEmbed.mid]
            rw [id_map, simulateQ_query]
            rfl
        change (simulateQ _ ((modelE ℓ X25519Pt (BhG S ℓ)).impl q) >>= _) =
          liftM (OracleSpec.query q) >>= _
        rw [hq']
        exact bind_congr ih
  exact hSimId _

/-- **Distributional `deqOnAnsPred` equivalence** for `cliAdapterHop1KeygenPureSat` vs
`cliDslBA_hop1Keygen` under every `MP : ModelPrimBundle ℓ X25519Pt` and every answer predicate `P`,
bridging the macro-free `w`-bit `.rand` draw for `Comp.sample (.base .bv256) .unit`. -/
theorem deqOnAnsPred_cliDslBA_hop1Keygen_pureSat
    (S : Setup) (ℓ : ℕ) (b : QueryBudget) {qStart w : ℕ} (hw0 : 0 < w)
    (hq : qStart ≤ 2 ^ (w - 2)) (MP : ModelPrimBundle ℓ X25519Pt)
    (A : CliGameAdversary S ℓ (BitVec 512)) (P : (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → Prop) :
    deqOnAnsPred (spec := BhG S ℓ) P (cliDslBA_hop1Keygen S ℓ b qStart A)
      (simulateQ (simMPrimAdv ℓ X25519Pt MP (BhGA S ℓ))
        ((cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).eval (fun _ => cliGameAdversaryReassoc A) ())) := by
  rw [simulateQ_simMPrimAdv_cliAdapterHop1KeygenPureSat_eq_reSampR S ℓ b hw0 hq MP A]
  have hDEq := eval_reSampR (atomicSampFn ℓ X25519Pt w hw0) (atomicSampFn_deq ℓ X25519Pt w hw0)
    (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    (fun _ => cliGameAdversaryReassoc A) ()
  intro σ impl hCoin s
  let impl' : QueryImpl (unifSpec + BhG S ℓ) (StateT σ ProbComp) := QueryImpl.mk fun q =>
    simulateQ impl (restrictAnsPred (spec := BhG S ℓ) P q)
  have hCoin' : CoinUnif (QueryImpl.mk fun n => (e2eBhAdapterIface S ℓ X25519Pt).fwdU n) impl' := fun n st => by
    have hEq : simulateQ impl' ((e2eBhAdapterIface S ℓ X25519Pt).fwdU n) =
        simulateQ impl (advCoin (specAnsPred (BhG S ℓ) P) n) := by
      change simulateQ impl' (OracleSpec.query (spec := unifSpec + BhG S ℓ) (Sum.inl n)) =
        simulateQ impl (OracleSpec.query (spec := unifSpec + specAnsPred (BhG S ℓ) P) (Sum.inl n))
      rw [simulateQ_spec_query]
      rfl
    rw [hEq]
    exact hCoin n st
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + BhG S ℓ) α),
      simulateQ impl (simulateQ (restrictAnsPred (spec := BhG S ℓ) P) oa) = simulateQ impl' oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ ih =>
        simp only [simulateQ_bind, simulateQ_spec_query, impl']
        exact bind_congr ih
  rw [hSim, hSim]
  exact (hDEq σ impl' hCoin' s).symm

end DistributionalEquiv

/-! ## §4. `.sample`-Aware Total Compilation (`totalGenCF_sample`, `simpleCompWithSamp_totalGenOKCF`) -/

section TotalCompileWithSamp

private theorem none_notMem_sim_obind_local {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α β : Type}
    {m : OracleComp spec₁ (Option α)} {k : α → OracleComp spec₁ (Option β)}
    (hm : none ∉ support (simulateQ impl m)) (hk : ∀ x, none ∉ support (simulateQ impl (k x))) :
    none ∉ support (simulateQ impl (obind m k)) := by
  unfold obind
  rw [simulateQ_bind, mem_support_bind_iff]
  rintro ⟨_ | x, ho, hcont⟩
  · exact hm ho
  · exact hk x hcont

private theorem none_notMem_sim_obind_pure_local {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α β : Type}
    {m : OracleComp spec₁ (Option α)} {f : α → Option β}
    (hm : none ∉ support (simulateQ impl m)) (hf : ∀ x, f x ≠ none) :
    none ∉ support (simulateQ impl (obind m (fun x => pure (f x)))) :=
  none_notMem_sim_obind_local impl hm fun x => by
    simp [(hf x).symm]

private theorem blockAt_split_local {p : RAMProgram numRegs} {o : ℕ} (o' : ℕ)
    {b₁ b₂ : List (RAMInstr numRegs)} (h : BlockAt p o (b₁ ++ b₂)) (ho : o + b₁.length = o') :
    BlockAt p o b₁ ∧ BlockAt p o' b₂ :=
  ⟨h.left, blockAt_cast o' h.right ho⟩

private theorem blockAt_split1_local {p : RAMProgram numRegs} {o : ℕ} (o' : ℕ)
    {i : RAMInstr numRegs} {b₂ : List (RAMInstr numRegs)} (h : BlockAt p o ([i] ++ b₂))
    (ho : o + 1 = o') : p[o]? = some i ∧ BlockAt p o' b₂ :=
  ⟨BlockAt.singleton h.left, blockAt_cast o' h.right ho⟩

private theorem rightQueriesWithin_pure {ι : Type} {spec : OracleSpec ι} {α : Type}
    (a : α) (n : ℕ) :
    RightQueriesWithin (pure a : OracleComp (unifSpec + spec) α) n := by
  simp [RightQueriesWithin]

private theorem rightQueriesWithin_sim_obind_local {ι₁ ι₃ : Type} {spec₁ : OracleSpec ι₁}
    {S₂ : OracleSpec ι₃} (impl : QueryImpl spec₁ (OracleComp (unifSpec + S₂))) {α β : Type}
    {m : OracleComp spec₁ (Option α)} {k : α → OracleComp spec₁ (Option β)} {q₁ q₂ : ℕ}
    (hm : RightQueriesWithin (simulateQ impl m) q₁)
    (hk : ∀ x, RightQueriesWithin (simulateQ impl (k x)) q₂) :
    RightQueriesWithin (simulateQ impl (obind m k)) (q₁ + q₂) := by
  unfold obind
  rw [simulateQ_bind]
  refine rightQueriesWithin_bind hm fun o _ => ?_
  rcases o with _ | x
  · rw [simulateQ_pure]
    exact rightQueriesWithin_pure _ q₂
  · exact hk x

private theorem rightQueriesWithin_sim_obind_pure_local {ι₁ ι₃ : Type} {spec₁ : OracleSpec ι₁}
    {S₂ : OracleSpec ι₃} (impl : QueryImpl spec₁ (OracleComp (unifSpec + S₂))) {α β : Type}
    {m : OracleComp spec₁ (Option α)} {f : α → Option β} {q q' : ℕ}
    (hm : RightQueriesWithin (simulateQ impl m) q) (hq : q ≤ q') :
    RightQueriesWithin (simulateQ impl (obind m (fun x => pure (f x)))) q' :=
  rightQueriesWithin_mono
    (rightQueriesWithin_sim_obind_local impl hm fun _ => by
      rw [simulateQ_pure]
      exact rightQueriesWithin_pure _ 0)
    (by omega)

private theorem TotalGenOKCF.mono_local {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {g : Gen}
    {len req : ℕ} {F₁ F₂ : Env Γ → ℕ} {cm : Comp O I Γ t} {Q₁ Q₂ : ℕ}
    (h : TotalGenOKCF P w enc A g len req F₁ cm Q₁) (hF : ∀ ρ, F₁ ρ ≤ F₂ ρ) (hQ : Q₁ ≤ Q₂) :
    TotalGenOKCF P w enc A g len req F₂ cm Q₂ := by
  obtain ⟨hl, time, htb, hok⟩ := h
  exact ⟨hl, time, fun ρ => (htb ρ).trans (hF ρ), fun p offs dst room o hr hblk ρ hb =>
    let ⟨F, hAt, hnn, hRQ⟩ := hok p offs dst room o hr hblk ρ hb
    ⟨F, hAt, hnn, fun c => rightQueriesWithin_mono (hRQ c) hQ⟩⟩

private theorem no_none_and_zero_rightQ_of_guardRun_map
    {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S₀ T} {A : AnsPred I}
    {α β : Type} (f : α → β) (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (m : OracleComp (unifSpec + wireSpec I) (Option α))
    (hNN : none ∉ support (Option.map f <$> guardRun I A m))
    (hRQ : RightQueriesWithin (Option.map f <$> guardRun I A m) 0) :
    none ∉ support (simulateQ (implWhere P) m) ∧
      RightQueriesWithin (simulateQ (implWhere P) m) 0 := by
  induction m using OracleComp.inductionOn with
  | pure o =>
      rcases o with _ | a
      · exact absurd (by simp [guardRun]) hNN
      · refine ⟨by simp [simulateQ_pure], ?_⟩
        rw [simulateQ_pure]
        exact rightQueriesWithin_pure _ 0
  | query_bind q k ih =>
      rcases q with u | t
      · have hEq : Option.map f <$> guardRun I A
            (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inl u)) >>= k) =
            (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inl u)) >>= fun r =>
              Option.map f <$> guardRun I A (k r)) := by
          simp [guardRun, simulateQ_bind, OptionT.run_bind, map_bind, ansGuard]
        rw [hEq] at hNN hRQ
        have hSub : ∀ r, none ∉ support (Option.map f <$> guardRun I A (k r)) ∧
            RightQueriesWithin (Option.map f <$> guardRun I A (k r)) 0 := fun r =>
          ⟨fun hmem => hNN (by
              rw [mem_support_bind_iff]
              exact ⟨r, by
                rw [support_liftM]
                exact ⟨r, rfl⟩, hmem⟩),
            by
              simp only [RightQueriesWithin, construct_query_bind] at hRQ
              exact hRQ r⟩
        have hSim : simulateQ (implWhere P)
            (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inl u)) >>= k) =
            (liftM (OracleSpec.query (spec := unifSpec + specWhere (wireSpec I) P) (.inl u)) >>=
              fun r => simulateQ (implWhere P) (k r)) := by
          simp [simulateQ_bind, implWhere]
        rw [hSim]
        refine ⟨?_, fun r => (ih r (hSub r).1 (hSub r).2).2⟩
        rw [mem_support_bind_iff]
        rintro ⟨r, _, hmem⟩
        exact (ih r (hSub r).1 (hSub r).2).1 hmem
      · exfalso
        classical
        have hEq : Option.map f <$> guardRun I A
            (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inr t)) >>= k) =
            (liftM (OracleSpec.query (spec := unifSpec + wireSpec I) (.inr t)) >>= fun ans =>
              if A t.1 t.2 ans then Option.map f <$> guardRun I A (k ans) else pure none) := by
          simp only [guardRun, simulateQ_bind, OptionT.run_bind, map_bind, simulateQ_spec_query,
            ansGuard, OptionT.run_lift, Option.elimM, bind_assoc, pure_bind, map_pure]
          refine bind_congr fun ans => ?_
          by_cases hA : A t.1 t.2 ans
          · simp only [hA, ↓reduceIte, OptionT.run_pure, pure_bind, Option.elim_some]
          · simp only [Option.elim_some, hA, ↓reduceIte, OptionT.run_failure, pure_bind,
              Option.elim_none, Option.join_none, Option.map_none]
        rw [hEq] at hRQ
        simp only [RightQueriesWithin, construct_query_bind] at hRQ
        omega

private theorem rightQueriesWithin_map_wireCoins {S₀ : Sig} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T} {α β : Type} (g : α → β) (p : ProbComp α) :
    RightQueriesWithin (g <$> simulateQ (wireCoins I) p) 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ =>
    rw [simulateQ_pure, map_pure]
    exact rightQueriesWithin_pure _ 0
  | query_bind _ _ ih =>
    simp only [simulateQ_bind, map_bind]
    exact ih

private theorem totalGenCF_ret_of_genOK_local {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
    {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ}
    (hE : GenOK w RAMMacros.none enc B ge le re Xe e) :
    TotalGenOKCF P w enc A ge le re (fun ρ => B * e.cost + Xe ρ) (Comp.ret e) 0 := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  refine ⟨hlE, tE, hbE, fun p offs dst room o hr hblk ρ hb => ?_⟩
  obtain ⟨gE, hgE⟩ := okE p offs dst room o hr hblk ρ hb (spec := wireSpec I)
  exact ⟨fun c => pure (some (e.eval ρ, gE c)), CompOKG_ret_of e ρ hb hgE,
    fun _ => by simp, fun _ => by
      rw [simulateQ_pure]
      exact rightQueriesWithin_pure _ 0⟩

private theorem totalGenCF_bind_local {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {u t : Ty S₀} (c : Comp O I Γ u) (k : Comp O I (u :: Γ) t)
    {gc gk : Gen} {lc rc lk rk Qc Qk : ℕ} {Fc : Env Γ → ℕ} {Fk : Env (u :: Γ) → ℕ}
    (Y : Env Γ → ℕ)
    (hC : TotalGenOKCF P w enc A gc lc rc Fc c Qc)
    (hK : TotalGenOKCF P w enc A gk lk rk Fk k Qk)
    (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ) :
    TotalGenOKCF P w enc A (codeLet gc gk lc lk) (lc + lk + 6)
      (max 3 (max (rc + 1) (rk + 2))) (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) (Qc + Qk) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC
  obtain ⟨hlK, tk, hbK, okK⟩ := hK
  refine ⟨fun offs dst o => by
      simp [codeLet, hlC, hlK, copyFin_length]
      omega,
    fun ρ => tc ρ + Y ρ + 6,
    fun ρ => by
      have := hbC ρ
      dsimp only
      omega,
    fun p offs dst room o hr hblk ρ hb => ?_⟩
  simp only [codeLet, List.append_assoc] at hblk
  obtain ⟨h1, hblk⟩ := blockAt_split_local (o + lc) hblk (by rw [hlC])
  obtain ⟨h2, h3⟩ := blockAt_split_local (o + lc + lk) hblk (by rw [hlK])
  obtain ⟨Fc_m, hcAt, hcNN, hcRQ⟩ := okC p offs (dst + 1) (room - 1) o (by omega) h1 ρ hb
  choose Fk_m hkAll using fun x =>
    okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega) h2 (.cons x ρ) hb
  exact ⟨bindModel dst Fc_m Fk_m,
    CompOKG_bind_of c k offs dst room o lc lk tc tk Y (by omega)
      (fun ρ' x hx => (hbK (.cons x ρ')).trans (hY ρ' x hx)) ρ hb hcAt (fun x => (hkAll x).1) h3,
    fun c₀ => none_notMem_sim_obind_local (implWhere P) (hcNN c₀) (fun ac =>
      none_notMem_sim_obind_pure_local (implWhere P) ((hkAll ac.1).2.1 ac.2) (fun _ => by simp)),
    fun c₀ => rightQueriesWithin_sim_obind_local (implWhere P) (hcRQ c₀) (fun ac =>
      rightQueriesWithin_sim_obind_pure_local (implWhere P) ((hkAll ac.1).2.2 ac.2) le_rfl)⟩

private theorem totalGenCF_codePrim_local {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} {u t : Ty S₀} (e : Expr O Γ u)
    (cmPrim : Comp O I (u :: Γ) t) (cmTarget : Comp O I Γ t)
    {ge gP : Gen} {le re lP rP Q : ℕ}
    {Fe : Env Γ → ℕ} {FP : Env (u :: Γ) → ℕ}
    (hRet : TotalGenOKCF P w enc A ge le re Fe (Comp.ret e) 0)
    (hPrim : TotalGenOKCF P w enc A gP lP rP FP cmPrim Q)
    (hWE : ∀ ρ, wireEval (Comp.bind (Comp.ret e) cmPrim) ρ = wireEval cmTarget ρ)
    (hFits : ∀ ρ, compFitsW w enc A cmTarget ρ →
      exprFitsW w enc e ρ ∧ compFitsW w enc A cmPrim (.cons (e.eval ρ) ρ)) :
    TotalGenOKCF P w enc A (codePrim ge le gP)
      (le + lP + 6) (max 3 (max (re + 1) (rP + 2)))
      (fun ρ => Fe ρ + FP (.cons (e.eval ρ) ρ) + 6) cmTarget Q := by
  obtain ⟨hl, time, htb, hok⟩ := totalGenCF_bind_local P (Comp.ret e) cmPrim
    (fun ρ => FP (.cons (e.eval ρ) ρ)) hRet hPrim
    (fun ρ x hx => by
      obtain rfl := eq_of_mem_gsupp_ret hx
      exact le_rfl)
  refine ⟨hl, time, htb, fun p offs dst room o hr hblk ρ hb => ?_⟩
  obtain ⟨F, hAt, hnn, hRQ⟩ := hok p offs dst room o hr hblk ρ hb
  have hWA : wireEvalA I A (Comp.bind (Comp.ret e) cmPrim) ρ = wireEvalA I A cmTarget ρ := by
    unfold wireEvalA
    rw [hWE ρ]
  exact ⟨F, ⟨fun c => (hAt.1 c).trans hWA, hAt.2.mono
      (fun c ⟨hFP, hfit⟩ =>
        let ⟨hef, hpf⟩ := hFits ρ hfit
        ⟨hFP, ⟨hef, fun x hx => by
          obtain rfl := eq_of_mem_gsupp_ret hx
          exact ⟨exprFitsW_val w enc e ρ hFP.2.2.2.2.2.2 hef, hpf⟩⟩⟩)
      (fun _ _ _ _ ⟨hd, hv⟩ => ⟨hd, hWE ρ ▸ hv⟩) le_rfl⟩,
    hnn, fun c => rightQueriesWithin_mono (hRQ c) (by omega)⟩

/-- Total compilation for `.sample s e`, derived directly from `SampCodeOK` (0 `.inr` queries). -/
theorem totalGenCF_sample {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S₀)} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    {ge : Computational.Proofs.WordRAM.Compile.ExprCompile.Gen} {le re : ℕ} {Xe : Env Γ → ℕ}
    (sc : SampCode I)
    (hE : Computational.Proofs.WordRAM.Compile.ExprCompile.GenOK w RAMMacros.none enc B ge le re Xe e)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc) :
    TotalGenOKCF P w enc A
      (Computational.Proofs.WordRAM.Compile.CompGen.codePrim ge le (sc.gS s))
      (le + sc.lS s + 6) (max 3 (max (re + 1) (sc.rS s + 2)))
      (fun ρ => B * (Comp.sample s e).cost + (Xe ρ + (sc.XS s (e.eval ρ) + 6)))
      (Comp.sample s e) 0 := by
  obtain ⟨hlS, hSΓ⟩ := hsc s
  obtain ⟨tS, hbS, okS⟩ := hSΓ Γ
  have hPrimGen : TotalGenOKCF P w enc A (sc.gS s) (sc.lS s) (sc.rS s)
      (fun ρ' => B * I.smp.sCost s + sc.XS s (envHead ρ'))
      (Comp.sample s (.var .zero) : Comp O I (_ :: Γ) _) 0 :=
    ⟨hlS, tS,
     fun ρ' => by
       cases ρ' with
       | cons x ρ'' => exact hbS x ρ'',
     fun p offs dst room o hr hblk ρ' hb => by
       obtain ⟨F, hEq, hJ⟩ := okS p offs dst room o hr hblk ρ' hb
       have hBoth : ∀ c, none ∉ support (simulateQ (implWhere P) (F c)) ∧
           RightQueriesWithin (simulateQ (implWhere P) (F c)) 0 :=
         fun c => no_none_and_zero_rightQ_of_guardRun_map Prod.fst P (F c)
           (by
             rw [hEq c, wireEvalA_sample, support_map]
             rintro ⟨_, _, h⟩
             cases h)
           (by
             rw [hEq c, wireEvalA_sample]
             exact rightQueriesWithin_map_wireCoins some _)
       exact ⟨F, ⟨hEq, hJ⟩, fun c => (hBoth c).1, fun c => (hBoth c).2⟩⟩
  refine TotalGenOKCF.mono_local (totalGenCF_codePrim_local P e _ (Comp.sample s e)
    (totalGenCF_ret_of_genOK_local P e hE) hPrimGen
    (fun _ => by
      simp only [wireEval, Expr.eval]
      rfl)
    (fun _ h => ⟨h.1, trivial, h.2⟩)) ?_ le_rfl
  intro ρ
  dsimp only [Comp.cost, envHead]
  simp only [Nat.mul_add]
  omega

/-- **`.sample`-aware total compilation (`simpleCompWithSamp_totalGenOKCF`)**: extends
`CliHop1QueryTotal.simpleComp_totalGenOKCF` to `SimpleCompWithSamp` via `totalGenCF_sample`
(`Q = cm.queries (fun _ => 1) (fun _ => 0)` — `.sample` contributes `0` oracle queries). -/
theorem simpleCompWithSamp_totalGenOKCF {S₀ : Sig} {O : Ops S₀} {ι₀ : Type} {T : OracleSpec ι₀}
    {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {U_op : {_ : O.Op} → Prop} (U_tag : I.Tag → Prop)
    {w B : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn (@U_op) w RAMMacros.none enc B E)
    (hB : 28 ≤ B) (hwB : 23 * w + 30 ≤ 128 * B)
    (hsc : SampCodeOK (O := O) w RAMMacros.none enc A B sc)
    (hQTot : ∀ g, U_tag g →
      TotalPrimOKC (O := O) P w enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
        (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x))
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hSimple : SimpleCompWithSamp cm)
    (hX : CompXB A E (asmExtCodeC sc qc concreteCompMapCfmCode) cm X)
    (hO : CompOps (@U_op) cm) (hQ : QueriesIn U_tag cm) :
    let EC := asmExtCodeC (O := O) sc qc concreteCompMapCfmCode
    TotalGenOKCF P w enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      (fun ρ => B * cm.cost + X ρ) cm (cm.queries (fun _ => 1) (fun _ => 0)) ∧
    TotalGenOKCF P w enc A (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
      (fun ρ => B * costAtS cm ρ + X ρ) cm (cm.queries (fun _ => 1) (fun _ => 0)) := by
  intro EC
  let TGen := fun {Γ' t'} (cm' : Comp O I Γ' t') (F : Env Γ' → ℕ) =>
    TotalGenOKCF P w enc A (compileComp w E EC cm') (compLen E EC cm') (compReq E EC cm') F cm'
      (cm'.queries (fun _ => 1) (fun _ => 0))
  have hExpr : ∀ {Γ' : List (Ty S₀)} {t' : Ty S₀} (e : Expr O Γ' t'), ExprOps (@U_op) e →
      GenOK w RAMMacros.none enc B (compileExpr w E e) (exprLen E e) (exprReq E e)
        (exprExtra E e) e :=
    fun e he => compileExpr_okOn E hE hB hwB e he
  induction hX with
  | ret e X h =>
      have hR : TotalGenOKCF P w enc A (compileExpr w E e) (exprLen E e) (exprReq E e)
          (fun ρ => B * (Comp.ret (I := I) e).cost + X ρ) (Comp.ret e) 0 :=
        TotalGenOKCF.mono_local (totalGenCF_ret_of_genOK_local P e (hExpr e hO))
          (fun ρ => by
            have := h ρ
            dsimp only [Comp.cost]
            rw [Nat.mul_add, Nat.mul_one]
            omega)
          le_rfl
      exact ⟨hR, hR⟩
  | sample s e X h =>
      have hS := TotalGenOKCF.mono_local (F₂ := fun ρ => B * (Comp.sample s e).cost + X ρ)
        (totalGenCF_sample P s e sc (hExpr e hO) hsc)
        (fun ρ => by
          have h1 := h ρ
          dsimp only [EC, asmExtCodeC, mkExtCodeC] at h1
          omega)
        le_rfl
      exact ⟨hS, hS⟩
  | query g e X h =>
      obtain ⟨hlQ, hQΓ⟩ := hQTot g hQ
      obtain ⟨tQ, hbQ, okQ⟩ := hQΓ _
      have hPrim : TotalGenOKCF P w enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
          (fun ρ' => B * I.qCost g + qc.XQ g (envHead ρ'))
          (Comp.query g (.var .zero) : Comp O I (_ :: _) _) 1 :=
        ⟨hlQ, tQ,
         fun ρ' => by
           cases ρ' with
           | cons x ρ'' => simpa only [envHead_cons] using hbQ x ρ'',
         okQ⟩
      have hQ1 := TotalGenOKCF.mono_local (F₂ := fun ρ => B * (Comp.query g e).cost + X ρ)
        (totalGenCF_codePrim_local P e _ (Comp.query g e)
          (totalGenCF_ret_of_genOK_local P e (hExpr e hO)) hPrim
          (fun _ => by
            simp only [wireEval, Expr.eval]
            rfl)
          (fun _ h => ⟨h.1, trivial, h.2⟩))
        (fun ρ => by
          have h1 := h ρ
          dsimp only [EC, asmExtCodeC, mkExtCodeC, Comp.cost, envHead] at h1 ⊢
          simp only [Nat.mul_add]
          omega)
        le_rfl
      exact ⟨hQ1, hQ1⟩
  | bind c k Xc Xk X _ _ h ihc ihk =>
      obtain ⟨ihcS, ihcA⟩ := ihc hSimple.1 hO.1 hQ.1
      obtain ⟨ihkS, ihkA⟩ := ihk hSimple.2 hO.2 hQ.2
      refine ⟨TotalGenOKCF.mono_local
          (totalGenCF_bind_local P c k (fun ρ => B * k.cost + (X ρ - Xc ρ)) ihcS ihkS
            (fun ρ x hx => by
              have := (h ρ).2 x hx
              omega))
          (fun ρ => by
            have := (h ρ).1
            dsimp only [Comp.cost]
            simp only [Nat.mul_add, Nat.mul_one]
            omega)
          le_rfl,
        TotalGenOKCF.mono_local
          (totalGenCF_bind_local P c k
            (fun ρ =>
              B * (match c.pureEval? ρ with
                | some x => costAtS k (.cons x ρ)
                | none => k.cost) + (X ρ - Xc ρ))
            ihcA ihkA
            (fun ρ x hx => by
              have h2 := (h ρ).2 x hx
              rcases hp : c.pureEval? ρ with _ | x0
              · have := Nat.mul_le_mul_left B (costAtS_le_cost k (.cons x ρ))
                dsimp only
                omega
              · obtain rfl := eq_of_mem_gsupp_of_pureEval? A hp hx
                dsimp only
                omega))
          (fun ρ => by
            have h1 := (h ρ).1
            dsimp only [costAtS]
            cases c.pureEval? ρ
            all_goals
              simp only [Nat.mul_add, Nat.mul_one]
              omega)
          le_rfl⟩
  | ite b c d Xc Xd X _ _ h ihc ihd =>
      obtain ⟨ihcS, ihcA⟩ := ihc hSimple.1 hO.2.1 hQ.1
      obtain ⟨ihdS, ihdA⟩ := ihd hSimple.2 hO.2.2 hQ.2
      have mkIte : ∀ {Fc Fd : Env _ → ℕ}, TGen c Fc → TGen d Fd →
          TGen (Comp.ite b c d)
            (fun ρ => B * b.cost + exprExtra E b ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) := by
        intro Fc Fd hC hD
        dsimp only [TGen] at hC hD
        change TotalGenOKCF P w enc A
          (codeIte (compileExpr w E b) (compileComp w E EC c) (compileComp w E EC d)
            (exprLen E b) (compLen E EC c) (compLen E EC d))
          (exprLen E b + 4 + (compLen E EC d + 2 + compLen E EC c))
          (max 2 (max (exprReq E b + 1) (max (compReq E EC c) (compReq E EC d))))
          _ (Comp.ite b c d) (max _ _)
        obtain ⟨hlB, tB, hbB, okB⟩ := hExpr b hO.1
        obtain ⟨hlC, tC, hbC, okC⟩ := hC
        obtain ⟨hlD, tD, hbD, okD⟩ := hD
        refine ⟨fun offs dst o => by
            simp [codeIte, hlB, hlC, hlD, iteHead_length]
            omega,
          fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
          fun ρ => by
            have := hbB ρ
            have := hbC ρ
            have := hbD ρ
            dsimp only
            split_ifs
            all_goals omega,
          fun p offs dst room o hr hblk ρ hb => ?_⟩
        simp only [codeIte, List.append_assoc] at hblk
        obtain ⟨hB', hblk⟩ := blockAt_split_local (o + exprLen E b) hblk (by rw [hlB])
        obtain ⟨hH, hblk⟩ := blockAt_split_local (o + (exprLen E b + 4)) hblk
          (by rw [iteHead_length, Nat.add_assoc])
        obtain ⟨hbr, hblk⟩ := blockAt_split1_local (o + (exprLen E b + 4) + 1) hblk rfl
        obtain ⟨hD', hblk⟩ :=
          blockAt_split_local (o + (exprLen E b + 4) + 1 + compLen E EC d) hblk (by rw [hlD])
        obtain ⟨hj, hC'⟩ :=
          blockAt_split1_local (o + (exprLen E b + 4) + compLen E EC d + 2) hblk (by omega)
        obtain ⟨gX, hgX⟩ := okB p offs (dst + 1) (room - 1) o (by omega) hB' ρ hb (spec := wireSpec I)
        obtain ⟨FC, hCAt, hCNN, hCRQ⟩ := okC p offs dst room _ (by omega) hC' ρ hb
        obtain ⟨FD, hDAt, hDNN, hDRQ⟩ := okD p offs dst room _ (by omega) hD' ρ hb
        exact ⟨iteModel dst o (exprLen E b) (compLen E EC c) (compLen E EC d) (b.eval ρ) gX FC FD,
          CompOKG_ite_of b c d offs dst room o (exprLen E b) (compLen E EC c) (compLen E EC d)
            tB tC tD (by omega) ρ hb hgX hH hbr hDAt hj hCAt,
          fun _ => by
            unfold iteModel
            cases b.eval ρ
            · exact none_notMem_sim_obind_pure_local (implWhere P) (hDNN _) (fun _ => by simp)
            · exact hCNN _,
          fun _ => by
            unfold iteModel
            cases b.eval ρ
            · exact rightQueriesWithin_sim_obind_pure_local (implWhere P) (hDRQ _) (le_max_right _ _)
            · exact rightQueriesWithin_mono (hCRQ _) (le_max_left _ _)⟩
      have hBnd : ∀ (ρ : Env _) (fC fD fM : ℕ), (if b.eval ρ then fC else fD) ≤ fM →
          B * b.cost + exprExtra E b ρ + (if b.eval ρ then B * fC + Xc ρ else B * fD + Xd ρ) + B ≤
            B * (b.cost + fM + 1) + X ρ := by
        intro ρ fC fD fM hle
        have h1 := h ρ
        have hM := Nat.mul_le_mul_left B hle
        split_ifs at h1 hM ⊢
        all_goals
          simp only [Nat.mul_add, Nat.mul_one]
          omega
      exact ⟨TotalGenOKCF.mono_local (mkIte ihcS ihdS)
          (fun ρ => hBnd ρ c.cost d.cost (max c.cost d.cost) (by
            split_ifs
            · exact le_max_left _ _
            · exact le_max_right _ _)) le_rfl,
        TotalGenOKCF.mono_local (mkIte ihcA ihdA)
          (fun ρ => hBnd ρ (costAtS c ρ) (costAtS d ρ) _ le_rfl) le_rfl⟩
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
      obtain ⟨ihnS, ihnA⟩ := ihn hSimple.1 hO.2.1 hQ.1
      obtain ⟨ihsS, ihsA⟩ := ihs hSimple.2 hO.2.2 hQ.2
      have mkOpt : ∀ {Fn Fs : Env _ → ℕ}, TGen n Fn → TGen s Fs →
          TGen (Comp.caseOpt e n s)
            (fun ρ => B * e.cost + exprExtra E e ρ +
              Option.elim (e.eval ρ) (Fn ρ) (fun v => Fs (.cons v ρ)) + B) := by
        intro Fn Fs hN hS
        dsimp only [TGen] at hN hS
        change TotalGenOKCF P w enc A
          (codeCaseOpt (compileExpr w E e) (compileComp w E EC n) (compileComp w E EC s)
            (exprLen E e) (compLen E EC n) (compLen E EC s))
          (exprLen E e + 4 + (compLen E EC n + 2 + (9 + compLen E EC s + 6)))
          (max 4 (max (exprReq E e + 1) (max (compReq E EC n) (compReq E EC s + 3))))
          _ (Comp.caseOpt e n s) (max _ _)
        obtain ⟨hlE, tE, hbE, okE⟩ := hExpr e hO.1
        obtain ⟨hlN, tN, hbN, okN⟩ := hN
        obtain ⟨hlS, tS, hbS, okS⟩ := hS
        refine ⟨fun offs dst o => by
            simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]
            omega,
          fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)),
          fun ρ => by
            have := hbE ρ
            dsimp only [caseOptArm]
            cases e.eval ρ with
            | none =>
              have := hbN ρ
              simp only [Option.elim]
              omega
            | some v =>
              have := hbS (.cons v ρ)
              simp only [Option.elim]
              omega,
          fun p offs dst room o hr hblk ρ hb => ?_⟩
        simp only [codeCaseOpt, List.append_assoc] at hblk
        obtain ⟨hE', hblk⟩ := blockAt_split_local (o + exprLen E e) hblk (by rw [hlE])
        obtain ⟨hH, hblk⟩ := blockAt_split_local (o + (exprLen E e + 4)) hblk
          (by rw [iteHead_length, Nat.add_assoc])
        obtain ⟨hbr, hblk⟩ := blockAt_split1_local (o + (exprLen E e + 4) + 1) hblk rfl
        obtain ⟨hN', hblk⟩ :=
          blockAt_split_local (o + (exprLen E e + 4) + 1 + compLen E EC n) hblk (by rw [hlN])
        obtain ⟨hj, hblk⟩ :=
          blockAt_split1_local (o + (exprLen E e + 4) + compLen E EC n + 2) hblk (by omega)
        obtain ⟨hpc, hblk⟩ := blockAt_split_local
          (o + (exprLen E e + 4) + compLen E EC n + 2 + 9) hblk (by rw [payloadCopy_length])
        obtain ⟨hS', hfin⟩ := blockAt_split_local
          (o + (exprLen E e + 4) + compLen E EC n + 2 + 9 + compLen E EC s) hblk (by rw [hlS])
        obtain ⟨gS, hgS⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hE' ρ hb (spec := wireSpec I)
        obtain ⟨FN, hNAt, hNNN, hNRQ⟩ := okN p offs dst room _ (by omega) hN' ρ hb
        choose FB hSAll using fun v =>
          okS p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hS' (.cons v ρ) hb
        exact ⟨caseOptModel dst o (exprLen E e) (compLen E EC n) (compLen E EC s)
            (e.eval ρ) gS FN FB,
          CompOKG_caseOpt_of e n s offs dst room o (exprLen E e) (compLen E EC n) (compLen E EC s)
            tE tN tS (by omega) ρ hb hgS hH hbr hNAt hj hpc (fun v => (hSAll v).1) hfin,
          fun _ => by
            unfold caseOptModel caseGenModel armBindModel
            cases e.eval ρ with
            | none => exact none_notMem_sim_obind_pure_local (implWhere P) (hNNN _) (fun _ => by simp)
            | some v =>
              exact none_notMem_sim_obind_pure_local (implWhere P) ((hSAll v).2.1 _) (fun _ => by simp),
          fun _ => by
            unfold caseOptModel caseGenModel armBindModel
            cases e.eval ρ with
            | none => exact rightQueriesWithin_sim_obind_pure_local (implWhere P) (hNRQ _) (le_max_left _ _)
            | some v =>
              exact rightQueriesWithin_sim_obind_pure_local (implWhere P) ((hSAll v).2.2 _)
                (le_max_right _ _)⟩
      have hBnd : ∀ (ρ : Env _) (fN : ℕ) (fS : _ → ℕ) (fM : ℕ),
          Option.elim (e.eval ρ) fN fS ≤ fM →
          B * e.cost + exprExtra E e ρ +
            Option.elim (e.eval ρ) (B * fN + Xn ρ) (fun v => B * fS v + Xs (.cons v ρ)) + B ≤
          B * (e.cost + fM + 1) + X ρ := by
        intro ρ fN fS fM hle
        have h1 := h ρ
        have hM := Nat.mul_le_mul_left B hle
        cases hEv : e.eval ρ
        all_goals
          simp only [hEv, Option.elim] at h1 hM ⊢
          simp only [Nat.mul_add, Nat.mul_one]
          omega
      exact ⟨TotalGenOKCF.mono_local (mkOpt ihnS ihsS)
          (fun ρ => hBnd ρ n.cost (fun _ => s.cost) (max n.cost s.cost) (by
            cases e.eval ρ with
            | none => exact le_max_left _ _
            | some _ => exact le_max_right _ _)) le_rfl,
        TotalGenOKCF.mono_local (mkOpt ihnA ihsA)
          (fun ρ => hBnd ρ (costAtS n ρ) (fun v => costAtS s (.cons v ρ)) _ (by
            cases e.eval ρ
            all_goals exact le_rfl)) le_rfl⟩
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
      obtain ⟨ihlS, ihlA⟩ := ihl hSimple.1 hO.2.1 hQ.1
      obtain ⟨ihrS, ihrA⟩ := ihr hSimple.2 hO.2.2 hQ.2
      have mkSum : ∀ {Fl Fr : Env _ → ℕ}, TGen l Fl → TGen r Fr →
          TGen (Comp.caseSum e l r)
            (fun ρ => B * e.cost + exprExtra E e ρ +
              Sum.elim (fun a => Fl (.cons a ρ)) (fun b => Fr (.cons b ρ)) (e.eval ρ) + B) := by
        intro Fl Fr hL hR
        dsimp only [TGen] at hL hR
        change TotalGenOKCF P w enc A
          (codeCaseSum (compileExpr w E e) (compileComp w E EC l) (compileComp w E EC r)
            (exprLen E e) (compLen E EC l) (compLen E EC r))
          (exprLen E e + 7 + ((9 + compLen E EC l + 6) + 2 + (9 + compLen E EC r + 6)))
          (max 4 (max (exprReq E e + 1) (max (compReq E EC l + 3) (compReq E EC r + 3))))
          _ (Comp.caseSum e l r) (max _ _)
        obtain ⟨hlE, tE, hbE, okE⟩ := hExpr e hO.1
        obtain ⟨hlL, tL, hbL, okL⟩ := hL
        obtain ⟨hlR, tR, hbR, okR⟩ := hR
        refine ⟨fun offs dst o => by
            simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]
            omega,
          fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)),
          fun ρ => by
            have := hbE ρ
            dsimp only [caseSumArm]
            cases e.eval ρ with
            | inl a =>
              have := hbL (.cons a ρ)
              simp only [Sum.elim_inl]
              omega
            | inr b =>
              have := hbR (.cons b ρ)
              simp only [Sum.elim_inr]
              omega,
          fun p offs dst room o hr hblk ρ hb => ?_⟩
        simp only [codeCaseSum, List.append_assoc] at hblk
        obtain ⟨hE', hblk⟩ := blockAt_split_local (o + exprLen E e) hblk (by rw [hlE])
        obtain ⟨hH, hblk⟩ := blockAt_split_local (o + (exprLen E e + 7)) hblk
          (by rw [sumHead_length, Nat.add_assoc])
        obtain ⟨hbr, hblk⟩ := blockAt_split1_local (o + (exprLen E e + 7) + 1) hblk rfl
        obtain ⟨hpcL, hblk⟩ := blockAt_split_local
          (o + (exprLen E e + 7) + 1 + 9) hblk (by rw [payloadCopy_length])
        obtain ⟨hL', hblk⟩ := blockAt_split_local
          (o + (exprLen E e + 7) + 1 + 9 + compLen E EC l) hblk (by rw [hlL])
        obtain ⟨hfinL, hblk⟩ := blockAt_split_local
          (o + (exprLen E e + 7) + 1 + (9 + compLen E EC l + 6)) hblk (by
            rw [copyFin_length]
            omega)
        obtain ⟨hj, hblk⟩ := blockAt_split1_local
          (o + (exprLen E e + 7) + (9 + compLen E EC l + 6) + 2) hblk (by omega)
        obtain ⟨hpcR, hblk⟩ := blockAt_split_local
          (o + (exprLen E e + 7) + (9 + compLen E EC l + 6) + 2 + 9) hblk
          (by rw [payloadCopy_length])
        obtain ⟨hR', hfinR⟩ := blockAt_split_local
          (o + (exprLen E e + 7) + (9 + compLen E EC l + 6) + 2 + 9 + compLen E EC r) hblk
          (by rw [hlR])
        obtain ⟨gS, hgS⟩ := okE p offs (dst + 1) (room - 1) o (by omega) hE' ρ hb (spec := wireSpec I)
        choose FL hLAll using fun a =>
          okL p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hL' (.cons a ρ) hb
        choose FR hRAll using fun b =>
          okR p ((dst + 2) :: offs) (dst + 3) (room - 3) _ (by omega) hR' (.cons b ρ) hb
        exact ⟨caseSumModel dst o (exprLen E e) (compLen E EC l) (compLen E EC r)
            (e.eval ρ) gS FL FR,
          CompOKG_caseSum_of e l r offs dst room o (exprLen E e) (compLen E EC l) (compLen E EC r)
            tE tL tR (by omega) ρ hb hgS hH hbr hpcL (fun a => (hLAll a).1) hfinL hj hpcR
            (fun b => (hRAll b).1) hfinR,
          fun _ => by
            unfold caseSumModel caseGenModel armBindModel
            cases e.eval ρ with
            | inl a =>
              exact none_notMem_sim_obind_pure_local (implWhere P)
                (none_notMem_sim_obind_pure_local (implWhere P) ((hLAll a).2.1 _) (fun _ => by simp))
                (fun _ => by simp)
            | inr b =>
              exact none_notMem_sim_obind_pure_local (implWhere P) ((hRAll b).2.1 _) (fun _ => by simp),
          fun _ => by
            unfold caseSumModel caseGenModel armBindModel
            cases e.eval ρ with
            | inl a =>
              exact rightQueriesWithin_sim_obind_pure_local (implWhere P)
                (rightQueriesWithin_sim_obind_pure_local (implWhere P) ((hLAll a).2.2 _) le_rfl)
                (le_max_left _ _)
            | inr b =>
              exact rightQueriesWithin_sim_obind_pure_local (implWhere P) ((hRAll b).2.2 _)
                (le_max_right _ _)⟩
      have hBnd : ∀ (ρ : Env _) (fL : _ → ℕ) (fR : _ → ℕ) (fM : ℕ),
          Sum.elim fL fR (e.eval ρ) ≤ fM →
          B * e.cost + exprExtra E e ρ +
            Sum.elim (fun a => B * fL a + Xl (.cons a ρ))
              (fun b => B * fR b + Xr (.cons b ρ)) (e.eval ρ) + B ≤
          B * (e.cost + fM + 1) + X ρ := by
        intro ρ fL fR fM hle
        have h1 := h ρ
        have hM := Nat.mul_le_mul_left B hle
        cases hEv : e.eval ρ
        all_goals
          simp only [hEv, Sum.elim_inl, Sum.elim_inr] at h1 hM ⊢
          simp only [Nat.mul_add, Nat.mul_one]
          omega
      exact ⟨TotalGenOKCF.mono_local (mkSum ihlS ihrS)
          (fun ρ => hBnd ρ (fun _ => l.cost) (fun _ => r.cost) (max l.cost r.cost) (by
            cases e.eval ρ with
            | inl _ => exact le_max_left _ _
            | inr _ => exact le_max_right _ _)) le_rfl,
        TotalGenOKCF.mono_local (mkSum ihlA ihrA)
          (fun ρ => hBnd ρ (fun a => costAtS l (.cons a ρ))
            (fun b => costAtS r (.cons b ρ)) _ (by
              cases e.eval ρ
              all_goals exact le_rfl)) le_rfl⟩
  | iter _ _ _ _ _ _ _ _ | findM _ _ _ _ _ _ _ | anyM _ _ _ _ _ _ _
  | mapM _ _ _ _ _ _ _ | consumeFirstM _ _ _ _ _ _ _ _ | foldM _ _ _ _ _ _ _ _ _ =>
      exact nomatch hSimple

end TotalCompileWithSamp

/-! ## §5. Exact Metrics, `costAtS ≤ 200` on `.roQuery`, Size, Cost, & Per-Kind Time Bounds -/

section MetricsAndBudgets

private theorem reSampC_costAtS_any {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (f : SampFn I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ),
      costAtS (reSampC f c) ρ = costAtS c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, ρ => by
      simp only [reSampC, costAtS, reSampC_costAtS_any f c ρ, pureEval?_reSampC_apply f c ρ,
        cost_reSampC f k]
      cases c.pureEval? ρ with
      | none => rfl
      | some x => simp only [reSampC_costAtS_any f k (.cons x ρ)]
  | _, _, .ite b c d, ρ => by
      simp only [reSampC, costAtS]
      cases b.eval ρ
      · simp [reSampC_costAtS_any f d ρ]
      · simp [reSampC_costAtS_any f c ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [reSampC, costAtS]
      cases e.eval ρ with
      | none => simp [reSampC_costAtS_any f n ρ]
      | some x => simp [reSampC_costAtS_any f s (.cons x ρ)]
  | _, _, .caseSum e l r, ρ => by
      simp only [reSampC, costAtS]
      cases e.eval ρ with
      | inl x => simp [reSampC_costAtS_any f l (.cons x ρ)]
      | inr y => simp [reSampC_costAtS_any f r (.cons y ρ)]
  | _, _, .iter _ _ body, _ | _, _, .findM _ _ body, _ | _, _, .anyM _ _ body, _
  | _, _, .mapM _ _ body, _ | _, _, .consumeFirstM _ _ body _, _ | _, _, .foldM _ _ _ body, _ => by
      simp only [reSampC, costAtS, Comp.cost, cost_reSampC f body]

private theorem liftC_preserves_of_untabled_any {S₀ : Sig} {O : Ops S₀}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (Emb : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t), CompOps (fun o => tbl o = none) c →
      (liftC I Emb tbl (noStbl I) c).cost = c.cost ∧
      (liftC I Emb tbl (noStbl I) c).size = c.size ∧
      compSize (liftC I Emb tbl (noStbl I) c) = compSize c ∧
      ∀ ρ, (liftC I Emb tbl (noStbl I) c).pureEval? ρ = c.pureEval? ρ ∧
        costAtS (liftC I Emb tbl (noStbl I) c) ρ = costAtS c ρ
  | _, _, .ret e, hp => by
      rw [liftC, liftE_eq_ret_of_exprOps Emb tbl (noStbl I) e hp]
      exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | _, _, .sample _ e, hp => by
      have hq := qFree_of_exprOps tbl e hp
      dsimp only [liftC, noStbl]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | _, _, .query _ e, hp => by
      simp only [liftC, qFree_of_exprOps tbl e hp, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  | _, _, .bind c k, hp => by
      obtain ⟨c1, s1, cs1, r1⟩ := liftC_preserves_of_untabled_any I Emb tbl c hp.1
      obtain ⟨c2, s2, cs2, r2⟩ := liftC_preserves_of_untabled_any I Emb tbl k hp.2
      refine ⟨by simp [liftC, Comp.cost, c1, c2], by simp [liftC, Comp.size, s1, s2],
        by simp [liftC, compSize, cs1, cs2], fun ρ => ?_⟩
      obtain ⟨pe1, ca1⟩ := r1 ρ
      simp only [liftC, Comp.pureEval?, costAtS, pe1, ca1, c2]
      cases c.pureEval? ρ with
      | none => exact ⟨rfl, rfl⟩
      | some x => exact ⟨(r2 (.cons x ρ)).1, by simp [(r2 (.cons x ρ)).2]⟩
  | _, _, .ite b c d, hp => by
      have hq := qFree_of_exprOps tbl b hp.1
      obtain ⟨c1, s1, cs1, r1⟩ := liftC_preserves_of_untabled_any I Emb tbl c hp.2.1
      obtain ⟨c2, s2, cs2, r2⟩ := liftC_preserves_of_untabled_any I Emb tbl d hp.2.2
      refine ⟨by simp [liftC, hq, Comp.cost, c1, c2], by simp [liftC, hq, Comp.size, s1, s2],
        by simp [liftC, hq, compSize, cs1, cs2], fun ρ => ?_⟩
      simp only [liftC, hq, ↓reduceIte, Comp.pureEval?, costAtS]
      cases b.eval ρ
      · exact ⟨(r2 ρ).1, by simp [(r2 ρ).2]⟩
      · exact ⟨(r1 ρ).1, by simp [(r1 ρ).2]⟩
  | _, _, .caseOpt e n s, hp => by
      have hq := qFree_of_exprOps tbl e hp.1
      obtain ⟨c1, s1, cs1, r1⟩ := liftC_preserves_of_untabled_any I Emb tbl n hp.2.1
      obtain ⟨c2, s2, cs2, r2⟩ := liftC_preserves_of_untabled_any I Emb tbl s hp.2.2
      refine ⟨by simp [liftC, hq, Comp.cost, c1, c2], by simp [liftC, hq, Comp.size, s1, s2],
        by simp [liftC, hq, compSize, cs1, cs2], fun ρ => ?_⟩
      simp only [liftC, hq, ↓reduceIte, Comp.pureEval?, costAtS]
      cases e.eval ρ with
      | none => exact ⟨(r1 ρ).1, by simp [(r1 ρ).2]⟩
      | some x => exact ⟨(r2 (.cons x ρ)).1, by simp [(r2 (.cons x ρ)).2]⟩
  | _, _, .caseSum e l r, hp => by
      have hq := qFree_of_exprOps tbl e hp.1
      obtain ⟨c1, s1, cs1, r1⟩ := liftC_preserves_of_untabled_any I Emb tbl l hp.2.1
      obtain ⟨c2, s2, cs2, r2⟩ := liftC_preserves_of_untabled_any I Emb tbl r hp.2.2
      refine ⟨by simp [liftC, hq, Comp.cost, c1, c2], by simp [liftC, hq, Comp.size, s1, s2],
        by simp [liftC, hq, compSize, cs1, cs2], fun ρ => ?_⟩
      simp only [liftC, hq, ↓reduceIte, Comp.pureEval?, costAtS]
      cases e.eval ρ with
      | inl x => exact ⟨(r1 (.cons x ρ)).1, by simp [(r1 (.cons x ρ)).2]⟩
      | inr y => exact ⟨(r2 (.cons y ρ)).1, by simp [(r2 (.cons y ρ)).2]⟩
  | _, _, .iter _ e body, hp | _, _, .findM _ e body, hp | _, _, .anyM _ e body, hp
  | _, _, .mapM _ e body, hp => by
      have hq := qFree_of_exprOps tbl e hp.1
      obtain ⟨c1, s1, cs1, _⟩ := liftC_preserves_of_untabled_any I Emb tbl body hp.2
      exact ⟨by simp [liftC, hq, Comp.cost, c1], by simp [liftC, hq, Comp.size, s1],
        by simp [liftC, hq, compSize, cs1],
        fun _ => ⟨by simp [liftC, hq, Comp.pureEval?], by simp [liftC, hq, costAtS, Comp.cost, c1]⟩⟩
  | _, _, .consumeFirstM _ l p mk, hp => by
      have hq : (qFree tbl l && qFree tbl mk) = true := by
        simp [qFree_of_exprOps tbl l hp.1, qFree_of_exprOps tbl mk hp.2.2]
      obtain ⟨c1, s1, cs1, _⟩ := liftC_preserves_of_untabled_any I Emb tbl p hp.2.1
      exact ⟨by simp [liftC, hq, Comp.cost, c1], by simp [liftC, hq, Comp.size, s1],
        by simp [liftC, hq, compSize, cs1],
        fun _ => ⟨by simp [liftC, hq, Comp.pureEval?], by simp [liftC, hq, costAtS, Comp.cost, c1]⟩⟩
  | _, _, .foldM _ l z f, hp => by
      have hq : (qFree tbl l && qFree tbl z) = true := by
        simp [qFree_of_exprOps tbl l hp.1, qFree_of_exprOps tbl z hp.2.1]
      obtain ⟨c1, s1, cs1, _⟩ := liftC_preserves_of_untabled_any I Emb tbl f hp.2.2
      exact ⟨by simp [liftC, hq, Comp.cost, c1], by simp [liftC, hq, Comp.size, s1],
        by simp [liftC, hq, compSize, cs1],
        fun _ => ⟨by simp [liftC, hq, Comp.pureEval?], by simp [liftC, hq, costAtS, Comp.cost, c1]⟩⟩

private theorem exprUnInl_exprSize_local {S₀ : Sig} {O₁ O₂ : Ops S₀} {Γ : List (Ty S₀)}
    {t : Ty S₀} (e : Expr (Ops.sum O₁ O₂) Γ t) (he : ExprOps IsInlOp e) :
    exprSize (exprUnInl e he) = exprSize e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    cases o with
    | inl _ => exact congrArg (1 + ·) (ih he.2)
    | inr _ => exact nomatch he.1
  | _ =>
    dsimp only [exprUnInl, exprSize]
    dsimp only [ExprOps] at he
    simp_all

private theorem compUnInl_compSize_local {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp (Ops.sum O₁ O₂) I Γ t)
    (hc : CompOps IsInlOp c) : compSize (compUnInl c hc) = compSize c := by
  induction c with
  | bind _ _ ih1 ih2 =>
    dsimp only [compUnInl, compSize]
    rw [ih1 hc.1, ih2 hc.2]
  | _ =>
    dsimp only [compUnInl, compSize]
    dsimp only [CompOps] at hc
    simp_all [exprUnInl_exprSize_local]

/-- Exact preservation of phase `.cost`, `.size`, `compSize`, and `costAtS` under `pureAdapterRedOf`
even when `R_orig` contains `.sample` nodes. -/
theorem pureAdapterRedOf_metrics_any (S : Setup) (ℓ : ℕ)
    (MP₀ : CryptoVerification.E2E.RAM.ModelPrimArgs ℓ X25519Pt) (w : ℕ) (hw0 : 0 < w)
    (R_orig : CostedReduction (atomicAdapterOps ℓ MP₀.sp.decT MP₀.sp.encT)
      (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt) .unit .unit .bool .bool)
    (hOp : RedOps IsInlOp R_orig) :
    let P_sat := withAdapterCodecSat w (pureAdapterRedOf S ℓ MP₀ w hw0 R_orig)
    P_sat.init.cost = R_orig.init.cost ∧ P_sat.handle.cost = R_orig.handle.cost ∧
    P_sat.finish.cost = R_orig.finish.cost ∧ P_sat.size = R_orig.size ∧
    compSize P_sat.init = compSize R_orig.init ∧ compSize P_sat.handle = compSize R_orig.handle ∧
    compSize P_sat.finish = compSize R_orig.finish ∧ ∀ ρ, costAtS P_sat.handle ρ = costAtS R_orig.handle ρ := by
  intro P_sat
  obtain ⟨opI, opH, opF⟩ := hOp
  let I_r := e2eBhAdapterIfaceR S ℓ X25519Pt w hw0
  let Emb := modelE ℓ X25519Pt (BhG S ℓ)
  let Tbl := modelAdapterTbl (BhG S ℓ) MP₀
  have hPhase : ∀ {Γ t} (c : Comp _ (e2eBhAdapterIface S ℓ X25519Pt) Γ t) (hc : CompOps IsInlOp c)
      (hInl),
      let c' := compUnInl (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r))
        (adapterRest ℓ X25519Pt (BhG S ℓ))
        (liftC I_r Emb Tbl (noStbl I_r) (reSampC (atomicSampFn ℓ X25519Pt w hw0) c))) hInl
      c'.cost = c.cost ∧ c'.size = c.size ∧ compSize c' = compSize c ∧
        ∀ ρ, costAtS c' ρ = costAtS c ρ := by
    intro Γ t c hc hInl
    let fS : SampFn (e2eBhAdapterIface S ℓ X25519Pt) := atomicSampFn ℓ X25519Pt w hw0
    let c1 := reSampC fS c
    let c2 := liftC I_r Emb Tbl (noStbl I_r) c1
    have hRe := compOps_mono (fun _ h => modelAdapterTbl_eq_none_of_isInl (S := S) h) _
      ((compOps_reSampC fS IsInlOp c).2 hc)
    obtain ⟨lc, ls, lcs, lra⟩ := liftC_preserves_of_untabled_any I_r Emb Tbl c1 hRe
    obtain ⟨ic, is, _, ica⟩ :=
      inlR_metrics (withOpQ I_r Emb Tbl (noStbl I_r)) (adapterRest ℓ X25519Pt (BhG S ℓ)) c2
    have ics : compSize (Comp.inlR (withOpQ I_r Emb Tbl (noStbl I_r))
        (adapterRest ℓ X25519Pt (BhG S ℓ)) c2) = compSize c2 :=
      (astCompM_compSizeSpec _ _).symm.trans
        ((astCompM_inlR _ _ (compSizeSpec _) c2).trans (astCompM_compSizeSpec _ c2))
    have rcs : compSize c1 = compSize c :=
      (astCompM_compSizeSpec _ c1).symm.trans
        ((astCompM_reSampC (compSizeSpec _) fS c).trans (astCompM_compSizeSpec _ c))
    exact ⟨(compUnInl_cost _ hInl).trans (ic.trans (lc.trans (cost_reSampC fS c))),
      (compUnInl_size _ hInl).trans (is.trans (ls.trans (size_reSampC fS c))),
      (compUnInl_compSize_local _ hInl).trans (ics.trans (lcs.trans rcs)),
      fun ρ => (compUnInl_costAtS _ hInl ρ).trans
        ((ica ρ).trans ((lra ρ).2.trans (reSampC_costAtS_any fS c ρ)))⟩
  obtain ⟨cI, sI, csI, _⟩ := hPhase R_orig.init opI _
  obtain ⟨cH, sH, csH, caH⟩ := hPhase R_orig.handle opH _
  obtain ⟨cF, sF, csF, _⟩ := hPhase R_orig.finish opF _
  exact ⟨cI, cH, cF, by
    change P_sat.init.size + P_sat.handle.size + P_sat.finish.size =
      R_orig.init.size + R_orig.handle.size + R_orig.finish.size
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) sI sH) sF, csI, csH, csF, caH⟩

/-- Exact preservation of phase `.cost`, `.size`, and `compSize` from `cliAdapterHop1KeygenProg`
all the way to `cliAdapterHop1KeygenPureSat`. -/
theorem cliAdapterHop1KeygenPureSat_exact_metrics (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w) :
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    P_sat.init.cost = R_prog.init.cost ∧ P_sat.handle.cost = R_prog.handle.cost ∧
    P_sat.finish.cost = R_prog.finish.cost ∧ P_sat.size = R_prog.size ∧
    compSize P_sat.init = compSize R_prog.init ∧ compSize P_sat.handle = compSize R_prog.handle ∧
    compSize P_sat.finish = compSize R_prog.finish := by
  intro P_sat R_prog
  let H := adapterOpsHom ℓ x25519DecT x25519EncT
  let HI := adapterIfaceHom S ℓ X25519Pt
  obtain ⟨cI, cH, cF, szEq, csI, csH, csF, _⟩ := pureAdapterRedOf_metrics_any S ℓ (adapterBaseMP ℓ)
    w hw0 (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart)
  have hMapCS : ∀ {Γ t} (c : Comp _ _ Γ t), compSize (mapComp H HI c) = compSize c := fun c =>
    (astCompM_compSizeSpec _ _).symm.trans
      ((astCompM_mapComp H HI (compSizeSpec _) c).trans (astCompM_compSizeSpec _ _))
  have hAtH := cliAdapterHop1KeygenAtomic_handle_eq_local S ℓ b qStart
  have szAt : (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT).size = R_prog.size := by
    change _ + _ + _ = R_prog.init.size + R_prog.handle.size + R_prog.finish.size
    rw [hAtH]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (mapComp_size H HI R_prog.init) (mapComp_size H HI R_prog.handle))
      (mapComp_size H HI R_prog.finish)
  exact ⟨cI.trans (mapComp_cost H HI R_prog.init),
    cH.trans ((congrArg Comp.cost hAtH).trans (mapComp_cost H HI R_prog.handle)),
    cF.trans (mapComp_cost H HI R_prog.finish), szEq.trans szAt,
    csI.trans (hMapCS R_prog.init),
    csH.trans ((congrArg compSize hAtH).trans (hMapCS R_prog.handle)),
    csF.trans (hMapCS R_prog.finish)⟩

/-- Input-specialized `costAtS ≤ 200` on `cliAdapterHop1KeygenPureSat.handle` for `.roQuery`. -/
theorem cliAdapterHop1KeygenPureSat_costAtS_roQuery_le (S : Setup) (ℓ : ℕ) (b : QueryBudget)
    (qStart w : ℕ) (hw0 : 0 < w)
    (s : (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).σ.denote) (sec : SignalPqxdh.Bytes) :
    costAtS (cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0).handle
      (.cons s (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ 200 := by
  obtain ⟨_, _, _, _, _, _, _, hCostAtS⟩ := pureAdapterRedOf_metrics_any S ℓ (adapterBaseMP ℓ)
    w hw0 (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT)
    (redOps_isInl_cliAdapterHop1KeygenAtomic S ℓ b qStart)
  let s₀ : (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort
      (cliAdapterKeygenStateTy S ℓ)).denote := s
  obtain ⟨s_e2e, hs_e2e⟩ :=
    toAtomicVal_surjective ℓ X25519Pt (cliAdapterKeygenStateTy S ℓ) s₀
  let q_e2e := (e2eAdapterCodec S ℓ bhCtlUnStart).qenc (.inl (.inl (.roQuery sec)))
  let ρ₀ : Env [mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort
        (cliAdapterKeygenStateTy S ℓ),
      mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ X25519Pt) ιSort
        (e2eAdapterCodec S ℓ bhCtlUnStart).Q] :=
    .cons s₀ (.cons ((e2eBhAdapterCodecSat S ℓ X25519Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)
  have hMapEq : costAtS (mapComp (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt)
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle) ρ₀ =
      costAtS (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
        (.cons s_e2e (.cons q_e2e .nil)) := by
    rw [show ρ₀ = mapEnv (adapterOpsHom ℓ x25519DecT x25519EncT).fSort
        (adapterOpsHom ℓ x25519DecT x25519EncT).toDen (.cons s_e2e (.cons q_e2e .nil)) from
      congrArg₂ Env.cons hs_e2e.symm
        (congrArg (Env.cons · .nil) (qenc_sat_eq_toAtomicVal S ℓ w (.inl (.inl (.roQuery sec)))))]
    exact mapComp_costAtS (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) _ _
  have hE2E : costAtS (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle
      (.cons s_e2e (.cons q_e2e .nil)) ≤ 200 := by
    dsimp only [q_e2e, cliAdapterHop1KeygenProg, cliAdapterHop1KeygenHandle,
      cliAdapterKiOrCtlArmHop1Keygen, isRoQueryExpr, cliQuery,
      Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface, e2eAdapterIface,
      e2eAdapterCodec, keyIndQenc, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Var.vz, Var.vs]
    simp only [costAtS, Comp.pureEval?, Comp.cost, Expr.cost, Expr.eval, Env.get, ↓reduceIte]
    norm_num
  exact ((hCostAtS ρ₀).trans
    ((congrArg (fun c => costAtS c ρ₀) (cliAdapterHop1KeygenAtomic_handle_eq_local S ℓ b qStart)).trans
      hMapEq)).trans_le hE2E

private theorem bits_le_of_lt_pow {k n : ℕ} (h : n < 2 ^ k) : bits n ≤ k + 1 := by
  unfold bits
  by_cases h0 : n = 0
  · subst h0
    simp
  · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) h0).2 h
    omega

private theorem bits_M_bounds {S : Setup} (hS : SetupFits32 S) (b : QueryBudget) :
    bits (M_id_on S b) ≤ 33 ∧ bits (M_spk_on S b) ≤ 65 ∧
    bits (M_opk_on S b) ≤ 97 ∧ bits (M_send_on S b) ≤ 66 := by
  obtain ⟨hId, hRecv, hOpk, _, hSOpk, hSNo⟩ := hS
  have hSpkTot : S.N_spk_tot ≤ 2 ^ 64 := le_trans (Nat.mul_le_mul hId hRecv) (by norm_num)
  have hOpkTot : S.N_opk_tot ≤ 2 ^ 96 := le_trans (Nat.mul_le_mul hSpkTot hOpk) (by norm_num)
  have hSendTot : S.N_send_tot ≤ 2 ^ 65 := by
    unfold Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
    rw [← Nat.mul_add]
    exact le_trans (Nat.mul_le_mul hId (Nat.add_le_add hSOpk hSNo)) (by norm_num)
  have hbp : ∀ k, bits (2 ^ k) = k + 1 := fun k => by rw [bits, Nat.log_pow (by decide : 1 < 2)]
  exact ⟨(bits_mono (le_trans (Nat.min_le_right _ _) hId)).trans (by rw [hbp]),
    (bits_mono (le_trans (Nat.min_le_right _ _) hSpkTot)).trans (by rw [hbp]),
    (bits_mono (le_trans (Nat.min_le_right _ _) hOpkTot)).trans (by rw [hbp]),
    (bits_mono (le_trans (Nat.min_le_right _ _) hSendTot)).trans (by rw [hbp])⟩

private theorem bits_stdinCapBytes_eq : bits stdinCapBytes = 21 := by
  unfold stdinCapBytes bits
  rw [show (1 <<< 20 : ℕ) = 2 ^ 20 by norm_num, Nat.log_pow (by decide : 1 < 2)]

/-- AST size bound `≤ 50,000` (actual `≈ 4,660`) for `cliAdapterHop1KeygenProg`. -/
theorem cliAdapterHop1KeygenProg_size_le_50000 {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart : ℕ} (hq192 : qStart < 2 ^ 192) :
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).size ≤ 50000 := by
  obtain ⟨hbId, hbSpk, hbOpk, hbSend⟩ := bits_M_bounds hS b
  have hbq : bits qStart ≤ 193 := bits_le_of_lt_pow hq192
  have hBCap : bits stdinCapBytes = 21 := bits_stdinCapBytes_eq
  have hbIdL : Nat.log 2 (M_id_on S b) + 1 ≤ 33 := hbId
  have hbSpkL : Nat.log 2 (M_spk_on S b) + 1 ≤ 65 := hbSpk
  have hbOpkL : Nat.log 2 (M_opk_on S b) + 1 ≤ 97 := hbOpk
  have hbSendL : Nat.log 2 (M_send_on S b) + 1 ≤ 66 := hbSend
  have hbqL : Nat.log 2 qStart + 1 ≤ 193 := hbq
  have hBCapL : Nat.log 2 stdinCapBytes + 1 = 21 := hBCap
  have hRen := @astExprM_rename _ _ _ _
    (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ)
    (dslSizeSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT) _)
  have hCr : astCompM (dslSizeSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT) _)
      (adapterCrArm S ℓ BHDRCtlQuery.startDR (bhCtlUnStart (S := S))
        x25519DecT x25519EncT (drvMirrorKeygenTy S ℓ)) = 46 :=
    (comp_size_eq_astM _).symm.trans (adapterCrArm_size S ℓ BHDRCtlQuery.startDR
      (bhCtlUnStart (S := S)) x25519DecT x25519EncT (drvMirrorKeygenTy S ℓ))
  change (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.size +
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.size +
    (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.size ≤ 50000
  rw [comp_size_eq_astM, comp_size_eq_astM, comp_size_eq_astM]
  auto_ast

private theorem compOps_and_local {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {P Q : O.Op → Prop} {Γ : List (Ty S₀)} {t : Ty S₀} {c : Comp O I Γ t}
    (h1 : CompOps P c) (h2 : CompOps Q c) : CompOps (fun o => P o ∧ Q o) c := by
  have hE : ∀ {Γ' t'} {e : Expr O Γ' t'},
      ExprOps P e → ExprOps Q e → ExprOps (fun o => P o ∧ Q o) e := fun {Γ' t' e} h1 h2 => by
    induction e
    all_goals simp_all [ExprOps]
  induction c with
  | bind _ _ ih1 ih2 => exact ⟨ih1 h1.1 h2.1, ih2 h1.2 h2.2⟩
  | _ => simp_all [CompOps]

/-- Static op-restriction + AST bounds for `cliAdapterHop1KeygenPureSat`. -/
theorem cliAdapterHop1KeygenPureSat_static_bounds {S : Setup} (hS : SetupFits32 S) (ℓ : ℕ)
    (b : QueryBudget) {qStart w : ℕ} (hw0 : 0 < w) (hq192 : qStart < 2 ^ 192) :
    let P_sat := cliAdapterHop1KeygenPureSat S ℓ b qStart w hw0
    RedOps (hop1PureOpOK ℓ) P_sat ∧ compNodes P_sat.init + compNodes P_sat.handle + compNodes P_sat.finish ≤
      100000 ∧ P_sat.size ≤ 50000 := by
  intro P_sat
  obtain ⟨_, _, _, hSzEq, _, _, _⟩ := cliAdapterHop1KeygenPureSat_exact_metrics S ℓ b qStart w hw0
  have hSz50k : P_sat.size ≤ 50000 :=
    hSzEq.trans_le (cliAdapterHop1KeygenProg_size_le_50000 hS ℓ b hq192)
  have hNo : RedOps (Sum.elim (fun o : AtomicPureOp => o ≠ .spqrStateSplit) (fun _ => False))
      (cliAdapterHop1KeygenAtomic S ℓ b qStart x25519DecT x25519EncT) := by
    refine redOps_mapCostedReduction_local (adapterOpsHom ℓ x25519DecT x25519EncT)
      (adapterIfaceHom S ℓ X25519Pt) (adapterCodecHom S ℓ X25519Pt) (fun o ho => ?_)
      (redOps_isLeft_cliAdapterHop1KeygenProg S ℓ b qStart)
    rcases o with p | _
    · cases p
      all_goals
        first
        | exact False.elim ho
        | exact fun h => nomatch h
    · exact nomatch ho
  have hLiftNoSpqr :
      ∀ R_orig : CostedReduction (atomicAdapterOps ℓ x25519DecT x25519EncT)
        (e2eBhAdapterIface S ℓ X25519Pt) (BhCliG S ℓ) (e2eBhAdapterCodec S ℓ X25519Pt)
        .unit .unit .bool .bool,
        RedOps (Sum.elim (fun o : AtomicPureOp => o ≠ .spqrStateSplit) (fun _ => False)) R_orig →
        RedOps (fun o : AtomicPureOp => o ≠ .spqrStateSplit)
          (withAdapterCodecSat w (pureAdapterRedOf S ℓ (adapterBaseMP ℓ) w hw0 R_orig)) := by
    intro R_orig hOrig
    let R₀ := reSampR (I := e2eBhAdapterIface S ℓ X25519Pt) (atomicSampFn ℓ X25519Pt w hw0) R_orig
    exact redOps_redUnInl _ (redOps_isInl_liftRestAdapter S ℓ (adapterBaseMP ℓ) w hw0 R₀)
      (redOps_inlRed _ _ _ (redOps_liftRed
        (tblPostOps_of_opFree fun o _ he => by
          rcases o with _ | o₂
          · simp [modelAdapterTbl, adapterTbl, OpQTbl.sum, OpQTbl.none'] at he
          · cases o₂
            all_goals cases he
            all_goals rfl) R₀
        ⟨CompOps.mono (fun _ h => Or.inr h) _ ((compOps_reSampC _ _ R_orig.init).2 hOrig.1),
         CompOps.mono (fun _ h => Or.inr h) _ ((compOps_reSampC _ _ R_orig.handle).2 hOrig.2.1),
         CompOps.mono (fun _ h => Or.inr h) _ ((compOps_reSampC _ _ R_orig.finish).2 hOrig.2.2)⟩))
  have hNoSpqrPure : RedOps (fun o : AtomicPureOp => o ≠ .spqrStateSplit) P_sat :=
    hLiftNoSpqr _ hNo
  have hClose : ∀ (R : CostedReduction (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0)
      (BhCliG S ℓ) (e2eBhAdapterCodecSat S ℓ X25519Pt w) .unit .unit .bool .bool),
      RedOps (fun o : AtomicPureOp => o ≠ .spqrStateSplit) R → R.size ≤ 50000 →
      RedOps (hop1PureOpOK ℓ) R ∧
        compNodes R.init + compNodes R.handle + compNodes R.finish ≤ 100000 ∧ R.size ≤ 50000 := by
    intro R hNoSpqrR hSzR
    have hOpSz : RedOps (fun o => (atomicPureOps ℓ X25519Pt).opSize o ≤ compOpSizeCap) R :=
      redOps_opSize_le R
        (hSzR.trans (by
          unfold compOpSizeCap reductionSizeBudget
          norm_num))
    have hNodes : ∀ {Γ t}
        (c : Comp (atomicPureOps ℓ X25519Pt) (adapterCompileIfaceR S ℓ w hw0) Γ t),
        compNodes c ≤ 2 * c.size := fun c =>
      (compNodes_le c).trans
        ((compSize_le_two_dslCompSize c).trans (Nat.mul_le_mul_left 2 (dslCompSize_le_size c)))
    have nI := hNodes R.init
    have nH := hNodes R.handle
    have nF := hNodes R.finish
    have hSum : R.init.size + R.handle.size + R.finish.size = R.size := rfl
    exact ⟨⟨compOps_and_local hNoSpqrR.1 hOpSz.1, compOps_and_local hNoSpqrR.2.1 hOpSz.2.1,
      compOps_and_local hNoSpqrR.2.2 hOpSz.2.2⟩, by omega, hSzR⟩
  exact hClose P_sat hNoSpqrPure hSz50k

private theorem cliAdapterSmDispatchKeygen_cost_le_local (S : Setup) (ℓ : ℕ) :
    (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT).cost ≤ 60000 + 8 * ℓ := by
  have hBCap : bits stdinCapBytes = 21 := bits_stdinCapBytes_eq
  have hBCapL : Nat.log 2 stdinCapBytes + 1 = 21 := hBCap
  have hOpSM :
      (dslCostSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ)).cOp
        (.inl .wrapWhisperWire) ≤ 88 + ℓ ∧
      (dslCostSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ)).cOp
        (.inl .wrapPreKeyWire) ≤ 88 + ℓ := by
    dsimp only [dslCostSpec, e2eAdapterOps, Ops.sum, Sum.elim, e2ePureOps, E2EPureOp.cost]
    exact ⟨by omega, by omega⟩
  obtain ⟨hOpW, hOpP⟩ := hOpSM
  have hqSM :
      (dslCostSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ)).cQuery .tr ≤
        18 + ℓ ∧
      (dslCostSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ)).cQuery .ch ≤
        18 + ℓ ∧
      (dslCostSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ)).cQuery .dl ≤
        18 + ℓ ∧
      (dslCostSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
        (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ)).cQuery .ij ≤
        18 + ℓ := by
    dsimp only [dslCostSpec, Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface,
      e2eAdapterIface]
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨hqTr, hqCh, hqDl, hqIj⟩ := hqSM
  have hRen := @astExprW_rename _ _ _ _
    (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ)
    (dslCostSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT) _)
  have hCr := adapterCrArm_cost S ℓ BHDRCtlQuery.startDR
    (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart (S := S))
    x25519DecT x25519EncT (drvMirrorKeygenTy S ℓ)
  have hTr : (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT).cost ≤ 2500 + 8 * ℓ := by
    rw [comp_cost_eq_astW]
    auto_ast
  have hCh : (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT).cost ≤ 2500 + 8 * ℓ := by
    rw [comp_cost_eq_astW]
    auto_ast
  have hDl : (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT).cost ≤ 2500 + 8 * ℓ := by
    rw [comp_cost_eq_astW]
    auto_ast
  have hIj : (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT).cost ≤ 2500 + 8 * ℓ := by
    rw [comp_cost_eq_astW]
    auto_ast
  dsimp only [cliAdapterSmDispatchKeygen, Comp.cost, Expr.cost, Expr.v0]
  generalize (cliAdapterTrArmKeygen S ℓ x25519DecT x25519EncT).cost = cTr at hTr ⊢
  generalize (cliAdapterChArmKeygen S ℓ x25519DecT x25519EncT).cost = cCh at hCh ⊢
  generalize (cliAdapterDlArmKeygen S ℓ x25519DecT x25519EncT).cost = cDl at hDl ⊢
  generalize (cliAdapterIjArmKeygen S ℓ x25519DecT x25519EncT).cost = cIj at hIj ⊢
  generalize (adapterCrArm S ℓ BHDRCtlQuery.startDR
    (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.bhCtlUnStart (S := S))
    x25519DecT x25519EncT (drvMirrorKeygenTy S ℓ)).cost = cCr at hCr ⊢
  clear * - hTr hCh hDl hIj hCr
  omega

private theorem cliAdapterKiOrCtlArmHop1Keygen_cost_le_local (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) :
    (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT).cost ≤
      4000 + 64 * M_send_on S b + 3300 * M_spk_on S b + 112 * M_id_on S b + 160 * M_opk_on S b +
        Nat.log 2 (M_id_on S b) + Nat.log 2 (M_spk_on S b) + Nat.log 2 (M_opk_on S b) +
        2 * Nat.log 2 (M_send_on S b) := by
  let sp := dslCostSpec (O := e2eAdapterOps ℓ x25519DecT x25519EncT)
    (Computational.Proofs.E2E.Dsl.CliAdapterCostedDefs.e2eBhAdapterIface S ℓ)
  have hRen := @astExprW_rename _ _ _ _ _ sp
  have hQDown : ∀ {Γ} (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S)),
      astExprW sp (translateKeyIndQDownExpr kq) ≤ astExprW sp kq + 400 := by
    intro Γ kq
    auto_ast
  have hRUp : ∀ {Γ} (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT),
      astExprW sp (translateKeyIndRUpExpr kr) ≤ astExprW sp kr + 1200 := by
    intro Γ kr
    auto_ast
  have hStep : ∀ {Γ} (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
      (kq : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (keyIndQT S))
      (kr : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ keyIndRT),
      astExprW sp (stepBaseMirrorKeygenNonInitExpr S b drv kq kr) ≤
        astExprW sp drv + astExprW sp kq + astExprW sp kr +
        (100 + Nat.log 2 (M_spk_on S b) + Nat.log 2 (M_opk_on S b) +
          Nat.log 2 (M_send_on S b)) := by
    intro Γ drv kq kr
    auto_ast
  have hGuard : ∀ {Γ} (drv : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (drvMirrorKeygenTy S ℓ))
      (sid : Expr (e2eAdapterOps ℓ x25519DecT x25519EncT) Γ (sidT S)),
      astExprW sp (guardPromoteKeygenExpr S b drv sid) ≤
        astExprW sp drv + astExprW sp sid +
        (64 * M_send_on S b + 3300 * M_spk_on S b + 112 * M_id_on S b + 160 * M_opk_on S b +
          400) := by
    intro Γ drv sid
    auto_ast
  rw [comp_cost_eq_astW]
  auto_ast

/-- Unconditional `handle.cost ≤ 2 ^ 6 * P_inner` bound matching `bhAdapterCostBudgetByKind`. -/
theorem cliAdapterHop1KeygenHandle_cost_le_P_on (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) :
    (cliAdapterHop1KeygenHandle S ℓ b qStart x25519DecT x25519EncT).cost ≤
      2 ^ 6 * (2 * M_id_on S b + 56 * M_spk_on S b + 3 * M_opk_on S b + 2 * M_send_on S b +
        2 * Nat.log 2 S.N_id + 8 * Nat.log 2 S.N_spk_tot + 2 * Nat.log 2 S.N_opk_tot + 2 * Nat.log 2 S.N_send_tot +
          4 * qStart + 4 * ℓ + 2 ^ 12) := by
  have hbId : Nat.log 2 (M_id_on S b) ≤ Nat.log 2 S.N_id :=
    Nat.log_mono_right (Nat.min_le_right (M_on b) S.N_id)
  have hbSpk : Nat.log 2 (M_spk_on S b) ≤ Nat.log 2 S.N_spk_tot :=
    Nat.log_mono_right (Nat.min_le_right (M_on b) S.N_spk_tot)
  have hbOpk : Nat.log 2 (M_opk_on S b) ≤ Nat.log 2 S.N_opk_tot :=
    Nat.log_mono_right (Nat.min_le_right (M_on b) S.N_opk_tot)
  have hbSend : Nat.log 2 (M_send_on S b) ≤ Nat.log 2 S.N_send_tot :=
    Nat.log_mono_right (Nat.min_le_right (M_on b) S.N_send_tot)
  have hbq : Nat.log 2 qStart ≤ qStart := by
    by_cases h0 : qStart = 0
    · subst h0
      decide
    · have := Nat.log_lt_self 2 h0
      omega
  have hSm := cliAdapterSmDispatchKeygen_cost_le_local S ℓ
  have hKiCtl := cliAdapterKiOrCtlArmHop1Keygen_cost_le_local S ℓ b
  dsimp only [cliAdapterHop1KeygenHandle, Comp.cost, Expr.cost, adapterNoneSmRespExpr,
    Expr.v0, Expr.v1, bits]
  generalize (cliAdapterSmDispatchKeygen S ℓ x25519DecT x25519EncT).cost = cSm at hSm ⊢
  generalize (cliAdapterKiOrCtlArmHop1Keygen S ℓ b x25519DecT x25519EncT).cost = cKi at hKiCtl ⊢
  omega

private theorem split_cost_arith_local {ic fc hc c0 c1 qTot P_inner U_inner : ℕ}
    (hif : ic + fc ≤ 2 ^ 6 * P_inner) (hhc : hc ≤ 2 ^ 6 * P_inner) (hPpos : 2 ^ 12 ≤ P_inner)
    (hPU : P_inner ≤ U_inner) (hc0 : c0 ≤ qTot) (hc1 : c1 ≤ qTot) :
    (ic + fc) + c0 * hc + c1 * 200 ≤ 2 ^ 6 * (c0 + 1) * P_inner + 2 ^ 12 * c1 ∧
    (ic + fc) + c0 * hc + c1 * 200 ≤ 2 * (2 ^ 6 * (qTot + 1) * U_inner) := by
  refine ⟨Nat.add_le_add ((Nat.add_le_add hif (Nat.mul_le_mul_left c0 hhc)).trans
      (le_of_eq (by ring))) (by omega), ?_⟩
  have h200 : 200 ≤ 2 ^ 6 * P_inner := by omega
  refine le_trans ((Nat.add_le_add (Nat.add_le_add hif (Nat.mul_le_mul hc0 hhc))
      (Nat.mul_le_mul hc1 h200)).trans ?_)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hPU))
  exact (Nat.add_le_add_right (Nat.add_le_add_right
    (by omega : 2 ^ 6 * P_inner ≤ 2 * (2 ^ 6 * P_inner)) _) _).trans (le_of_eq (by ring))

/-- **Simultaneous uniform + split per-kind cost bound (`≤ 2 * cliAdapterStepCostMin`)** for
`cliAdapterHop1KeygenProg`. -/
theorem hop1Keygen_split_cost_le_two_stepCostMin (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart qDR : ℕ) :
    let R_prog := cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT
    let counts := bhKindCounts b qStart qDR
    (R_prog.init.cost + R_prog.finish.cost) + counts 0 * R_prog.handle.cost + counts 1 * 200 ≤
      2 * cliAdapterStepCostMin S ℓ b qStart qDR := by
  let mOn := min b.q_on b.q_total
  let P_inner := 2 * min mOn S.N_id + 56 * min mOn S.N_spk_tot + 3 * min mOn S.N_opk_tot +
    2 * min mOn S.N_send_tot + 2 * Nat.log 2 S.N_id + 8 * Nat.log 2 S.N_spk_tot +
    2 * Nat.log 2 S.N_opk_tot + 2 * Nat.log 2 S.N_send_tot + 4 * qStart + 4 * ℓ + 2 ^ 12
  let U_inner := 2 * min b.q_total S.N_id + 56 * min b.q_total S.N_spk_tot +
    3 * min b.q_total S.N_opk_tot + 2 * min b.q_total S.N_send_tot + 2 * Nat.log 2 S.N_id +
    8 * Nat.log 2 S.N_spk_tot + 2 * Nat.log 2 S.N_opk_tot + 2 * Nat.log 2 S.N_send_tot +
    4 * qStart + 4 * ℓ + 2 ^ 12
  have hPU : P_inner ≤ U_inner := by
    have hm : mOn ≤ b.q_total := Nat.min_le_right _ _
    have h1 := Nat.mul_le_mul_left 2 (min_le_min_right S.N_id hm)
    have h2 := Nat.mul_le_mul_left 56 (min_le_min_right S.N_spk_tot hm)
    have h3 := Nat.mul_le_mul_left 3 (min_le_min_right S.N_opk_tot hm)
    have h4 := Nat.mul_le_mul_left 2 (min_le_min_right S.N_send_tot hm)
    dsimp only [P_inner, U_inner]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) _) _) _) _) _) _) _
  have hc0Eq : bhKindCounts b qStart qDR 0 = mOn + qStart + qDR := by simp [bhKindCounts, mOn]
  have hc1Eq : bhKindCounts b qStart qDR 1 = min b.q_ro b.q_total := by simp [bhKindCounts]
  have hc0 : mOn + qStart + qDR ≤ b.q_total + qStart + qDR := by
    dsimp only [mOn]
    omega
  have hc1 : min b.q_ro b.q_total ≤ b.q_total + qStart + qDR := by omega
  have hIF28 : (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost +
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost ≤ 24 + 4 := by
    dsimp only [cliAdapterHop1KeygenProg, Comp.cost, Expr.cost]
    omega
  have hInitFin : (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost +
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost ≤ 2 ^ 6 * P_inner :=
    hIF28.trans ((by norm_num : 24 + 4 ≤ 2 ^ 6 * 2 ^ 12).trans
      (Nat.mul_le_mul_left (2 ^ 6) (Nat.le_add_left (2 ^ 12) _)))
  have hHandleLe : (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost ≤
      2 ^ 6 * P_inner :=
    cliAdapterHop1KeygenHandle_cost_le_P_on S ℓ b qStart
  obtain ⟨hLeByKind0, hLeTwoUnif0⟩ :=
    split_cost_arith_local hInitFin hHandleLe (Nat.le_add_left _ _) hPU hc0 hc1
  show (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost +
      (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost +
      bhKindCounts b qStart qDR 0 *
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).handle.cost +
      bhKindCounts b qStart qDR 1 * 200 ≤ 2 * cliAdapterStepCostMin S ℓ b qStart qDR
  rw [hc0Eq, hc1Eq]
  unfold cliAdapterStepCostMin
  rcases Nat.le_total (bhAdapterCostBudget S b qStart qDR ℓ)
      (bhAdapterCostBudgetByKind S b qStart qDR ℓ) with hle | hle
  · rw [Nat.min_eq_left hle]
    exact hLeTwoUnif0
  · rw [Nat.min_eq_right hle]
    exact le_trans hLeByKind0 (Nat.le_mul_of_pos_left _ (by norm_num))

private theorem stepMax_time_arith_local {k16 k65 tI tF icfc hc hc1 c0 c1 c_exec k840 k140 k1024 k0 qn kio : ℕ}
    (hk : 2 * k16 ≤ k65) (hCost2 : icfc + c0 * hc + c1 * hc1 ≤ 2 * c_exec)
    (hFix : tI + tF ≤ k16 * icfc + (qn + k0))
    (hio : (qn + k0) + c0 * (k840 + kio) + c1 * (k140 + kio) ≤ k1024 * qn + k0) :
    tI + (c0 * ((k16 * hc + k840) + kio) + c1 * ((k16 * hc1 + k140) + kio)) + tF ≤
      k65 * c_exec + k1024 * qn + k0 := by
  have hCost16 : k16 * (icfc + c0 * hc + c1 * hc1) ≤ k65 * c_exec :=
    le_trans (Nat.mul_le_mul_left k16 hCost2)
      (le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right c_exec hk))
  have e0 : c0 * ((k16 * hc + k840) + kio) = k16 * (c0 * hc) + c0 * (k840 + kio) := by ring
  have e1 : c1 * ((k16 * hc1 + k140) + kio) = k16 * (c1 * hc1) + c1 * (k140 + kio) := by ring
  have eSum : k16 * icfc + k16 * (c0 * hc) + k16 * (c1 * hc1) =
      k16 * (icfc + c0 * hc + c1 * hc1) := by
    ring
  rw [e0, e1]
  omega

private theorem stepFuel_two_le_local {a b1 w nIO : ℕ} (P : OracleRAMTransducer) (S : Setup) (ℓ : ℕ)
    (gq : (BhCliGA S ℓ).Domain)
    (hioGq : runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w nIO) :
    stepFuel w (withKindFuels P [a, b1]).tStep (withKindFuels P [a, b1]).tStepK
      (adapterWire S ℓ).game gq ≤
      (![a + ramKindIO w nIO, b1 + ramKindIO w nIO] : Fin 2 → ℕ) (bhQueryKind gq) := by
  dsimp only [withKindFuels]
  rw [stepFuel_cons]
  have hmin : min P.tStep ([a, b1].getD ((adapterWire S ℓ).game.kind gq) P.tStep +
        runnerIOK * (((adapterWire S ℓ).game.encQ gq).length / w + 1)) ≤
      [a, b1].getD ((adapterWire S ℓ).game.kind gq) P.tStep +
        runnerIOK * (((adapterWire S ℓ).game.encQ gq).length / w + 1) := min_le_right _ _
  have hKindEq : (adapterWire S ℓ).game.kind gq = (bhQueryKind gq).val := rfl
  have hEncEq : (adapterWire S ℓ).game.encQ gq = BitCodec.encode gq := rfl
  rw [hKindEq, hEncEq] at hmin ⊢
  rcases Fin.exists_fin_two.mp ⟨bhQueryKind gq, rfl⟩ with hki | hki
  · rw [hki] at hmin ⊢
    exact le_trans hmin (Nat.add_le_add_left hioGq a)
  · rw [hki] at hmin ⊢
    exact le_trans hmin (Nat.add_le_add_left hioGq b1)

/-- **Unconditional per-kind step-time, `stepFuel`, and query-sum closure** for
`cliAdapterHop1KeygenProg`. -/
theorem hop1Keygen_stepMax_and_time_bounds (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart qDR w n : ℕ) (hw64 : 64 ≤ w) (P : OracleRAMTransducer)
    (hFix : P.tInit + P.tFin ≤ 16384 * ((cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).init.cost +
        (cliAdapterHop1KeygenProg S ℓ b qStart x25519DecT x25519EncT).finish.cost) +
      (((b.q_total + qStart + qDR + 1) * (sessionIOBound ℓ qep n + 1)) + 1024)) :
    let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + qDR
    let c_exec := cliAdapterStepCostMin S ℓ b qStart qDR
    let counts := bhKindCounts b qStart qDR
    let ks := [hop1KeygenKFuel0 S ℓ b qStart nIO, hop1KFuel1 nIO]
    let R := withKindFuels P ks
    let stepMax := hop1KeygenStepMax w S ℓ b qStart nIO
    R.tInit + (∑ k : Fin 2, counts k * stepMax k) + R.tFin ≤ ramTime c_exec qTot nIO ∧
    (0 + (∑ k : Fin 2, counts k * 1) + 0 ≤ 2 * qTot + c_exec) ∧
    (∀ gq : (BhCliGA S ℓ).Domain, (BitCodec.encode gq).length ≤ n →
      stepFuel w R.tStep R.tStepK (adapterWire S ℓ).game gq ≤ stepMax (bhQueryKind gq)) := by
  intro nIO qTot c_exec counts ks R stepMax
  have hnIO512 : 512 ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    omega
  have hc0 : counts 0 ≤ qTot := by
    dsimp [counts, bhKindCounts, qTot]
    omega
  have hc1 : counts 1 ≤ qTot := by
    dsimp [counts, bhKindCounts, qTot]
    omega
  have hCost2 := hop1Keygen_split_cost_le_two_stepCostMin S ℓ b qStart qDR
  refine ⟨?_, by
      rw [Fin.sum_univ_two]
      refine le_trans ?_ (Nat.le_add_right (2 * qTot) c_exec)
      clear * - hc0 hc1
      omega,
    fun gq hlen => ?_⟩
  · have hVec2 : ∀ x y : ℕ,
        (∑ k : Fin 2, counts k * (![x, y] : Fin 2 → ℕ) k) = counts 0 * x + counts 1 * y := by
      intro x y
      rw [Fin.sum_univ_two]
      rfl
    have hVec : (∑ k : Fin 2, counts k * stepMax k) =
        counts 0 * (hop1KeygenKFuel0 S ℓ b qStart nIO + ramKindIO w nIO) +
          counts 1 * (hop1KFuel1 nIO + ramKindIO w nIO) :=
      hVec2 _ _
    have htI : R.tInit = P.tInit := rfl
    have htF : R.tFin = P.tFin := rfl
    rw [hVec, htI, htF]
    have hio := hio_of_scaled w nIO qTot counts hw64 hnIO512 hc0 hc1
      (XF := (qTot + 1) * (nIO + 1) + 1024) (Xa := 600 * (nIO + 1)) (Xb := 380 * (nIO + 1))
      (kF := 1) (kF0 := 1024) (kA := 600) (kB := 380) (by simp) le_rfl le_rfl (by norm_num) le_rfl
    have eRam : ramTime c_exec qTot nIO =
        65536 * c_exec + 1024 * ((qTot + 1) * (nIO + 1)) + 1024 := by
      simp only [ramTime, ramTimeK, ramQueryIOK, ramTime0]
    rw [eRam]
    dsimp only [hop1KeygenKFuel0, hop1KFuel1]
    exact stepMax_time_arith_local (by norm_num : 2 * 16384 ≤ 65536) hCost2 hFix hio
  · have hnLe : (BitCodec.encode gq).length ≤ nIO :=
      hlen.trans (by
        dsimp only [nIO]
        unfold sessionIOBound sessionGameAnsBound
        omega)
    have hioGq : runnerIOK * ((BitCodec.encode gq).length / w + 1) ≤ ramKindIO w nIO :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right hnLe) 1)
    exact stepFuel_two_le_local P S ℓ gq hioGq

end MetricsAndBudgets

/-! ## §6. Shared Width, Codec, & Wire-Length Helpers (for `Hop1PureReach` / `Hop1PureWireStep`) -/

section SharedHop1Helpers

theorem encode_bytes_length (bs : Bytes) : (BitCodec.encode bs).length = 9 * bs.length + 1 := by
  rw [encode_eq_fl, List.length_append, fl_length, List.length_singleton]

private theorem lt_two_pow_natToBits_len_local : ∀ m : ℕ, m < 2 ^ (natToBits m).length :=
    fun m => by
  induction m using Nat.strongRecOn with
  | ind m ih => cases m with
    | zero => simp [natToBits]
    | succ l =>
        have ih0 := ih ((l + 1) / 2) (Nat.div_lt_self (Nat.succ_pos l) (by decide))
        unfold natToBits
        simp only [List.length_cons, Nat.pow_succ]
        omega

theorem encode_nat_len_formula (k : ℕ) : (BitCodec.encode k).length = 2 * (_root_.MainSecurity.natToBits k).length +
    2 := by
  have hRaw : ∀ bs : List Bool, (encodeRawBits bs).length = 2 * bs.length + 2 := fun bs => by
    induction bs with
    | nil => rfl
    | cons _ _ ih =>
      simp only [encodeRawBits, List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons] at ih ⊢
      omega
  exact hRaw (natToBits k)

theorem bits_lt_256_of_lt_two_pow_192 {k : ℕ} (hk : k < 2 ^ 192) : bits k / 256 = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    simp [bits]
  · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hk0).2 hk
    unfold bits
    omega

private theorem three_mul_nat_io_le_encode_local (k : ℕ) :
    3 * (bits k / 256 + 1) ≤ (BitCodec.encode k).length + 1 := by
  have hb : bits k ≤ (natToBits k).length + 1 := by
    by_cases hk0 : k = 0
    · subst hk0
      simp [bits, natToBits]
    · have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hk0).2 (lt_two_pow_natToBits_len_local k)
      unfold bits
      omega
  have he := encode_nat_len_formula k
  generalize (natToBits k).length = L at hb he
  omega

private theorem mks_io_three_mul_le_local :
    ∀ mks : List MessageKeyGenerator, 1 ≤ (BitCodec.encode mks).length ∧
      3 * (mks.map fun mk => (mk.seed.length + 31) / 32 + 2).sum ≤ (BitCodec.encode mks).length
  | [] => by simp [encode_list_nil]
  | mk :: mks => by
      obtain ⟨_, ih⟩ := mks_io_three_mul_le_local mks
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton,
        encode_messageKey_eq, List.length_append, List.length_append, fl_length,
        List.length_singleton]
      have hctr : (BitCodec.encode mk.counter).length = 32 := rfl
      rw [hctr]
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem encode_opt_len_pos_local {α : Type} [BitCodec α] (o : Option α) :
    1 ≤ (BitCodec.encode o).length := by
  cases o with
  | none => exact Nat.le_refl 1
  | some _ => exact Nat.succ_le_succ (Nat.zero_le _)

private theorem rcs_io_and_count_le_local :
    ∀ rcs : List ReceiverChain, 258 * rcs.length ≤ (BitCodec.encode rcs).length ∧
      3 * (rcs.map fun rc =>
          8 + (rc.messageKeys.map fun mk => (mk.seed.length + 31) / 32 + 2).sum).sum ≤
        (BitCodec.encode rcs).length
  | [] => by simp [encode_list_nil]
  | rc :: rcs => by
      obtain ⟨ihC, ihS⟩ := rcs_io_and_count_le_local rcs
      obtain ⟨hmk1, hmk3⟩ := mks_io_three_mul_le_local rc.messageKeys
      have hck1 := encode_opt_len_pos_local rc.chainKey
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton,
        encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega

private theorem ces_io_three_mul_le_local :
    ∀ ces : List ℕ, 3 * (ces.map fun e => bits e / 256 + 1).sum ≤ (BitCodec.encode ces).length
  | [] => by simp [encode_list_nil]
  | e :: ces => by
      have ih := ces_io_three_mul_le_local ces
      have he := three_mul_nat_io_le_encode_local e
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton]
      simp only [List.map_cons, List.sum_cons]
      omega

theorem ghostStIo_three_mul_le (g : GhostState Bytes) : 3 * ghostStIo g ≤ (BitCodec.encode g).length + 60 := by
  have hrcs := (rcs_io_and_count_le_local g.session.receiverChains).2
  have hces := ces_io_three_mul_le_local g.chainEpochs
  have hep := three_mul_nat_io_le_encode_local g.epoch
  have hloc' : (BitCodec.encode g.session.localIdentity).length = 256 :=
    encode_pk_len g.session.localIdentity.publicKey
  have henc := congrArg List.length (encode_ghostState_eq g)
  simp only [List.length_append, List.length_singleton, fl_length, hloc'] at henc
  unfold ghostStIo
  omega

private theorem encode_zip_srks_ces_le_local :
    ∀ (rcs : List ReceiverChain) (ces : List ℕ),
      (BitCodec.encode ((rcs.map (·.senderRatchetKey)).zip ces)).length ≤
        (BitCodec.encode rcs).length + (BitCodec.encode ces).length
  | [], _ => by
      simp only [List.map_nil, List.zip_nil_left, encode_list_nil, List.length_singleton]
      have : 1 ≤ (BitCodec.encode ([] : List ReceiverChain)).length := by simp [encode_list_nil]
      omega
  | _, [] => by
      simp only [List.zip_nil_right, encode_list_nil, List.length_singleton]
      have : 1 ≤ (BitCodec.encode ([] : List ℕ)).length := by simp [encode_list_nil]
      omega
  | rc :: rcs, e :: ces => by
      have ih := encode_zip_srks_ces_le_local rcs ces
      have hck1 := encode_opt_len_pos_local rc.chainKey
      have hmk1 := (mks_io_three_mul_le_local rc.messageKeys).1
      simp only [List.map_cons, List.zip_cons_cons]
      rw [encode_list_cons, List.length_append, List.length_append, List.length_singleton,
        show (BitCodec.encode (rc.senderRatchetKey, e)).length = 256 + (BitCodec.encode e).length by
          change (BitCodec.encode rc.senderRatchetKey ++ BitCodec.encode e).length = _
          rw [List.length_append, encode_pk_len],
        encode_list_cons (x := rc), encode_list_cons (x := e)]
      simp only [List.length_append, List.length_singleton]
      rw [encode_receiverChain_eq, List.length_append, List.length_append, encode_pk_len]
      omega

theorem encode_e2eEncodeSessionRecord_length_le {ℓ : ℕ} {Pt : Type}
    (inp : ((_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote × (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt :=
      Pt)).denote ×
      (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote × (_root_.ReductionDsl.hdrT (ℓ := ℓ) (Pt :=
        Pt)).denote) × GhostState Bytes) :
    (BitCodec.encode (e2eEncodeSessionRecord inp)).length ≤ (BitCodec.encode inp.2).length + 6912002 := by
  rcases inp with ⟨⟨regIdA, regIdB, bobRemoteRegId, hdr⟩, g⟩
  let bs := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)
  have hp_len : (BitCodec.encode bs.party).length = 1 := by
    cases bs.party
    all_goals rfl
  have hby_take : bs.bytes.length ≤ 32 * 24000 := List.length_take_le _ _
  have hzip := encode_zip_srks_ces_le_local g.session.receiverChains g.chainEpochs
  have hgh := congrArg List.length (encode_ghostState_eq g)
  simp only [List.length_append] at hgh
  have hbs_enc : (BitCodec.encode bs).length = (BitCodec.encode bs.party).length +
      ((BitCodec.encode bs.bytes).length + ((BitCodec.encode bs.epochs.epoch).length +
        (BitCodec.encode bs.epochs.chains).length)) := by
    change (BitCodec.encode bs.party ++ (BitCodec.encode bs.bytes ++
      (BitCodec.encode bs.epochs.epoch ++ BitCodec.encode bs.epochs.chains))).length = _
    simp only [List.length_append]
  change (BitCodec.encode bs).length ≤ (BitCodec.encode g).length + 6912002
  rw [hbs_enc, hp_len, encode_bytes_length bs.bytes]
  change _ + (_ + ((BitCodec.encode g.epoch).length +
    (BitCodec.encode ((g.session.receiverChains.map (·.senderRatchetKey)).zip g.chainEpochs)).length)) ≤ _
  omega

theorem binStIo_e2eEncodeSessionRecord_three_mul_le {ℓ : ℕ} {Pt : Type}
    (inp : ((_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote × (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt :=
      Pt)).denote ×
      (_root_.ReductionDsl.U32 (ℓ := ℓ) (Pt := Pt)).denote × (_root_.ReductionDsl.hdrT (ℓ := ℓ) (Pt :=
        Pt)).denote) × GhostState Bytes) :
    3 * binStIo (e2eEncodeSessionRecord inp) ≤ (BitCodec.encode inp.2).length + 72030 := by
  rcases inp with ⟨⟨regIdA, regIdB, bobRemoteRegId, hdr⟩, g⟩
  have hzip : ∀ (rcs : List ReceiverChain) (ces : List ℕ),
      (((rcs.map (·.senderRatchetKey)).zip ces).map fun p => 3 + bits p.2 / 256).sum ≤
        3 * rcs.length + (ces.map fun e => bits e / 256 + 1).sum := by
    intro rcs
    induction rcs with
    | nil =>
      intro _
      simp
    | cons _ rcs ih =>
      intro ces
      cases ces with
      | nil => simp
      | cons _ ces =>
        have := ih ces
        simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, List.length_cons]
        omega
  let bs := e2eEncodeSessionRecord ((regIdA, (regIdB, (bobRemoteRegId, hdr))), g)
  have hby_take : bs.bytes.length ≤ 32 * 24000 := List.length_take_le _ _
  have hz := hzip g.session.receiverChains g.chainEpochs
  have hrcs := (rcs_io_and_count_le_local g.session.receiverChains).1
  have hces := ces_io_three_mul_le_local g.chainEpochs
  have hep := three_mul_nat_io_le_encode_local g.epoch
  have hgh := congrArg List.length (encode_ghostState_eq g)
  simp only [List.length_append] at hgh
  change 3 * binStIo bs ≤ (BitCodec.encode g).length + 72030
  unfold binStIo
  change 3 * (4 + ((bs.bytes.length + 31) / 32 + 1) +
    (((g.session.receiverChains.map (·.senderRatchetKey)).zip g.chainEpochs).map
      fun p => 3 + bits p.2 / 256).sum +
    (bits g.epoch / 256 + 1)) ≤ _
  omega

theorem hop1WidthCore_bounds {w ℓ qep n bq qStart qDR : ℕ}
    (hwWin : RAMWordWindow w) (hWC : Hop1WidthCore w ℓ qep n bq qStart qDR) :
    let nIO := sessionIOBound ℓ qep n
    qStart ≤ 2 ^ (w - 2) ∧ Fits w nIO ∧ bq + qStart + qDR + 1 < 2 ^ w ∧
    n ≤ nIO ∧ 2 ^ 28 ≤ nIO ∧ nIO < 2 ^ (w - 20) ∧
    (∀ io, io ≤ 2 * nIO + 2 ^ 28 → Fits w (opFitsK * w * (io + 1))) ∧ (∀ L,
      L ≤ 2 * nIO + 2 ^ 28 → Fits w (9 * L + 1)) := by
  intro nIO
  obtain ⟨hqSub2, hqTotFit, hnIO_sub20⟩ := hWC
  have hpow20 : 2 ^ w = 1048576 * 2 ^ (w - 20) := by
    have := hwWin.1
    conv_lhs =>
      rw [show w = 20 + (w - 20) by omega, Nat.pow_add, show (2 : ℕ) ^ 20 = 1048576 by norm_num]
  have hn_le_nIO : n ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound
    omega
  have h28_le_nIO : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    generalize (2 : ℕ) ^ 28 = P28
    generalize (2 : ℕ) ^ 23 = P23
    omega
  have hFitOf : ∀ k, k ≤ 9216 * (nIO + 1) → Fits w k := fun k hk => by
    show k < 2 ^ w
    generalize 2 ^ (w - 20) = P at hpow20 hnIO_sub20
    omega
  refine ⟨hqSub2, hFitOf nIO (by omega), hqTotFit, hn_le_nIO, h28_le_nIO, hnIO_sub20, ?_, ?_⟩
  · intro io hio
    refine hFitOf _ ((Nat.mul_le_mul
      (by
        have := hwWin.2
        unfold opFitsK
        omega : opFitsK * w ≤ 3072)
      (by
        generalize (2 : ℕ) ^ 28 = P28 at h28_le_nIO hio
        omega : io + 1 ≤ 3 * (nIO + 1))).trans (by omega))
  · intro L hL
    refine hFitOf _ ?_
    generalize (2 : ℕ) ^ 28 = P28 at h28_le_nIO hL
    omega

theorem hdr_io_le_of_bounded {ℓ : ℕ} {h : (CryptoVerification.E2E.Costed.hdrT (ℓ := ℓ)).denote}
    (hh : HdrBytesBounded 15000 h) : (CryptoVerification.E2E.Costed.hdrT (ℓ := ℓ)).io h ≤ 1500 := by
  obtain ⟨h1, h2, h3⟩ := hh
  have hopk : (Ty.opt PU32).io h.2.2.2.1 ≤ 2 := by
    cases h.2.2.2.1 with
    | none => exact Nat.le_succ 1
    | some _ => exact Nat.le_refl 2
  dsimp only [hdrT, Ty.io, e2eSig, E2ESort.io] at hopk ⊢
  omega

private theorem encode_bundle_len_local (b : PreKeyBundleInput) :
    (BitCodec.encode b).length = (BitCodec.encode b.ikB).length + (BitCodec.encode b.spkId).length +
      (BitCodec.encode b.spkB).length + (BitCodec.encode b.spkSig).length +
      (BitCodec.encode b.opkB?).length + (BitCodec.encode b.pqspkId).length +
      (BitCodec.encode b.pqspkB).length + (BitCodec.encode b.pqspkSig).length := by
  change (BitCodec.encode b.ikB ++ BitCodec.encode b.spkId ++ BitCodec.encode b.spkB ++
    BitCodec.encode b.spkSig ++ BitCodec.encode b.opkB? ++ BitCodec.encode b.pqspkId ++
    BitCodec.encode b.pqspkB ++ BitCodec.encode b.pqspkSig).length = _
  simp only [List.length_append]

private theorem bundleBytesBounded_of_encode_le_local {ℓ K : ℕ}
    (b : PreKeyBundleInput) (hLen : (BitCodec.encode b).length ≤ 9 * K + 1) :
    BundleBytesBounded K (bundleV (ℓ := ℓ) b) := by
  have henc := encode_bundle_len_local b
  simp only [bytes_encode_length] at henc
  dsimp only [BundleBytesBounded, bundleV]
  refine ⟨by omega, by omega, by omega, fun p hp => ?_, by omega, by omega⟩
  rw [show b.opkB? = some p from hp] at henc
  have hopk_len : (BitCodec.encode (some p)).length = 1 + 32 + (9 * p.2.length + 1) := by
    change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length = _
    simp only [List.length_cons, List.length_append]
    have hp1 : (BitCodec.encode p.1).length = 32 := rfl
    have hp2 : (BitCodec.encode p.2).length = 9 * p.2.length + 1 := bytes_encode_length p.2
    omega
  rw [hopk_len] at henc
  omega

theorem qenc_clampSatGq_props {S : Setup} {ℓ w n : ℕ}
    (hwWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hnFit : Fits w n) (hnSub20 : n ≤ 2 ^ (w - 20))
    (gq : (BhCliGA S ℓ).Domain) (hlen : (BitCodec.encode gq).length ≤ n) :
    ValFitsW w (e2eEnc ℓ) (e2eAdapterCodec S ℓ bhCtlUnStart).Q
      ((e2eAdapterCodec S ℓ bhCtlUnStart).qenc (clampSatGq w gq)) ∧
    (∀ q_ki, gq = .inl (.inl q_ki) →
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki = .inr (.inr (.inr (.inr (.inl (u, (i,
        bnd)))))) → BundleBytesBounded (2 ^ (w - 20)) bnd) ∧
      (∀ u i bnd, CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) q_ki = .inr (.inr (.inr (.inr (.inr (.inl (u,
        (i, bnd))))))) → BundleBytesBounded (2 ^ (w - 20)) bnd)) ∧
    (∀ idx sq, gq = .inr ⟨idx, sq⟩ →
      (∀ b c, CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = .inr (.inr (.inl (b, c))) → 9 * c.length + 8 ≤ n) ∧
      (∀ b c, CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq = .inr (.inr (.inr (.inl (b,
        c)))) → 9 * c.length + 7 ≤ n)) := by
  have f64 : ∀ {k}, k < 2 ^ 64 → Fits w k := fun hk =>
    lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hwWin.1)
  have f32 : Fits w 32 := f64 (by norm_num)
  have f512 : Fits w 512 := f64 (by norm_num)
  have fPlain : Fits w (8 * ℓ) := f64 (by
    have : 8 * 10 ^ 6 < 2 ^ 64 := by norm_num
    omega)
  have hFinFit : ∀ {m : ℕ} (k : Fin m), (BitCodec.encode k).length ≤ n →
      ValFitsW w (e2eEnc ℓ) (FinT m) k := fun _ hk => lt_of_le_of_lt hk hnFit
  have fpb : ∀ {k : ℕ+} {pb : SignalPqxdh.Bytes}, (BitCodec.encode pb).length ≤ n →
      ValFitsW w (e2eEnc ℓ) (PB k) pb := fun hpb => lt_of_le_of_lt hpb hnFit
  have hApp : ∀ {l₁ l₂ : List Bool}, (l₁ ++ l₂).length ≤ n → l₁.length ≤ n ∧ l₂.length ≤ n := by
    intro l₁ l₂ h
    rw [List.length_append] at h
    exact ⟨by omega, by omega⟩
  have hSidFit : ∀ (sid : SessionId S), (BitCodec.encode sid).length ≤ n →
      ValFitsW w (e2eEnc ℓ) (sidT S) (sidV (ℓ := ℓ) sid) := by
    intro sid hsid
    cases sid with
    | sendOPK u i | sendNoOPK u i =>
        exact ⟨hFinFit u (hApp (hApp hsid).1).2, hFinFit i (hApp hsid).2⟩
    | recvOPK k j o | recvNoOPK k j o =>
        exact ⟨hFinFit k (hApp (hApp (hApp hsid).1).1).2,
          hFinFit j (hApp (hApp hsid).1).2, hFinFit o (hApp hsid).2⟩
  have hBndFit : ∀ (b0 : PreKeyBundleInput), (BitCodec.encode b0).length ≤ n →
      ValFitsW w (e2eEnc ℓ) bundleT (bundleV (ℓ := ℓ) b0) := by
    intro b0 hb0
    have henc := encode_bundle_len_local b0
    dsimp only [bundleT, bundleV, ValFitsW]
    refine ⟨fpb (by omega), f32, fpb (by omega), fpb (by omega), ?_, f32,
      fpb (by omega), fpb (by omega)⟩
    cases hop : b0.opkB? with
    | none => trivial
    | some p =>
        rw [hop] at henc
        have hop_len : (BitCodec.encode (some p)).length =
            1 + (BitCodec.encode p.1).length + (BitCodec.encode p.2).length := by
          change (true :: (BitCodec.encode p.1 ++ BitCodec.encode p.2)).length = _
          simp only [List.length_cons, List.length_append]
          omega
        exact ⟨f32, fpb (by omega)⟩
  have hHdrFit : ∀ (h0 : HandshakeHdr), (BitCodec.encode h0).length ≤ n →
      ValFitsW w (e2eEnc ℓ) hdrT (hdrV (ℓ := ℓ) h0) := by
    intro h0 hh0
    have henc : (BitCodec.encode h0).length = (BitCodec.encode h0.ikAPk).length +
        (BitCodec.encode h0.ekAPk).length + (BitCodec.encode h0.spkId).length +
        (BitCodec.encode h0.opkId?).length + (BitCodec.encode h0.pqspkId).length +
        (BitCodec.encode h0.kemCt).length := by
      change (BitCodec.encode h0.ikAPk ++ BitCodec.encode h0.ekAPk ++ BitCodec.encode h0.spkId ++
        BitCodec.encode h0.opkId? ++ BitCodec.encode h0.pqspkId ++
        BitCodec.encode h0.kemCt).length = _
      simp only [List.length_append]
    dsimp only [hdrT, hdrV, ValFitsW]
    refine ⟨fpb (by omega), fpb (by omega), f32, ?_, f32, fpb (by omega)⟩
    cases h0.opkId? with
    | none => trivial
    | some _ => exact f32
  rcases gq with (q_ki | cq) | ⟨idx, sq⟩
  · have hq_len : (BitCodec.encode q_ki).length ≤ n := by
      change (false :: false :: BitCodec.encode q_ki).length ≤ n at hlen
      simp only [List.length_cons] at hlen
      omega
    have hBndOf : ∀ (b0 : PreKeyBundleInput), (BitCodec.encode b0).length ≤ n →
        BundleBytesBounded (2 ^ (w - 20)) (bundleV (ℓ := ℓ) b0) := fun b0 hb0 =>
      bundleBytesBounded_of_encode_le_local (ℓ := ℓ) b0 (by
        generalize 2 ^ (w - 20) = P at hnSub20
        omega)
    refine ⟨?_, ?_, fun _ _ h => nomatch h⟩
    · cases q_ki with
      | initPrin u | corruptIK u => exact hFinFit u (hApp hq_len).2
      | genSPK u j | revealSpkSk u j =>
          exact ⟨hFinFit u (hApp (hApp hq_len).1).2, hFinFit j (hApp hq_len).2⟩
      | genOPK u j o =>
          exact ⟨hFinFit u (hApp (hApp (hApp hq_len).1).1).2,
            hFinFit j (hApp (hApp hq_len).1).2, hFinFit o (hApp hq_len).2⟩
      | initiateOPK u i b0 | initiateNoOPK u i b0 =>
          exact ⟨hFinFit u (hApp (hApp (hApp hq_len).1).1).2,
            hFinFit i (hApp (hApp hq_len).1).2, hBndFit b0 (hApp hq_len).2⟩
      | acceptOPK k j o h0 | acceptNoOPK k j o h0 =>
          exact ⟨hFinFit k (hApp (hApp (hApp (hApp hq_len).1).1).1).2,
            hFinFit j (hApp (hApp (hApp hq_len).1).1).2,
            hFinFit o (hApp (hApp hq_len).1).2, hHdrFit h0 (hApp hq_len).2⟩
      | testSession sid | revealSessionKey sid => exact hSidFit sid (hApp hq_len).2
      | roQuery sec | registerKey sec => exact fpb (hApp hq_len).2
      | revealDhSecrets => trivial
    · intro q_ki' hEq
      cases hEq
      cases q_ki with
      | initiateOPK _ _ b0 =>
        refine ⟨fun _ _ _ hk => ?_, fun _ _ _ hk => nomatch hk⟩
        simp only [keyIndQenc, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hk
        exact hk.2.2 ▸ hBndOf b0 (hApp hq_len).2
      | initiateNoOPK _ _ b0 =>
        refine ⟨(fun _ _ _ hk => nomatch hk), fun _ _ _ hk => ?_⟩
        simp only [keyIndQenc, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hk
        exact hk.2.2 ▸ hBndOf b0 (hApp hq_len).2
      | _ => exact ⟨(fun _ _ _ hk => nomatch hk), fun _ _ _ hk => nomatch hk⟩
  · cases cq with
    | startDR sid =>
        have hsid : (BitCodec.encode sid).length ≤ n := by
          change (false :: true :: BitCodec.encode sid).length ≤ n at hlen
          simp only [List.length_cons] at hlen
          omega
        exact ⟨hSidFit sid hsid, (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · have hidxFit : Fits w (min idx (2 ^ (w - 2))) :=
      lt_of_le_of_lt (Nat.min_le_right _ _)
        (Nat.pow_lt_pow_right (by decide) (by
          have := hwWin.1
          omega))
    have hidx_len : 2 ≤ (BitCodec.encode idx).length := by
      rw [encode_nat_len_formula]
      omega
    have hsq_top : 1 + (BitCodec.encode idx).length + (BitCodec.encode sq).length ≤ n := by
      change (true :: (BitCodec.encode idx ++ BitCodec.encode sq)).length ≤ n at hlen
      simp only [List.length_cons, List.length_append] at hlen
      omega
    have hPlainV : ∀ m : Plain ℓ, ValFitsW w (e2eEnc ℓ) PlainT m := fun m => by
      change Fits w (BitCodec.encode m).length
      rw [encode_plain_length]
      exact fPlain
    have hOpt512 : ∀ r : Option (BitVec 512), ValFitsW w (e2eEnc ℓ) (.opt BV512) r := fun r => by
      cases r with
      | none => trivial
      | some v =>
        change Fits w (BitCodec.encode v).length
        rw [encode_bitVec_length]
        exact f512
    have hDlLen : ∀ p c, (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr (p, c))) :
        (SessG ℓ).Domain)).length = 4 + (BitCodec.encode c).length := fun p c => by
      cases p
      all_goals
        change (false :: false :: true :: _ :: BitCodec.encode c).length = _
        simp only [List.length_cons]
        omega
    have hIjLen : ∀ p c, (BitCodec.encode (Sum.inl (Sum.inr (p, c)) :
        (SessG ℓ).Domain)).length = 3 + (BitCodec.encode c).length := fun p c => by
      cases p
      all_goals
        change (false :: true :: _ :: BitCodec.encode c).length = _
        simp only [List.length_cons]
        omega
    refine ⟨⟨hidxFit, ?_⟩, (fun _ h => nomatch h), ?_⟩
    · rcases sq with (((⟨_, m, r⟩ | ⟨_, m0, m1, r⟩) | ⟨p, c⟩) | ⟨p, c⟩) | _
      · exact ⟨trivial, hPlainV m, hOpt512 r⟩
      · exact ⟨trivial, hPlainV m0, hPlainV m1, hOpt512 r⟩
      · have hc := hDlLen p c
        exact ⟨trivial, lt_of_le_of_lt (show (BitCodec.encode c).length ≤ n by omega) hnFit⟩
      · have hc := hIjLen p c
        exact ⟨trivial, lt_of_le_of_lt (show (BitCodec.encode c).length ≤ n by omega) hnFit⟩
      · trivial
    · intro _ _ hEq
      cases hEq
      rcases sq with (((_ | _) | ⟨p, c⟩) | ⟨p, c⟩) | _
      · exact ⟨(fun _ _ hk => nomatch hk), fun _ _ hk => nomatch hk⟩
      · exact ⟨(fun _ _ hk => nomatch hk), fun _ _ hk => nomatch hk⟩
      · refine ⟨fun _ _ hk => ?_, fun _ _ hk => nomatch hk⟩
        simp only [smQenc, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hk
        rw [← hk.2]
        have hc := hDlLen p c
        rw [encode_bytes_length c] at hc
        omega
      · refine ⟨(fun _ _ hk => nomatch hk), fun _ _ hk => ?_⟩
        simp only [smQenc, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at hk
        rw [← hk.2]
        have hc := hIjLen p c
        rw [encode_bytes_length c] at hc
        omega
      · exact ⟨(fun _ _ hk => nomatch hk), fun _ _ hk => nomatch hk⟩

theorem wrapWhisperWire_length_le {ℓ : ℕ} (ct : Bytes) :
    ((e2ePureOps ℓ).eval .wrapWhisperWire ct).length ≤ ct.length + 1 := by
  dsimp only [e2ePureOps, E2EPureOp.eval]
  split_ifs
  · simp
  · exact (List.length_take_le' _ _).trans (by simp)

theorem wrapPreKeyWire_length_le {ℓ : ℕ} (x : ((e2ePureOps ℓ).dom .wrapPreKeyWire).denote) :
    ((e2ePureOps ℓ).eval .wrapPreKeyWire x).length ≤ 2 * ℓ + 2688 := by
  rcases x with ⟨_, _, _⟩
  dsimp only [e2ePureOps, E2EPureOp.eval]
  split_ifs
  · simp
  · exact (List.length_take_le _ _).trans (by omega)

theorem splitWhisperWire_length_le {ℓ : ℕ} (c body : Bytes)
    (h : (e2ePureOps ℓ).eval .splitWhisperWire c = some body) : body.length ≤ c.length := by
  cases c with
  | nil => exact nomatch h
  | cons _ _ =>
    dsimp only [e2ePureOps, E2EPureOp.eval] at h
    split_ifs at h
    injection h with hEq
    subst hEq
    simp

theorem parsePreKeyWire_out_props {ℓ : ℕ} (c : Bytes)
    (out : ((CryptoVerification.E2E.Costed.U32 (ℓ := ℓ)).denote × (CryptoVerification.E2E.Costed.hdrT (ℓ :=
      ℓ)).denote × Bytes))
    (h : (e2ePureOps ℓ).eval .parsePreKeyWire c = some out) :
    HdrBytesBounded 15000 out.2.1 ∧ out.2.2.length ≤ c.length := by
  dsimp only [e2ePureOps, E2EPureOp.eval] at h
  obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨⟨?_, ?_, ?_⟩, List.length_take_le _ _⟩
  all_goals simp [hdrV, e2eHdrOfPreKeyMsg, vecU8, toU8]

theorem partneredInnerBytes_length_le {ℓ : ℕ} (x : ((e2ePureOps ℓ).dom .partneredInnerBytes).denote) (out : Bytes)
    (h : (e2ePureOps ℓ).eval .partneredInnerBytes x = some out) : out.length ≤ x.2.2.2.length := by
  rcases x with ⟨bobAcc, regIdA, hdr, c⟩
  dsimp only [e2ePureOps, E2EPureOp.eval, e2ePartneredInnerBytes] at h
  cases hm : e2eDecodePreKeyMsg c with
  | some m =>
    rw [hm] at h
    cases bobAcc
    all_goals
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h
      injection h with hEq
      rw [← hEq]
      exact List.length_take_le _ _
  | none =>
    rw [hm] at h
    cases bobAcc
    · simp only [Bool.not_false, ↓reduceIte] at h
      exact nomatch h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases c with
      | nil => exact nomatch h
      | cons _ _ =>
        dsimp only at h
        split_ifs at h
        injection h with hEq
        rw [← hEq]
        simp

end SharedHop1Helpers

end Computational.Proofs.LibsignalCli.Keygen.Hop1PureLift
