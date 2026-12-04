/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (adapterBaseMP / X25519Pt in witness statements)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
-- proof-setup: allow-public-import (compFullEMFInst / prefixLiftQueryCodecSpecInst in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (haltedPurePrefixRed2Guarded in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
-- proof-setup: allow-public-import (PrefixCanonicalInv / GuardedPrefixReachOK in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
-- proof-setup: allow-public-import (SessLeafMPrimBoundB / modelAdviceBudget in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileCodec
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileRed2
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.StatefulChal
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Touched.ExprComp
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixCompQFit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPostClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.PqPhaseCodec
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
/-!
# Guarded 2-Stage `#67 COMP-SESS-1` Master Closer (`HaltedPrefixGuardedClose`)

Untrusted, proofs only (`Computational/Proofs/`, standard Lean kernel foundations, zero option
raises). Directly compiles the bundle-guarded 2-stage reduction
`Rp' := haltedPurePrefixRed2Guarded` (bypassing unguarded `Rp := haltedPurePrefixRed2Sat`, whose
`.pow8` precondition fails on malformed non-32-byte adversarial `initiateOPK`/`initiateNoOPK`
bundles) and wires:

1. **Unconditional `Rp'` Compiler & Resource Stack (§1–§3)**:
   * Tight AST `.size ≤ 108,000,000` and `∑ compNodes ≤ 108,000,000` on `Rp'`;
   * Concrete `guardedRC2` (`compNatRC2SaveQ` at `guardedTDS = 68 * nIO + w + 2200`,
     `guardedTSP = guardedTSO = 48 * nIO + 9,000,000`, `guardedTSR = 9,000,000` — zero `ℓ` slope),
     proving `PCCaps (2 ^ 193) 16000`, `descBits ≤ 2 ^ 50`, `250 * descBits + 2 ^ 21 ≤
     modelAdviceBudget`, `RAMTwoStageTotalTime`, `RAMKindBudget2`, and `< S_R` heap/touched bounds
     across both Regime A (`w = 64`) and Regime B (`64 ≤ w ≤ 192`, including `n = 2 ^ 130` and
     `ℓ = 999,999`);
   * Full `Rp'.handlePost` serializer budget bound under `qcs.A` (`capS = nIO`), combining Track B
     non-promoted `PrefixHandleAnsPost` arms with a `CSuppNF` walk of `forwardExtSmC` +
     `bhRespPairSer_time_tight48_sm` (`48 * nIO + 1215`) on the promoted external session;
   * Unconditional Stage-1 & Stage-2 `compQFit` from `HaltedPrefixCompQFit`.
2. **Modular Track-A Interface & Master Closers (§4–§5)**:
   * `PrefixTrackAObligations` (parameterized over any global state invariant `R_all` implying
     `PrefixCanonicalInv`, e.g. `PrefixTrackAInv := PrefixCanonicalInv ∧ PrefixShortKeysInv`),
     plus `prefixTrackAObligations_of_unguarded_online` (automatically lifting `.roQuery` + guard
     `exprExtra` + `compFitsW` from `PrefixCanonicalInv` to `R_all`);
   * `compiledHaltedPrefixForNative_of_trackA` proving
     `ModelSessLeafLink.CompiledHaltedPrefixForNative modelAdviceBudget S ℓ`;
   * `sessLeafMPrimBoundB_of_trackA` combining `compiledHaltedPrefixForNative_of_trackA`,
     `PrefixSessExec.prefixSessMPrimLinker_holds`, and `HeadlineClose.sessLeafMPrimBoundB_of_compiled`;
   * Closed unconditional certificate `PrefixGuardedStaticClosedCert` + four zero-binder `X25519Pt`
     witnesses across Regime A and Regime B.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleSpec OracleComp
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted
  redsHalted_familyBounded redsHalted_prefixRed_totalCost_le_min)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT atomicSmRT)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (defaultPrefixCtxHaltedE
  defaultPrefixCtxHaltedE_cost drvSetBitHaltedE drvSetBitHaltedE_cost drvTy emptyDrvStateHaltedE
  emptyDrvStateHaltedE_cost extSmStepHaltedC localStartHaltedClampedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (liftSessionComp)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (bhKindCounts_zero onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (forwardExtSmC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx renComp renExpr)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Iface.addRest OpQ OpQTbl RestQ SampQTbl
  TEmbed WireBij guardQ inlRed2 liftC liftE liftRed2 qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE modelPE modelPP)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode bits_pos exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2 size_reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds (adapterBaseMP)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (SessLeafMPrimBoundB
  bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (bhQueryTD bhRespPairSer
  bhRespPairSer_tS_le compNatRC2SaveQ)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (prefixLiftAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL compNodes_le_size
  e2eRawTbl_post_size_le35 exprCostAtL five12_le_sessionIOBound redsHalted_prefixRed_size_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst
  redsHalted_prefixRed_unlifted_costs_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindGsInvDef (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec
  TwoUncoveredInlineOps extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (bhAnsBudgetTight_le_sessionIOBound
  compNatFB compNatHB compNatTDC compNatTDF compNatTDI compNatTDR compNatTSC compNatTSF compNatTSI
  encode_bhG_range_le_of_shortAnsAt two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (bhAns_of_prefixHandleAnsPost
  prefixHandleAnsPost_guard_dflt prefixQTot two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  guardPurePrefixRed2 guardPurePrefixRed2_size_le haltedPurePrefixRed2Guarded
  haltedPurePrefixRed2Guarded_totalCost_le qEncBundle32OkPureE qEncBundle32OkPureE_eval
  qEncBundle32OkPureE_roQuery_costAtL_le qEncBundle32OkPureE_roQuery_exprExtra_eq_zero)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (PrefixReach2Inv)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSuppBase (PrefixKiRespLenInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPostClosed (prefixKiPostArm_kiRespLen
  prefixStartPostArm_kiRespLen)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  gsupp_liftPureRed2_phases lowerPrefixOpC lowerPrefixOpC_bind lowerPrefixOpC_caseSum_of_qFree
  lowerPrefixOpC_ite_of_qFree lowerPrefixOpC_ret_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixReach2 PrefixReach2Sem PrefixStateSem prefixReach2_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  bhQueryTightTD bhRespPairSer_time_tight48_sm prefixSat_roQuery_compCostAtL_le
  prefix_XS1_XS2_roQuery_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn
  extSmStepHaltedC_psupp_gen haltedStepLocalSm_prefixSmSem liftPfxExpr
  mprimGuardOn_prefixLiftAnsPred two_prefixQTot_add_two_le_144)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose (sessLeafMPrimBoundB_of_compiled)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (PostLe60 atomicE2EOps_one_le_cost hwPos
  liftC_cost_le60 modelRawTbl_postLe60)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  liftPureRed2 prefixLiftIface prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (CompiledHaltedPrefixForNative)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compUnInl_cost
  pureifyRed2_size)
open Computational.Proofs.WordRAM.Form1.Composition.WireBij (e2eSessionAnsFwd e2eSessionToQ)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetByKindN
  bhKindCounts
  bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (modelAdviceBudget modelWireMin sessionIOBound)
open CryptoVerification.E2E.Costed (e2eOps e2eSig smQT)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec LawfulBitCodec OracleRangeCodec RAMWidthOK RAMWordWindow ShortAnsAt)
open MainSecurity.RAMBound (RAMKindBudget2 RAMTwoStageTotalTime)
open ReductionDsl (Comp E2ESessionTag Env Expr GameCodec GhostStT Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicE2EOps atomicPureOps atomicSig e2eSessionTargetIface keyIndQT
  keyIndQenc prefixCtxT recvResultDec sidT smRT)
open SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndQuery Primitives QueryBudget Setup)
open SignalPqxdh.Security.Abstract (SpqrOutBounded)

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose

local instance instBitCodecBhRange {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) :=
  OracleRangeCodec.codec t

/-! ## §1. Tight `Rp'` AST Size, Nodes, Endpoint Phase Costs, & `.roQuery` Bounds -/

section GuardedAstBounds

private theorem inlR_cost_eq {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} {stbl : SampQTbl I T'} (Rt : RestQ S₀ T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O (withOpQ I Emb tbl stbl) Γ t),
      (Comp.inlR _ Rt c).cost = c.cost := by
  intro Γ t c
  induction c <;> simp_all [Comp.inlR, Comp.cost, Iface.addRest]

@[simp] private theorem inlR_size_local {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} {stbl : SampQTbl I T'} (Rt : RestQ S₀ T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O (withOpQ I Emb tbl stbl) Γ t) :
    (Comp.inlR _ Rt c).size = c.size := by
  induction c <;> simp_all [Comp.inlR, Comp.size, Iface.addRest]

private theorem expr_one_le_size_local {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) : 1 ≤ e.size := by
  cases e with
  | nat n => have := bits_pos n; simp only [Expr.size]; omega
  | mulK k _ | divK k _ | modK k _ => have := bits_pos k; simp only [Expr.size]; omega
  | _ => simp only [Expr.size]; omega

@[simp] private theorem expr_renameM_size_local {S₀ : Sig} {O : Ops S₀} {Γ₁ Γ₂ : List (Ty S₀)}
    {t : Ty S₀} (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (e : Expr O Γ₁ t) :
    (e.renameM f).size = e.size := by
  induction e generalizing Γ₂ <;> simp_all [Expr.renameM, Expr.size]

@[simp] private theorem comp_renameM_size_local {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (f : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u) (c : Comp O I Γ₁ t) :
    (c.renameM f).size = c.size := by
  induction c generalizing Γ₂ <;> simp_all [Comp.renameM, Comp.size]

@[simp] private theorem opQ_postE_size_local {S₀ : Sig} {O : Ops S₀} {ι' : Type}
    {T' : OracleSpec ι'} {o : O.Op} (io : OpQ O T' o) (Γ : List (Ty S₀)) :
    (io.postE Γ).size = io.post.size :=
  expr_renameM_size_local _ io.post

private theorem liftE_size_le40_local {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.size ≤ 35)
    (_hstbl : ∀ s, stbl s = none)
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).size ≤ 40 * e.size := by
  induction e with
  | var _ | unit | bool _ | none | nil =>
      simp only [liftE, Comp.size, Expr.size]; omega
  | nat n =>
      have := bits_pos n
      simp only [liftE, Comp.size, Expr.size]; omega
  | @op Γ' o a iha =>
      have ha1 := expr_one_le_size_local a
      unfold liftE
      split_ifs with h
      · simp only [Comp.size, Expr.size]
        have hp : (((tbl o).get h).postE Γ').size ≤ 35 :=
          (opQ_postE_size_local ((tbl o).get h) Γ').le.trans (hpost o h)
        have hstep : 1 + 1 + ((((tbl o).get h).postE Γ').size + 1) + 1 ≤ 39 :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right hp 1) (1 + 1)) 1
        exact (Nat.add_le_add_right (Nat.add_le_add iha hstep) 1).trans (by omega)
      · simp only [guardQ]
        split_ifs <;> simp only [Comp.size, Expr.size] <;> omega
  | mulK k a iha | divK k a iha | modK k a iha =>
      have := bits_pos k; have ha1 := expr_one_le_size_local a
      simp only [liftE, guardQ]
      split_ifs <;> simp only [Comp.size, Expr.size] <;> omega
  | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      have ha1 := expr_one_le_size_local a
      simp only [liftE, guardQ]
      split_ifs <;> simp only [Comp.size, Expr.size] <;> omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb
  | mapB _ a b iha ihb =>
      have ha1 := expr_one_le_size_local a; have hb1 := expr_one_le_size_local b
      simp only [liftE, guardQ]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, comp_renameM_size_local] <;> omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      have ha1 := expr_one_le_size_local a
      have hb1 := expr_one_le_size_local b
      have hc1 := expr_one_le_size_local c
      simp only [liftE, guardQ]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, Comp.wk2,
        comp_renameM_size_local] <;> omega

private theorem liftC_size_le80_local {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.size ≤ 35)
    (hstbl : ∀ s, stbl s = none)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).size ≤ 80 * c.size := by
  induction c with
  | ret e =>
      have he := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl e
      simp only [liftC, Comp.size]; omega
  | bind c k ihc ihk =>
      simp only [liftC, Comp.size]; omega
  | ite b c d ihc ihd | caseOpt b c d ihc ihd | caseSum b c d ihc ihd =>
      have hb := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl b
      simp only [liftC]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, comp_renameM_size_local] <;> omega
  | sample s e =>
      have he := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl e
      have hs : (stbl s).isSome = false := by rw [hstbl s]; rfl
      cases hq : qFree tbl e
      · simp only [liftC, hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.size,
          Expr.size]
        omega
      · simp only [liftC, hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte, Comp.size]
        change e.size + 1 ≤ 80 * (e.size + 1); omega
  | query g e =>
      have he := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl e
      cases hq : qFree tbl e
      · simp only [liftC, hq, Bool.false_eq_true, ↓reduceIte, Comp.size, Expr.size]
        omega
      · simp only [liftC, hq, ↓reduceIte, Comp.size]
        change e.size + 1 ≤ 80 * (e.size + 1); omega
  | iter n e body ihb =>
      have he := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl e
      simp only [liftC]
      split_ifs <;> simp only [Comp.size, Expr.size, comp_renameM_size_local] <;> omega
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
      have hl := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl l
      simp only [liftC]
      split_ifs <;> simp only [Comp.size, Expr.size, comp_renameM_size_local] <;> omega
  | consumeFirstM K l p mk ihp =>
      have hl := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl l
      have hmk := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl mk
      simp only [liftC]
      split_ifs <;> simp only [Comp.size, Expr.size, comp_renameM_size_local] <;> omega
  | foldM K l z f ihf =>
      have hl := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl l
      have hz := liftE_size_le40_local (I := I) (Emb := Emb) stbl hpost hstbl z
      simp only [liftC]
      split_ifs <;> simp only [Comp.size, Expr.size, Comp.wk1, comp_renameM_size_local] <;> omega

private theorem liftRestRed2_size_le80_local {S₀ : Sig} {O : Ops S₀} {ι ι' κ : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {Emb : TEmbed T T'}
    {tbl : OpQTbl O T'} (stbl : SampQTbl I T')
    (Rt : RestQ S₀ T') {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (hpost : ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.size ≤ 35)
    (hstbl : ∀ s, stbl s = none)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    (liftRestRed2 I Emb tbl stbl Rt R).size ≤ 80 * R.size := by
  have h1 := liftC_size_le80_local (I := I) (Emb := Emb) stbl hpost hstbl R.init
  have h2 := liftC_size_le80_local (I := I) (Emb := Emb) stbl hpost hstbl R.handlePre
  have h3 := liftC_size_le80_local (I := I) (Emb := Emb) stbl hpost hstbl R.chDone
  have h4 := liftC_size_le80_local (I := I) (Emb := Emb) stbl hpost hstbl R.resume
  have h5 := liftC_size_le80_local (I := I) (Emb := Emb) stbl hpost hstbl R.handlePost
  have h6 := liftC_size_le80_local (I := I) (Emb := Emb) stbl hpost hstbl R.finish
  dsimp only [liftRestRed2, inlRed2, liftRed2, TwoStageCostedReduction.size]
  simp only [inlR_size_local]
  omega

private theorem red2_sum_size_eq {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    R.init.size + R.handlePre.size + R.chDone.size + R.resume.size +
      R.handlePost.size + R.finish.size = R.size := rfl

private theorem liftPureRed2_size_le80_local {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} (MP : ModelPrimArgs ℓ Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + SessG ℓ)}
    {Cd : GameCodec (atomicSig ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      I (bhTargetGameSpec S ℓ (BitVec 512)) Cd rIn aIn aOut ch rIn2 out) :
    (liftPureRed2 MP R).size ≤ 80 * R.size := by
  have hp := e2eRawTbl_post_size_le35 ℓ Pt (modelPE ℓ Pt (SessG ℓ)) (modelPP ℓ Pt (SessG ℓ))
    MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  exact (pureifyRed2_size _ _).le.trans
    (liftRestRed2_size_le80_local (noStbl I) (e2eRest ℓ Pt (SessG ℓ)) hp (fun _ => rfl) R)

private theorem withCodec2Sat_reSampR2_size_eq {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ : ℕ} {O : Ops (atomicSig ℓ Pt)} {w : ℕ} (hw0 : 0 < w)
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction O (e2eSessionTargetIface ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out) :
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)).size = R.size :=
  size_reSampR2 _ R

/-- **Tight `Rp'.size ≤ 108,000,000` and `∑ compNodes Rp'.phase ≤ 108,000,000`**
(`80 * 1,349,600 + 400 = 107,968,400 ≤ 108,000,000`). -/
theorem haltedPurePrefixRed2Guarded_tight_size_and_nodes_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    Rp'.size ≤ 108000000 ∧
      compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108000000 := by
  intro qDR qInst Rp'
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  have hUn : R_orig.size ≤ 1349600 :=
    redsHalted_prefixRed_size_le S ℓ Pt MP.P MP.sp.C MP.sp.K qep w nIO hWin.2 b qStart
      qs hk hW (decT := MP.sp.decT) (encT := MP.sp.encT)
  have hRpSz : (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).size ≤
      107968000 := by
    have hL := liftPureRed2_size_le80_local MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R_orig))
    rw [withCodec2Sat_reSampR2_size_eq (hwPos hWin) R_orig] at hL
    change (liftPureRed2 MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) R_orig))).size ≤
      107968000
    clear_value qDR qInst Rp' R_orig
    omega
  have hG : Rp'.size ≤
      (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).size + 400 :=
    guardPurePrefixRed2_size_le S ℓ w _
  have hn1 := compNodes_le_size Rp'.init
  have hn2 := compNodes_le_size Rp'.handlePre
  have hn3 := compNodes_le_size Rp'.chDone
  have hn4 := compNodes_le_size Rp'.resume
  have hn5 := compNodes_le_size Rp'.handlePost
  have hn6 := compNodes_le_size Rp'.finish
  have hsum := red2_sum_size_eq Rp'
  clear_value qDR qInst Rp' R_orig
  exact ⟨by omega, by omega⟩

private theorem guardPureLift_init_cd_res_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    {eI : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [.unit]
      (.prod .unit R.σ)}
    {eC : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [R.σ, .bool]
      (prefixCtxT (ℓ := ℓ) (Pt := Pt))}
    {eR : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      [R.σ, R.π, .bool] (.prod (e2eTargetGameCodec S ℓ Pt).R R.σ)}
    (hI : R.init = .ret eI) (hC : R.chDone = .ret eC) (hR : R.resume = .ret eR)
    (hcI : eI.cost ≤ 59) (hcC : eC.cost ≤ 159) (hcR : eR.cost ≤ 99) :
    (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).init.cost ≤
      7500 ∧
    (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).chDone.cost ≤ 20000 ∧
    (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).resume.cost ≤ 13000 := by
  let I_rs := e2eSessionTargetIfaceR ℓ Pt w hw0
  have hc1 := atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
  have hP60 : PostLe60 (modelRawTbl ℓ Pt (SessG ℓ) MP) := modelRawTbl_postLe60 ℓ Pt (SessG ℓ) MP
  have hpi : (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).init.cost =
      (liftC I_rs (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R.init)).cost :=
    (compUnInl_cost _ _).trans ((compUnInl_cost _ _).trans (inlR_cost_eq _ _))
  have hpc : (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).chDone.cost =
      (liftC I_rs (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R.chDone)).cost :=
    (compUnInl_cost _ _).trans ((compUnInl_cost _ _).trans (inlR_cost_eq _ _))
  have hpr : (guardPurePrefixRed2 S ℓ w
        (liftPureRed2 MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)))).resume.cost =
      (liftC I_rs (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R.resume)).cost :=
    (compUnInl_cost _ _).trans ((compUnInl_cost _ _).trans (inlR_cost_eq _ _))
  rw [hI] at hpi; rw [hC] at hpc; rw [hR] at hpr
  have hbi := (liftC_cost_le60 (I := I_rs) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I_rs) hc1 hP60
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.ret eI))).2
  have hbc := (liftC_cost_le60 (I := I_rs) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I_rs) hc1 hP60
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.ret eC))).2
  have hbr := (liftC_cost_le60 (I := I_rs) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I_rs) hc1 hP60
    (reSampC (e2eSessionReSampFn ℓ Pt w hw0) (.ret eR))).2
  dsimp only [reSampC, Comp.cost] at hbi hbc hbr
  exact ⟨hpi.le.trans (hbi.trans (by omega)),
    hpc.le.trans (hbc.trans (by omega)),
    hpr.le.trans (hbr.trans (by omega))⟩

/-- Constant upper bounds on `Rp'.init.cost`, `Rp'.chDone.cost`, and `Rp'.resume.cost`. -/
theorem haltedPurePrefixRed2Guarded_init_cd_res_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).init.cost ≤ 7500 ∧
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).chDone.cost ≤ 20000 ∧
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).resume.cost ≤ 13000 := by
  have hi0 : (Expr.pair (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Γ := [.unit]) (t := .unit) (u := PrefixExecSigmaTy S ℓ Pt) .unit
      (.pair (emptyDrvStateHaltedE (S := S) (ℓ := ℓ) (Pt := Pt)
          (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (.bool false))
        (.nil (t := sessHTy ℓ Pt)))).cost ≤ 59 := by
    have h0 := emptyDrvStateHaltedE_cost (S := S) (ℓ := ℓ) (Pt := Pt)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := [.unit]) (.bool false)
    dsimp only [Expr.cost] at h0 ⊢
    omega
  have hc0 : (defaultPrefixCtxHaltedE (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool])).cost ≤ 159 :=
    (defaultPrefixCtxHaltedE_cost (ℓ := ℓ) (Pt := Pt)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := [PrefixExecSigmaTy S ℓ Pt, .bool])).trans (by decide)
  have hr0 : (Expr.pair (O := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool])
      (t := (e2eTargetGameCodec S ℓ Pt).R)
      (.inl (.inr .v1))
      (.pair (drvSetBitHaltedE (S := S) (ℓ := ℓ) (Pt := Pt)
          (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
          (.fst .v0) .v2)
        (.snd .v0))).cost ≤ 99 := by
    have h0 := drvSetBitHaltedE_cost (S := S) (ℓ := ℓ) (Pt := Pt)
      (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
      (Γ := [PrefixExecSigmaTy S ℓ Pt, .opt .nat, .bool]) (.fst .v0) .v2
    dsimp only [Expr.cost, Expr.v0, Expr.v1, Expr.v2] at h0 ⊢
    omega
  exact guardPureLift_init_cd_res_cost_le S ℓ MP w hw0
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k)
    rfl rfl rfl hi0 hc0 hr0

private theorem cast_env_compCostAtL {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
    {ρ₁ ρ₂ : Env Γ} (hρ : ρ₁ = ρ₂) {B : ℕ} (h : compCostAtL c ρ₁ ≤ B) :
    compCostAtL c ρ₂ ≤ B := hρ ▸ h

private theorem cast_env_exactX {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
    {ρ₁ ρ₂ : Env Γ} (hρ : ρ₁ = ρ₂) {B : ℕ} (h : exactX A E EC c ρ₁ ≤ B) :
    exactX A E EC c ρ₂ ≤ B := hρ ▸ h

private theorem guardPurePrefixRed2_roQuery_compCostAtL_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (s : Rp.σ.denote) (sec : SignalPqxdh.Bytes)
    (hPre : compCostAtL Rp.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1689)
    (hPost : compCostAtL Rp.handlePost
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1689) :
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Rp' := guardPurePrefixRed2 S ℓ w Rp
    compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1690 ∧
      compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1690 := by
  intro Cd Rp'
  let Cd0 := e2eTargetGameCodec S ℓ Pt
  let ρ : Env [Rp.σ, Cd.Q] := .cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)
  let ρ0 : Env [Rp.σ, Cd0.Q] := .cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)
  let cDefPre : Comp (atomicPureOps ℓ Pt) I [Rp.σ, Cd0.Q]
      (.sum (.prod Cd0.R Rp.σ) (.prod prefixCtxT (.prod Rp.π Rp.σ))) :=
    .ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero)))
  let cDefPost : Comp (atomicPureOps ℓ Pt) I [Rp.σ, Cd0.Q] (.prod Cd0.R Rp.σ) :=
    .ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))
  have hg : exprCostAtL (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 ≤ 20 :=
    qEncBundle32OkPureE_roQuery_costAtL_le (Pt := Pt) S ℓ w (σ := Rp.σ) s sec
  have hev := qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w (σ := Rp.σ) s (.inl (.inl (.roQuery sec)))
  have hbOk : decide (Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl (.roQuery sec)))) = true := rfl
  rw [hbOk] at hev
  have hev' : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 = true := hev
  have h1 : compCostAtL Rp'.handlePre
        (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) =
      exprCostAtL (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 +
        (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 then compCostAtL Rp.handlePre ρ
          else compCostAtL cDefPre ρ0) + 1 := rfl
  have h2 : compCostAtL Rp'.handlePost
        (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) =
      exprCostAtL (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 +
        (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 then compCostAtL Rp.handlePost ρ
          else compCostAtL cDefPost ρ0) + 1 := rfl
  rw [h1, h2, hev']
  simp only [↓reduceIte]
  have hPre' : compCostAtL Rp.handlePre ρ ≤ 122 * 1689 := hPre
  have hPost' : compCostAtL Rp.handlePost ρ ≤ 122 * 1689 := hPost
  exact ⟨by linarith, by linarith⟩

/-- **Unconditional `.roQuery` `compCostAtL ≤ 122 * 1690` bound on `Rp'.handlePre` and
`Rp'.handlePost`**. -/
theorem guarded_roQuery_compCostAtL_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (sec : SignalPqxdh.Bytes) :
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    compCostAtL Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1690 ∧
      compCostAtL Rp'.handlePost (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        122 * 1690 := by
  have hSat := prefixSat_roQuery_compCostAtL_le S ℓ MP qep w hw0 b qStart qDR qInst k s sec
  have hρ : (.cons s (.cons ((CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc
      (.inl (.inl (.roQuery sec)))) .nil) :
      Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]) =
      .cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil) :=
    rfl
  exact guardPurePrefixRed2_roQuery_compCostAtL_le S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k) s sec
    (cast_env_compCostAtL _ hρ hSat.1) (cast_env_compCostAtL _ hρ hSat.2)

private theorem guardPurePrefixRed2_roQuery_exactX_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I) (EC : ExtCodeC (atomicPureOps ℓ Pt) I)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (s : Rp.σ.denote) (sec : SignalPqxdh.Bytes) {B : ℕ}
    (hPre : exactX A (compFullEMFInst ℓ Pt w hWin) EC Rp.handlePre
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        B)
    (hPost : exactX A (compFullEMFInst ℓ Pt w hWin) EC Rp.handlePost
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        B) :
    let E := compFullEMFInst ℓ Pt w hWin
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Rp' := guardPurePrefixRed2 S ℓ w Rp
    exactX A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ B ∧
      exactX A E EC Rp'.handlePost
        (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤ B := by
  intro E Cd Rp'
  let Cd0 := e2eTargetGameCodec S ℓ Pt
  let ρ : Env [Rp.σ, Cd.Q] := .cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)
  let ρ0 : Env [Rp.σ, Cd0.Q] := .cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)
  let cDefPre : Comp (atomicPureOps ℓ Pt) I [Rp.σ, Cd0.Q]
      (.sum (.prod Cd0.R Rp.σ) (.prod prefixCtxT (.prod Rp.π Rp.σ))) :=
    .ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero)))
  let cDefPost : Comp (atomicPureOps ℓ Pt) I [Rp.σ, Cd0.Q] (.prod Cd0.R Rp.σ) :=
    .ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))
  have hgX : exprExtra E (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 = 0 :=
    qEncBundle32OkPureE_roQuery_exprExtra_eq_zero (Pt := Pt) S ℓ w hWin (σ := Rp.σ) s sec
  have hev := qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w (σ := Rp.σ) s (.inl (.inl (.roQuery sec)))
  have hbOk : decide (Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl (.roQuery sec)))) = true := rfl
  rw [hbOk] at hev
  have hev' : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 = true := hev
  have h1 : exactX A E EC Rp'.handlePre
        (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) =
      exprExtra E (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 +
        (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 then exactX A E EC Rp.handlePre ρ
          else exactX A E EC cDefPre ρ0) := rfl
  have h2 : exactX A E EC Rp'.handlePost
        (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) =
      exprExtra E (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 +
        (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 then exactX A E EC Rp.handlePost ρ
          else exactX A E EC cDefPost ρ0) := rfl
  rw [h1, h2, hgX, hev']
  simp only [Nat.zero_add, ↓reduceIte]
  exact ⟨hPre, hPost⟩

/-- **Unconditional `.roQuery` `exactX` bound on `Rp'.handlePre` and `Rp'.handlePost`**. -/
theorem guarded_XS1_XS2_roQuery_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (sec : SignalPqxdh.Bytes) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let qlen := (BitCodec.encode (.inl (.inl (.roQuery sec)) : (BhG S ℓ).Domain)).length
    exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * qlen + 10 * w + 1600000 ∧
      exactX qcs.A E EC Rp'.handlePost
          (.cons s (.cons (Cd.qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
        98 * qlen + 10 * w + 1600000 := by
  have hSat := prefix_XS1_XS2_roQuery_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr
    b qStart qDR qInst k s sec
  have hρ : (.cons s (.cons ((CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc
      (.inl (.inl (.roQuery sec)))) .nil) :
      Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]) =
      .cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil) :=
    rfl
  exact guardPurePrefixRed2_roQuery_exactX_le S ℓ w hWin _ _
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k) s sec
    (cast_env_exactX _ _ _ _ hρ hSat.1) (cast_env_exactX _ _ _ _ hρ hSat.2)

end GuardedAstBounds

/-! ## §2. Concrete `guardedRC2`, `PCCaps`, `RAMTwoStageTotalTime`, `RAMKindBudget2`, & `< S_R` -/

section GuardedRC2AndBudgets

@[expose] def guardedTDS (w nIO : ℕ) : ℕ := bhQueryTightTD w nIO
@[expose] def guardedTSP (nIO : ℕ) : ℕ := 48 * nIO + 9000000
@[expose] def guardedTSR : ℕ := 9000000
@[expose] def guardedTSO (nIO : ℕ) : ℕ := 48 * nIO + 9000000

@[expose] def guardedRC2Of {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool prefixCtxT .bool .bool)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n))
    (xP xO xF : ℕ) : RedCode2 :=
  let nIO := sessionIOBound ℓ qep n
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
  compNatRC2SaveQ (hwFour hWin) E EC Rp' (compNatFB nIO) (compNatHB nIO)
    0 xP 250000 0 xO xF
    (compNatTDI w) compNatTSI
    (guardedTDS w nIO) (guardedTSP nIO)
    (compNatTDC w) compNatTSC
    (compNatTDR w) guardedTSR
    (guardedTDS w nIO) (guardedTSO nIO)
    (compNatTDF w) compNatTSF

private theorem two_pow_28_val_le_sessionIOBound (ℓ qep n : ℕ) :
    268435456 ≤ sessionIOBound ℓ qep n :=
  (by norm_num : 268435456 ≤ 2 ^ 28 + 2 ^ 23).trans (two_pow_28_le_sessionIOBound ℓ qep n)

private theorem qStart_pos_cnt0 (b : QueryBudget) (qStart qDR : ℕ) {k : ℕ} (hk : k < qStart) :
    1 ≤ bhKindCounts b qStart qDR 0 := by
  rw [bhKindCounts_zero]; omega

private theorem qStart_pos_qTot (b : QueryBudget) (qStart qDR : ℕ) {k : ℕ} (hk : k < qStart) :
    1 ≤ b.q_total + qStart + qDR := by
  omega

private theorem red2_totalCost_bounds {S₀ : Sig} {O : Ops S₀} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S₀ T} {G : OracleSpec κ} {Cd : GameCodec S₀ G}
    {rIn aIn aOut ch rIn2 out : Ty S₀}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (qTot : ℕ) :
    qTot * max R.handlePre.cost R.handlePost.cost + R.finish.cost ≤ R.totalCost qTot ∧
      R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost +
        2 * (qTot * max R.handlePre.cost R.handlePost.cost) ≤ 2 * R.totalCost qTot := by
  have hm : max R.handlePre.cost R.handlePost.cost ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) :=
    (Nat.le_add_right _ _).trans (Nat.le_max_right _ _)
  have hmul := Nat.mul_le_mul_left qTot hm
  have hcd1 : R.chDone.cost ≤ max R.chDone.cost R.resume.cost := le_max_left _ _
  have hcd2 : R.resume.cost ≤ max R.chDone.cost R.resume.cost := le_max_right _ _
  dsimp only [TwoStageCostedReduction.totalCost]
  change qTot * max R.handlePre.cost R.handlePost.cost + R.finish.cost ≤
      R.init.cost + qTot * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) +
        max R.chDone.cost R.resume.cost + R.finish.cost ∧
    R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost +
      2 * (qTot * max R.handlePre.cost R.handlePost.cost) ≤
      2 * (R.init.cost + qTot * max I.uCost (max R.handlePre.cost R.handlePost.cost +
        Cd.codecCost) + max R.chDone.cost R.resume.cost + R.finish.cost)
  exact ⟨by linarith, by linarith⟩

private theorem guardedRC2_sR_bounds_scalar
    (B_orig cXF w nIO qTot cnt0 cU cK ML finL MO : ℕ)
    (hw192 : w ≤ 192) (hn268 : 268435456 ≤ nIO)
    (hqTot1 : 1 ≤ qTot) (hcnt0_pos : 1 ≤ cnt0)
    (hB : 35 * 245 + 2 * B_orig + cXF ≤ 65536)
    (hML_tot : qTot * ML + finL ≤ 123 * cU)
    (hMO_q : qTot * MO ≤ cU)
    (hMO_k : cnt0 * MO ≤ 2 * cK)
    {xPO xF Δ Δ_tch S_R : ℕ}
    (hxPO : xPO = B_orig * MO + 486 * (nIO + 1))
    (hxF : xF ≤ cXF * cK)
    (hDeltaEq : Δ = bhQueryTightTD w nIO + 35 * ML + xPO + 1000000)
    (hDeltaTchEq : Δ_tch = bhQueryTD w nIO + 35 * ML + xPO + 1000000)
    (hSR : 2 * ((65536 * cU + 1024 * ((qTot + 1) * (nIO + 1)) + 1024) +
      (65536 * cK + 1024 * ((qTot + 1) * (nIO + 1)) + 1024)) + nIO + 2 ≤ S_R) :
    Δ ≤ Δ_tch ∧
      Hmax (compNatHB nIO) Δ_tch (2 * qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤
        S_R ∧
      compNatHB nIO + (qTot + qTot + 2) * Δ +
        (compNatTDF w + (35 * finL + xF)) + compNatTSF ≤ S_R := by
  subst hxPO hDeltaEq hDeltaTchEq
  have hML_q : qTot * ML ≤ 123 * cU := (Nat.le_add_right _ _).trans hML_tot
  have hFinL : finL ≤ 123 * cU := (Nat.le_add_left _ _).trans hML_tot
  have hMO_1 : MO ≤ 2 * cK := by
    have h1 : 1 * MO ≤ cnt0 * MO := Nat.mul_le_mul_right MO hcnt0_pos
    linarith
  have h35ML : (2 * qTot + 3) * (35 * ML) ≤ 21525 * cU := by
    have h5 : (2 * qTot + 3) * ML ≤ 5 * (qTot * ML) := by
      have h1 : 1 * ML ≤ qTot * ML := Nat.mul_le_mul_right ML hqTot1
      calc (2 * qTot + 3) * ML = 2 * (qTot * ML) + 3 * (1 * ML) := by ring
        _ ≤ 2 * (qTot * ML) + 3 * (qTot * ML) := Nat.add_le_add_left (Nat.mul_le_mul_left 3 h1) _
        _ = 5 * (qTot * ML) := by ring
    calc (2 * qTot + 3) * (35 * ML) = 35 * ((2 * qTot + 3) * ML) := by ring
      _ ≤ 35 * (5 * (qTot * ML)) := Nat.mul_le_mul_left 35 h5
      _ ≤ 35 * (5 * (123 * cU)) := Nat.mul_le_mul_left 35 (Nat.mul_le_mul_left 5 hML_q)
      _ = 21525 * cU := by ring
  have hBMO : (2 * qTot + 3) * (B_orig * MO) ≤ 3 * B_orig * cU + 4 * B_orig * cK := by
    have h1MO : 1 * MO ≤ qTot * MO := Nat.mul_le_mul_right MO hqTot1
    have h21 : (2 * qTot + 1) * MO ≤ 3 * (qTot * MO) := by
      calc (2 * qTot + 1) * MO = 2 * (qTot * MO) + 1 * MO := by ring
        _ ≤ 2 * (qTot * MO) + qTot * MO := Nat.add_le_add_left h1MO _
        _ = 3 * (qTot * MO) := by ring
    have hsplit : (2 * qTot + 3) * (B_orig * MO) =
        B_orig * ((2 * qTot + 1) * MO) + 2 * B_orig * MO := by ring
    have hA : B_orig * ((2 * qTot + 1) * MO) ≤ 3 * B_orig * cU := by
      calc B_orig * ((2 * qTot + 1) * MO) ≤ B_orig * (3 * (qTot * MO)) :=
            Nat.mul_le_mul_left B_orig h21
        _ ≤ B_orig * (3 * cU) := Nat.mul_le_mul_left B_orig (Nat.mul_le_mul_left 3 hMO_q)
        _ = 3 * B_orig * cU := by ring
    have hC : 2 * B_orig * MO ≤ 4 * B_orig * cK := by
      calc 2 * B_orig * MO ≤ 2 * B_orig * (2 * cK) := Nat.mul_le_mul_left (2 * B_orig) hMO_1
        _ = 4 * B_orig * cK := by ring
    rw [hsplit]
    exact Nat.add_le_add hA hC
  have hCoeffU : 21525 + 3 * B_orig + 35 * 123 ≤ 131072 := by linarith
  have hCoeffK : 4 * B_orig + cXF ≤ 131072 := by linarith
  have hCombU : 21525 * cU + 3 * B_orig * cU + 35 * (123 * cU) ≤ 131072 * cU := by
    calc 21525 * cU + 3 * B_orig * cU + 35 * (123 * cU)
        = (21525 + 3 * B_orig + 35 * 123) * cU := by ring
      _ ≤ 131072 * cU := Nat.mul_le_mul_right cU hCoeffU
  have hCombK : 4 * B_orig * cK + cXF * cK ≤ 131072 * cK := by
    calc 4 * B_orig * cK + cXF * cK = (4 * B_orig + cXF) * cK := by ring
      _ ≤ 131072 * cK := Nat.mul_le_mul_right cK hCoeffK
  have hMaxTS : max compNatTSI (max compNatTSC
      (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) = 48 * nIO + 9000000 := by
    dsimp only [compNatTSI, compNatTSC, guardedTSR, guardedTSP, guardedTSO]
    rw [max_self, max_eq_right (Nat.le_add_left _ _),
      max_eq_right ((by decide : 37210 ≤ 9000000).trans (Nat.le_add_left _ _)),
      max_eq_right ((by decide : 10 ≤ 9000000).trans (Nat.le_add_left _ _))]
  have hDeltaLe :
      bhQueryTightTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000 ≤
        bhQueryTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000 := by
    dsimp only [bhQueryTightTD, bhQueryTD]
    linarith
  have hMR : 131072 * cU + 2048 * ((qTot + 1) * (nIO + 1)) + 131072 * cK ≤ S_R := by
    have := Nat.zero_le ((qTot + 1) * (nIO + 1)); linarith
  let Dt := bhQueryTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000
  have hexp : (2 * qTot + 3) * Dt =
      (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
      (2 * qTot + 3) * (35 * ML) + (2 * qTot + 3) * (B_orig * MO) := by
    dsimp only [Dt]; ring
  have hbht : bhQueryTD w nIO + 486 * (nIO + 1) + 1000000 ≤ 702 * (nIO + 1) := by
    dsimp only [bhQueryTD]; linarith
  have hmul1 : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) ≤
      (1404 * qTot + 2106) * (nIO + 1) := by
    calc (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000)
        ≤ (2 * qTot + 3) * (702 * (nIO + 1)) := Nat.mul_le_mul_left _ hbht
      _ = (1404 * qTot + 2106) * (nIO + 1) := by ring
  refine ⟨hDeltaLe, ?_, ?_⟩
  · rw [hMaxTS]
    have hHmax : Hmax (compNatHB nIO) Dt (2 * qTot + 1) = compNatHB nIO + (2 * qTot + 3) * Dt := rfl
    change Hmax (compNatHB nIO) Dt (2 * qTot + 1) + (48 * nIO + 9000000) ≤ S_R
    rw [hHmax, hexp]
    have hconst : compNatHB nIO + (48 * nIO + 9000000) ≤ 55 * (nIO + 1) := by
      dsimp only [compNatHB]; linarith
    have hcoef : (1404 * qTot + 2106) + 55 ≤ 2048 * (qTot + 1) := by linarith
    have hio_tight : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
        (compNatHB nIO + (48 * nIO + 9000000)) ≤ 2048 * ((qTot + 1) * (nIO + 1)) := by
      calc (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
            (compNatHB nIO + (48 * nIO + 9000000))
          ≤ (1404 * qTot + 2106) * (nIO + 1) + 55 * (nIO + 1) := Nat.add_le_add hmul1 hconst
        _ = ((1404 * qTot + 2106) + 55) * (nIO + 1) := by ring
        _ ≤ (2048 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ hcoef
        _ = 2048 * ((qTot + 1) * (nIO + 1)) := by ring
    linarith
  · have h2q : qTot + qTot + 2 ≤ 2 * qTot + 3 := by linarith
    have hMulD : (qTot + qTot + 2) *
        (bhQueryTightTD w nIO + 35 * ML + (B_orig * MO + 486 * (nIO + 1)) + 1000000) ≤
        (2 * qTot + 3) * Dt := Nat.mul_le_mul h2q hDeltaLe
    have hconst : compNatHB nIO + compNatTDF w + compNatTSF ≤ 5 * (nIO + 1) := by
      dsimp only [compNatHB, compNatTDF, compNatTSF]; linarith
    have hcoef : (1404 * qTot + 2106) + 5 ≤ 2048 * (qTot + 1) := by linarith
    have hio_tight : (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
        (compNatHB nIO + compNatTDF w + compNatTSF) ≤ 2048 * ((qTot + 1) * (nIO + 1)) := by
      calc (2 * qTot + 3) * (bhQueryTD w nIO + 486 * (nIO + 1) + 1000000) +
            (compNatHB nIO + compNatTDF w + compNatTSF)
          ≤ (1404 * qTot + 2106) * (nIO + 1) + 5 * (nIO + 1) := Nat.add_le_add hmul1 hconst
        _ = ((1404 * qTot + 2106) + 5) * (nIO + 1) := by ring
        _ ≤ (2048 * (qTot + 1)) * (nIO + 1) := Nat.mul_le_mul_right _ hcoef
        _ = 2048 * ((qTot + 1) * (nIO + 1)) := by ring
    have h35Fin : 35 * finL ≤ 35 * (123 * cU) := Nat.mul_le_mul_left 35 hFinL
    rw [hexp] at hMulD
    linarith

private theorem guardedRC2_sR_bounds_core {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (B_orig cXF qep w n : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hB : 35 * 245 + 2 * B_orig + cXF ≤ 65536)
    {I₁ : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    {O₂ : Ops (atomicSig ℓ Pt)}
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) I₁ (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt))
      .bool .bool)
    (R_orig : TwoStageCostedReduction O₂ (e2eSessionTargetIface ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hCostL : Rp'.totalCost (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) ≤
      123 * bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ)
    (hCostO_U : R_orig.totalCost (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) ≤
      bhE2ECostBudgetMin S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ)
    (hCostO_K : (R_orig.init.cost + R_orig.chDone.cost + R_orig.resume.cost +
        R_orig.finish.cost) +
      bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i) 0 *
        max R_orig.handlePre.cost R_orig.handlePost.cost +
      bhKindCounts b qStart (∑ i ∈ Finset.range qStart, qs i) 1 * 1689 ≤
      2 * bhE2ECostBudgetByKindN S b qStart (∑ i ∈ Finset.range qStart, qs i)
        (Finset.sup (Finset.range qStart) qs) qep ℓ) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let xPO := B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1)
    let xF := cXF * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
    let Δ := bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
    let Δ_tch := bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    Δ ≤ Δ_tch ∧
      Hmax (compNatHB nIO) Δ_tch (2 * qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤
        S_R ∧
      compNatHB nIO + (qTot + qTot + 2) * Δ +
        (compNatTDF w + (35 * Rp'.finish.cost + xF)) + compNatTSF ≤ S_R := by
  intro nIO qDR qInst qTot xPO xF Δ Δ_tch S_R
  exact guardedRC2_sR_bounds_scalar B_orig cXF w nIO qTot (bhKindCounts b qStart qDR 0)
    (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
    (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
    (max Rp'.handlePre.cost Rp'.handlePost.cost) Rp'.finish.cost
    (max R_orig.handlePre.cost R_orig.handlePost.cost)
    hWin.2 (two_pow_28_val_le_sessionIOBound ℓ qep n)
    (qStart_pos_qTot b qStart qDR hk) (qStart_pos_cnt0 b qStart qDR hk) hB
    ((red2_totalCost_bounds Rp' qTot).1.trans hCostL)
    ((Nat.le_add_right _ _).trans ((red2_totalCost_bounds R_orig qTot).1.trans hCostO_U))
    (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans hCostO_K)
    rfl (Nat.mul_le_mul_left cXF (Nat.min_le_left _ _)) rfl rfl le_rfl

end GuardedRC2AndBudgets

/-! ## §3. Tight `Rp'` Serializer Time Bounds (`guardedTSP`, `guardedTSR`, `guardedTSO`) -/

section GuardedSerBounds

private theorem respPair_time_le_of_shortAnsAt_inl {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (t : (BhG S ℓ).Domain) (ht : ∃ x, t = .inl x)
    (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤ 9000000 := by
  obtain ⟨kq | cq, rfl⟩ := ht
  · have hEnc := encode_bhG_range_le_of_shortAnsAt (.inl (.inl kq)) _ hSh
    have h17 : bhAnsBudgetTight S ℓ (.inl (.inl kq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt (.inl (.inl kq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht1
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; omega
  · have hEnc := encode_bhG_range_le_of_shortAnsAt (.inl (.inr cq)) _ hSh
    have h17 : bhAnsBudgetTight S ℓ (.inl (.inr cq)) = 2 ^ 17 := rfl
    rw [h17] at hEnc
    have ht1 := bhRespPairSer_tS_le S ℓ w Pt (.inl (.inr cq)) r hEnc
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    rw [hq] at ht1
    have hpow : (2 : ℕ) ^ 17 = 131072 := by norm_num
    rw [hpow] at ht1; omega

private theorem respPair_time_le_guardedTSO_of_shortAnsAt {S : Setup} {ℓ qep w n : ℕ} {Pt : Type}
    [BitCodec Pt] (t : (BhG S ℓ).Domain) (r : (e2eTargetGameCodecSat S ℓ Pt w).R.denote)
    (hSh : ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec t r)) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, r) + 5) ≤
      guardedTSO (sessionIOBound ℓ qep n) := by
  rcases t with x | ⟨i, sq⟩
  · have h := respPair_time_le_of_shortAnsAt_inl (.inl x) ⟨x, rfl⟩ r hSh
    dsimp only [guardedTSO]; omega
  · have hEnc := (encode_bhG_range_le_of_shortAnsAt (.inr ⟨i, sq⟩) _ hSh).trans
      (bhAnsBudgetTight_le_sessionIOBound S ℓ qep n (.inr ⟨i, sq⟩))
    have ht := bhRespPairSer_time_tight48_sm S ℓ w Pt (π := []) (by decide) i sq r
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    have hrdec : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).rdec =
        (e2eTargetGameCodecSat S ℓ Pt w).rdec := rfl
    rw [hq, hrdec] at ht
    have hmul := Nat.mul_le_mul_left 48 hEnc
    generalize (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) = qt at ht ⊢
    dsimp only [guardedTSO]
    omega

/-- Componentwise encoded bit-length bound `≤ capS` on `atomicSmRT` answers from `forwardExtSmC`
under `prefixLiftAnsPred ... capS`. -/
private def ExtSmRespCap (ℓ capS : ℕ) {Pt : Type} [BitCodec Pt]
    (r : (atomicSmRT ℓ Pt).denote) : Prop :=
  (BitCodec.encode r.1).length ≤ capS ∧
    (BitCodec.encode (r.2.1.map (recvResultDec (ℓ := ℓ) (Pt := Pt)))).length ≤ capS ∧
    (BitCodec.encode r.2.2).length ≤ capS

private theorem extSmRespCap_none (ℓ : ℕ) {capS : ℕ} (h1 : 1 ≤ capS) {Pt : Type} [BitCodec Pt] :
    ExtSmRespCap ℓ capS (Pt := Pt) (none, (none, none)) := by
  refine ⟨?_, ?_, ?_⟩ <;> (change ([false] : List Bool).length ≤ capS; simp; exact h1)

private theorem addOracleSigma_encode_eq' {ι₁ ι₂ : Type} {W₁ : OracleSpec ι₁} {W₂ : OracleSpec ι₂}
    [BitCodec W₁.Domain] [BitCodec W₂.Domain]
    [BitCodec (Σ q : W₁.Domain, W₁.Range q)] [BitCodec (Σ q : W₂.Domain, W₂.Range q)]
    [OracleRangeCodec W₁] [OracleRangeCodec W₂]
    (h₁ : ∀ q (r : W₁.Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : W₁.Domain, W₁.Range q') =
        BitCodec.encode q ++ @BitCodec.encode (W₁.Range q) (OracleRangeCodec.codec q) r)
    (h₂ : ∀ q (r : W₂.Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : W₂.Domain, W₂.Range q') =
        BitCodec.encode q ++ @BitCodec.encode (W₂.Range q) (OracleRangeCodec.codec q) r) :
    ∀ q (r : (W₁ + W₂).Range q),
      BitCodec.encode (⟨q, r⟩ : Σ q' : (W₁ + W₂).Domain, (W₁ + W₂).Range q') =
        BitCodec.encode q ++
          @BitCodec.encode ((W₁ + W₂).Range q) (OracleRangeCodec.codec q) r
  | .inl q, r => by
      change false :: BitCodec.encode (⟨q, r⟩ : Σ q' : W₁.Domain, W₁.Range q') =
        (false :: BitCodec.encode q) ++ @BitCodec.encode (W₁.Range q) (OracleRangeCodec.codec q) r
      rw [h₁ q r, List.cons_append]
  | .inr q, r => by
      change true :: BitCodec.encode (⟨q, r⟩ : Σ q' : W₂.Domain, W₂.Range q') =
        (true :: BitCodec.encode q) ++ @BitCodec.encode (W₂.Range q) (OracleRangeCodec.codec q) r
      rw [h₂ q r, List.cons_append]

private theorem singleOracleSigma_encode_eq' {Q R : Type} [BitCodec Q] [BitCodec R] [Inhabited R]
    (q : (Q →ₒ R).Domain) (r : (Q →ₒ R).Range q) :
    BitCodec.encode (⟨q, r⟩ : Σ q' : (Q →ₒ R).Domain, (Q →ₒ R).Range q') =
      BitCodec.encode q ++
        @BitCodec.encode ((Q →ₒ R).Range q) (OracleRangeCodec.codec q) r := rfl

private theorem sessG_sigma_encode_eq' (ℓ : ℕ) :
    ∀ (sq : (SessG ℓ).Domain) (r : (SessG ℓ).Range sq),
      BitCodec.encode (⟨sq, r⟩ : Σ q' : (SessG ℓ).Domain, (SessG ℓ).Range q') =
        BitCodec.encode sq ++
          @BitCodec.encode ((SessG ℓ).Range sq) (OracleRangeCodec.codec sq) r :=
  addOracleSigma_encode_eq'
    (addOracleSigma_encode_eq'
      (addOracleSigma_encode_eq'
        (addOracleSigma_encode_eq' singleOracleSigma_encode_eq' singleOracleSigma_encode_eq')
        singleOracleSigma_encode_eq')
      singleOracleSigma_encode_eq')
    singleOracleSigma_encode_eq'

private theorem encode_sessG_range_le_of_shortAnsAt {ℓ capS : ℕ}
    (sq : (SessG ℓ).Domain) (a : (SessG ℓ).Range sq)
    (h : ShortAnsAt (SessG ℓ) (fun _ => capS) sq a) :
    (@BitCodec.encode ((SessG ℓ).Range sq) (OracleRangeCodec.codec sq) a).length ≤ capS := by
  have h' : (BitCodec.encode (⟨sq, a⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (BitCodec.encode sq).length + capS := h
  rw [sessG_sigma_encode_eq' ℓ sq a, List.length_append] at h'
  omega

private theorem shortAnsAt_sessG_of_sum_inr {ℓ capS : ℕ} {Pt : Type} [BitCodec Pt]
    (sq : (SessG ℓ).Domain) (a : (SessG ℓ).Range sq)
    (h : ShortAnsAt (MPrimG ℓ Pt + SessG ℓ) (fun _ => capS) (.inr sq) a) :
    ShortAnsAt (SessG ℓ) (fun _ => capS) sq a := by
  have h' : (true :: BitCodec.encode (⟨sq, a⟩ : Σ q', (SessG ℓ).Range q')).length ≤
      (true :: BitCodec.encode sq).length + capS := h
  change (BitCodec.encode (⟨sq, a⟩ : Σ q', (SessG ℓ).Range q')).length ≤
    (BitCodec.encode sq).length + capS
  simp only [List.length_cons] at h'
  omega

private theorem liftC_query_of_qFree_local {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} (g : I.Tag) (e : Expr O Γ (I.dom g)) (hq : qFree tbl e = true) :
    liftC I Emb tbl stbl (.query g e) =
      .query (I := withOpQ I Emb tbl stbl) (Sum.inr (Sum.inr g)) e := by
  dsimp only [liftC]; rw [hq]; rfl

private theorem lowerPrefixOpC_query_of_qFree_local (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} (g : E2ESessionTag)
    (e : Expr (KO ℓ MP) Γ ((e2eSessionTargetIface ℓ Pt).dom g))
    (hq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true) :
    lowerPrefixOpC ℓ Pt MP w hw0 (.query g e) =
      .query (I := prefixOpIface ℓ Pt MP w hw0) (.inr (.inr g)) e :=
  liftC_query_of_qFree_local (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0)) g e hq

private theorem qFree_renExpr_local {S₀ : Sig} {O₀ : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O₀ T') {Γ₁ Γ₂ : List (Ty S₀)} {t : Ty S₀}
    (ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O₀ Γ₁ t) :
    qFree tbl (renExpr ξ e) = qFree tbl e := by
  induction e generalizing Γ₂ <;> simp [renExpr, qFree, *]

private theorem liftSessionComp_forwardExtSmC_eq_local {ℓ : ℕ} {Pt : Type}
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ₀ : List (Ty (e2eSig ℓ))}
    (sq0 : Expr (e2eOps ℓ P C K decT encT) Γ₀ smQT) :
    liftSessionComp (Pt := Pt) (forwardExtSmC sq0) =
      .caseSum (liftPfxExpr (Pt := Pt) sq0)
        (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .tr (.var .zero))
          (.ret (.pair (.var .zero) (.pair .none .none))))
        (.caseSum (.var .zero)
          (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .ch (.var .zero))
            (.ret (.pair (.var .zero) (.pair .none .none))))
          (.caseSum (.var .zero)
            (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .dl (.var .zero))
              (.ret (.pair .none (.pair (.var .zero) .none))))
            (.caseSum (.var .zero)
              (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .ij (.var .zero))
                (.ret (.pair .none (.pair (.var .zero) .none))))
              (.bind (.query (I := e2eSessionTargetIface ℓ Pt) .cr (.var .zero))
                (.ret (.pair .none (.pair .none (.var .zero)))))))) := rfl

private theorem psupp_forwardExtSm_capS {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} (h1 : 1 ≤ capS)
    {Γ₀ : List (Ty (e2eSig ℓ))}
    {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ξ : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₀) u → Var Γ' u)
    (sq0 : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ smQT)
    (hsq0 : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftPfxExpr (Pt := Pt) sq0) = true)
    {P' : Env Γ' → Prop} :
    PSuppNF ℓ Pt MP w hw0 (prefixLiftAnsPred ℓ Pt MP w hw0 capM capS) P'
      (renComp ξ (liftSessionComp (Pt := Pt) (forwardExtSmC sq0)))
      (fun _ sr => ExtSmRespCap ℓ capS sr) := by
  have hsq : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (renExpr ξ (liftPfxExpr (Pt := Pt) sq0)) =
      true :=
    (qFree_renExpr_local _ ξ _).trans hsq0
  have hNone := extSmRespCap_none ℓ h1 (Pt := Pt)
  rw [liftSessionComp_forwardExtSmC_eq_local]
  dsimp only [renComp, renExpr,
    Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen]
  unfold PSuppNF
  rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ hsq]
  refine CSuppNF.caseSum ?_ ?_
  · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .tr _ rfl]
    refine CSuppNF.bind
      (Ra := fun ρ1 y =>
        ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .tr (envHd ρ1))
          (e2eSessionAnsFwd ℓ Pt .tr (envHd ρ1) y))
      (CSuppNF.query _ _ fun ρ1 _ y hy => by
        rcases ρ1 with _ | ⟨⟨pB, m0, r0⟩, _⟩
        exact shortAnsAt_sessG_of_sum_inr _ _ hy) ?_
    rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
    refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
    rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, m0, r0⟩, _⟩⟩
    dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
    have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
    dsimp only [Expr.eval, Env.get]
    exact ⟨hL, hNone.2⟩
  · rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
    refine CSuppNF.caseSum ?_ ?_
    · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .ch _ rfl]
      refine CSuppNF.bind
        (Ra := fun ρ1 y =>
          ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .ch (envHd ρ1))
            (e2eSessionAnsFwd ℓ Pt .ch (envHd ρ1) y))
        (CSuppNF.query _ _ fun ρ1 _ y hy => by
          rcases ρ1 with _ | ⟨⟨pB, m0, m1, r0⟩, _⟩
          exact shortAnsAt_sessG_of_sum_inr _ _ hy) ?_
      rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
      refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
      rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, m0, m1, r0⟩, _⟩⟩
      dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
      have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
      dsimp only [Expr.eval, Env.get]
      exact ⟨hL, hNone.2⟩
    · rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
      refine CSuppNF.caseSum ?_ ?_
      · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .dl _ rfl]
        refine CSuppNF.bind
          (Ra := fun ρ1 y =>
            ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .dl (envHd ρ1))
              (e2eSessionAnsFwd ℓ Pt .dl (envHd ρ1) y))
          (CSuppNF.query _ _ fun ρ1 _ y hy => by
            rcases ρ1 with _ | ⟨⟨pB, c0⟩, _⟩
            exact shortAnsAt_sessG_of_sum_inr _ _ hy.1) ?_
        rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
        refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
        rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, c0⟩, _⟩⟩
        dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
        have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
        dsimp only [Expr.eval, Env.get]
        exact ⟨hNone.1, hL, hNone.2.2⟩
      · rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 _ _ _ rfl]
        refine CSuppNF.caseSum ?_ ?_
        · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .ij _ rfl]
          refine CSuppNF.bind
            (Ra := fun ρ1 y =>
              ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .ij (envHd ρ1))
                (e2eSessionAnsFwd ℓ Pt .ij (envHd ρ1) y))
            (CSuppNF.query _ _ fun ρ1 _ y hy => by
              rcases ρ1 with _ | ⟨⟨pB, c0⟩, _⟩
              exact shortAnsAt_sessG_of_sum_inr _ _ hy.1) ?_
          rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
          refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
          rcases ρ2 with _ | ⟨y, _ | ⟨⟨pB, c0⟩, _⟩⟩
          dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
          have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
          dsimp only [Expr.eval, Env.get]
          exact ⟨hNone.1, hL, hNone.2.2⟩
        · rw [lowerPrefixOpC_bind, lowerPrefixOpC_query_of_qFree_local ℓ Pt MP w hw0 .cr _ rfl]
          refine CSuppNF.bind
            (Ra := fun ρ1 y =>
              ShortAnsAt (SessG ℓ) (fun _ => capS) (e2eSessionToQ ℓ Pt .cr (envHd ρ1))
                (e2eSessionAnsFwd ℓ Pt .cr (envHd ρ1) y))
            (CSuppNF.query _ _ fun ρ1 _ y hy => by
              rcases ρ1 with _ | ⟨pB, _⟩
              exact shortAnsAt_sessG_of_sum_inr _ _ hy) ?_
          rw [lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ rfl]
          refine CSuppNF.ret _ fun ρ2 ⟨_, hS⟩ => ?_
          rcases ρ2 with _ | ⟨y, _ | ⟨pB, _⟩⟩
          dsimp only [envHd_cons, envTl_cons, e2eSessionToQ, e2eSessionAnsFwd] at hS
          have hL := encode_sessG_range_le_of_shortAnsAt _ _ hS
          dsimp only [Expr.eval, Env.get]
          exact ⟨hNone.1, hNone.2.1, hL⟩

private theorem sm_rdec_encode_len_le_of_extSmRespCap {S : Setup} {ℓ w capS : ℕ} {Pt : Type}
    [BitCodec Pt] (i : ℕ) (sq : (SessG ℓ).Domain) (r : (atomicSmRT ℓ Pt).denote)
    (hr : ExtSmRespCap ℓ capS r) :
    (@BitCodec.encode ((BhG S ℓ).Range (.inr ⟨i, sq⟩))
      (OracleRangeCodec.codec (G := BhG S ℓ) (.inr ⟨i, sq⟩))
      ((e2eTargetGameCodecSat S ℓ Pt w).rdec (.inr ⟨i, sq⟩) (.inr r))).length ≤ capS := by
  obtain ⟨h1, h2, h3⟩ := hr
  rcases sq with (((qTr | qCh) | qDl) | qIj) | qCr
  · exact h1
  · exact h1
  · exact h2
  · exact h2
  · have hid : r.2.2.map id = r.2.2 := by cases r.2.2 <;> rfl
    change (BitCodec.encode (r.2.2.map id)).length ≤ capS
    rwa [hid]

private theorem liftC_withCodec2Sat_reSampR2_handlePost_local {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt)
      (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt)
      rIn aIn aOut ch rIn2 out)
    (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0))
    (ρ : Env [R.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]) :
    let I_rs := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
    gsupp (withOpQ I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)) A0
      (wireEval (liftC I_rs (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I_rs)
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R)).handlePost) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R.handlePost) ρ) := rfl

private theorem guarded_handlePost_ans_or_extSmCap_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qTot : ℕ) (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))) (kNat : ℕ)
    {gE : Expr (atomicPureOps ℓ Pt)
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q] .bool}
    {cPost cPost0 : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))}
    {cKi : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (e2eTargetGameCodec S ℓ Pt).R (PrefixExecSigmaTy S ℓ Pt))}
    {cStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [sidT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt))}
    {cExtStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (atomicSmQT ℓ Pt),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (drvTy S ℓ Pt))}
    {cLocStep : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (atomicSmQT ℓ Pt),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (PrefixExecSigmaTy S ℓ Pt))}
    (hguard : cPost = .ite gE cPost0 (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
    (hgE : ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      gE.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
        decide (Bundle32OkProp t))
    (hgs : ∀ ρ : Env [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q],
      gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A (wireEval cPost0 ρ) =
        gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
            (.caseSum .v1
              (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
              (.ite (.eqN (.fst .v0) (.nat kNat))
                (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
                (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))))) ρ))
    (hKi : ∀ m, m < qTot → ∀ kq : KeyIndQuery S,
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ =>
          (Expr.v0 : Expr (KO ℓ MP) _ _).eval ρ = keyIndQenc kq ∧
          Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) ∧
          (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO ∧
          PrefixReach2 S ℓ nIO b qStart qTot (m + 1) ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          KindGsInv S ℓ ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)
            ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2.1)
        cKi
        (fun _ rs =>
          PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧
          KindGsInv S ℓ rs.2 ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) rs.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) rs.1))
    (hSt : ∀ m, m < qTot →
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ =>
          PrefixReach2 S ℓ nIO b qStart qTot (m + 1) ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          KindGsInv S ℓ ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ) ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)
            ((Expr.v2 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2.1)
        cStep
        (fun _ y =>
          PrefixReach2Sem S ℓ b qStart qTot m y.2 ∧
          KindGsInv S ℓ y.2 ∧
          PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) (.inl (.inr y.1))))
    (hExtCap : PSuppNF ℓ Pt MP w (hwPos hWin) A (fun _ => True) cExtStep
      (fun _ y => ExtSmRespCap ℓ nIO y.1))
    (hLoc : ∀ u, u + 1 ≤ 2 ^ 144 →
      ∀ {P : Env [.prod .nat (atomicSmQT ℓ Pt),
        PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q] → Prop},
      (∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ)) →
      (∀ ρ, P ρ → KindGsInv S ℓ ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ)) →
      PSuppNF ℓ Pt MP w (hwPos hWin) A P cLocStep
        (fun ρ y =>
          PrefixStateSem S ℓ b qStart (u + 1) y.2 ∧
          KindGsInv S ℓ y.2 ∧
          PrefixHandleAnsPost ℓ (u + 1) (.inr y.1) ∧
          y.2.1.2.2.2.2.2 = ((Expr.v1 : Expr (KO ℓ MP) _ _).eval ρ).1.2.2.2.2.2))
    {m : ℕ} (hm : m < qTot) {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hR2 : PrefixReach2 S ℓ nIO b qStart qTot (m + 1) s)
    (hGs : KindGsInv S ℓ s)
    (hRs : PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1)
    (hLen : (BitCodec.encode t).length ≤ nIO)
    (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote)
    (hrs : rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
      (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) :
    PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) rs.1 ∨
      ∃ i sq y1, t = .inr ⟨i, sq⟩ ∧ rs.1 = .inr y1 ∧ ExtSmRespCap ℓ nIO y1 := by
  have hw0 := hwPos hWin
  have hSem := ((prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR2).2.2
  subst hguard
  dsimp only [wireEval] at hrs
  cases hg : gE.eval (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hrs
    obtain rfl := mem_gsupp_pure hrs
    exact Or.inl (prefixHandleAnsPost_guard_dflt ℓ _)
  · simp only [hg, ↓reduceIte] at hrs
    have hb : Bundle32OkProp t := of_decide_eq_true ((hgE s t).symm.trans hg)
    rw [hgs, lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 .v1 _ _ rfl,
      lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 .v0 _ _ rfl,
      lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 (.eqN (.fst .v0) (.nat kNat)) _ _ rfl] at hrs
    rcases t with (kq | cq) | ⟨i, sq⟩
    · have hp : rs ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cKi)
            (.cons (keyIndQenc kq)
              (.cons (Sum.inl (keyIndQenc kq))
                (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq)))
                  .nil))))) := hrs
      exact Or.inl (hKi m hm kq _ (by exact ⟨rfl, hb, hLen, hR2, hGs, hRs⟩) rs hp).2.2.2
    · obtain ⟨sv, hsv⟩ : ∃ sv, (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inr cq)) =
          Sum.inl (Sum.inr sv) := ⟨_, rfl⟩
      rw [hsv] at hrs
      obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
        (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cStep)
          (.cons sv (.cons (Sum.inr sv) (.cons s (.cons (Sum.inl (Sum.inr sv)) .nil))))) hrs
      obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
      exact Or.inl (hSt m hm _ (by exact ⟨hR2, hGs, hRs⟩) y hy).2.2.2
    · obtain ⟨sm, hsm⟩ : ∃ sm, (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) =
          Sum.inr sm := by
        rcases sq with (((_ | _) | _) | _) | _ <;> exact ⟨_, rfl⟩
      rw [hsm] at hrs
      let ρs : Env [.prod .nat (atomicSmQT ℓ Pt), PrefixExecSigmaTy S ℓ Pt,
          (e2eTargetGameCodec S ℓ Pt).Q] :=
        .cons sm (.cons s (.cons (.inr sm) .nil))
      have hp : rs ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (Comp.ite (.eqN (.fst .v0) (.nat kNat))
            (lowerPrefixOpC ℓ Pt MP w hw0
              (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2))))))
            (lowerPrefixOpC ℓ Pt MP w hw0
              (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))))) ρs) := hrs
      dsimp only [wireEval] at hp
      split at hp
      · obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
          (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cExtStep) ρs) hp
        obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
        exact Or.inr ⟨i, sq, y.1, rfl, rfl, hExtCap ρs trivial y hy⟩
      · obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
          (oa := wireEval (lowerPrefixOpC ℓ Pt MP w hw0 cLocStep) ρs) hp
        obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
        have hLocOut := hLoc (qTot + 1 + (qTot - (m + 1))) (by omega)
          (P := fun ρ => ρ = ρs)
          (fun ρ h => by subst h; exact hSem)
          (fun ρ h => by subst h; exact hGs) ρs rfl y hy
        have huEq : qTot + 1 + (qTot - (m + 1)) + 1 = qTot + 1 + (qTot - m) := by omega
        rw [huEq] at hLocOut
        exact Or.inl hLocOut.2.2.1

/-- **Full Stage-2 `Rp'.handlePost` serializer time bound (`≤ guardedTSO nIO`) under `qcs.A`**:
covers all 5 branches (guard-false, `.ki`, `.ctl`, promoted external `.sm`, and local `.sm`). -/
theorem guarded_handlePost_ser_time_le {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {m : ℕ} (hm : m < prefixQTot b qStart qs)
    {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain}
    (hs : PrefixReach2Inv S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs)
      (PrefixCanonicalInv S ℓ b qStart) (m + 1) s)
    (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote)
    (hrs : rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      (prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
      (wireEval (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
        (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k).handlePost
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)))) :
    2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, rs.1) + 5) ≤
      guardedTSO (sessionIOBound ℓ qep n) := by
  have hw0 := hwPos hWin
  have hn1 : 1 ≤ sessionIOBound ℓ qep n := by
    have := five12_le_sessionIOBound ℓ qep n; omega
  have hu144 := two_prefixQTot_add_two_le_144 S ℓ qep w n b qStart qs hWin hW
  have huW : 2 * prefixQTot b qStart qs + 4 < 2 ^ (w - 32) :=
    two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK hWin hW
  have hMPrim : MPrimGuardOn
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)) :=
    mprimGuardOn_prefixLiftAnsPred ℓ Pt MP w hw0 _ _
  have hDisj : PrefixHandleAnsPost ℓ (Pt := Pt)
        (prefixQTot b qStart qs + 1 + (prefixQTot b qStart qs - m)) rs.1 ∨
      ∃ i sq y1, t = .inr ⟨i, sq⟩ ∧ rs.1 = .inr y1 ∧
        ExtSmRespCap ℓ (sessionIOBound ℓ qep n) y1 := by
    let b_on := onlineClampedBudget b
    let nInst := min qStart (min b_on.q_total S.N_send_tot)
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
      qStart
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).prefixRed k
    let R0_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
    let Γ0 : List (Ty (atomicSig ℓ Pt)) :=
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodec S ℓ Pt).Q]
    let KQ := keyIndQT (ℓ := ℓ) (Pt := Pt) S
    let SID := sidT (ℓ := ℓ) (Pt := Pt) S
    let SMQ : Ty (atomicSig ℓ Pt) := .prod .nat (atomicSmQT ℓ Pt)
    let cKi := prefixKiStepHaltedC subs0 b_on (Γ := KQ :: .sum KQ SID :: Γ0) .v2 .v0
    let cStep := localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart false
      (Γ := SID :: .sum KQ SID :: Γ0) .v2 .v0
    let cExtStep := extSmStepHaltedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) b_on nInst (Γ := SMQ :: Γ0)
      (.nat (min k nInst)) (.fst .v1) (.snd .v0)
    let cLocStep := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
      b_on qStart qInst qep (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0)
    have hPostEq : R_orig.handlePost =
        .caseSum .v1
          (.caseSum .v0 cKi (.bind cStep (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
          (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
            (.bind cExtStep (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
            (.bind cLocStep (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
    exact guarded_handlePost_ans_or_extSmCap_for S ℓ MP w (sessionIOBound ℓ qep n) hWin b qStart
      (prefixQTot b qStart qs) hu144
      (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)) (min k nInst)
      (gE := qEncBundle32OkPureE S ℓ Pt (σ := PrefixExecSigmaTy S ℓ Pt))
      (cPost0 := (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost)
      (cKi := cKi) (cStep := cStep) (cExtStep := cExtStep) (cLocStep := cLocStep) rfl
      (fun s0 t0 => qEncBundle32OkPureE_eval S ℓ w (σ := PrefixExecSigmaTy S ℓ Pt) s0 t0)
      (fun ρ =>
        (((gsupp_liftPureRed2_phases (W := SessG ℓ) MP R0_sat _).2.2.2.2.1 ρ).trans
          (liftC_withCodec2Sat_reSampR2_handlePost_local S ℓ MP w hw0 R_orig (AnsPred.inl _)
            ρ)).trans
          (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl _)
            (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hPostEq))
      (fun m0 hm0 kq =>
        prefixKiPostArm_kiRespLen S ℓ MP w (sessionIOBound ℓ qep n) hWin _ b qStart
          (prefixQTot b qStart qs) hMPrim m0 hm0 .v2 .v0 rfl rfl kq)
      (fun m0 hm0 =>
        prefixStartPostArm_kiRespLen S ℓ MP w (sessionIOBound ℓ qep n) hWin _ b qStart
          (prefixQTot b qStart qs) hMPrim m0 hm0 .v2 .v0 rfl rfl)
      ((extSmStepHaltedC_psupp_gen (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw0 := hw0)
          (A := prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
          (P := fun _ => True) (Q_resp := ExtSmRespCap ℓ (sessionIOBound ℓ qep n)) b_on nInst
          (.nat (min k nInst)) (.fst .v1) (.snd .v0) rfl rfl rfl (extSmRespCap_none ℓ hn1)
          (fun ξ sq0 hsq0 => psupp_forwardExtSm_capS hn1 ξ sq0 hsq0)).conseq
        (fun _ h => h) fun _ y _ hy => hy.1)
      (fun u hu {_} hS hG =>
        haltedStepLocalSm_prefixSmSem S ℓ MP qep w hWin hMPrim b qStart qInst u hu _ _ _
          rfl rfl rfl hS hG)
      hm hs.1 hs.2.1 hs.2.2.2 ht rs hrs
  rcases hDisj with hPost | ⟨i, sq, y1, rfl, hrs1, hCap⟩
  · exact respPair_time_le_guardedTSO_of_shortAnsAt t rs.1
      (bhAns_of_prefixHandleAnsPost S ℓ w _ hWin (by omega) t rs.1 hPost).1
  · rw [hrs1]
    have hLen := sm_rdec_encode_len_le_of_extSmRespCap (S := S) (w := w) i sq y1 hCap
    have ht48 := bhRespPairSer_time_tight48_sm S ℓ w Pt (π := []) (by decide) i sq (.inr y1)
    have hq : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).qenc =
        (e2eTargetGameCodecSat S ℓ Pt w).qenc := rfl
    have hrdec : (CompGameDesSer.e2eTargetGameCodecSat S ℓ Pt w).rdec =
        (e2eTargetGameCodecSat S ℓ Pt w).rdec := rfl
    rw [hq, hrdec] at ht48
    have hmul := Nat.mul_le_mul_left 48 hLen
    generalize (e2eTargetGameCodecSat S ℓ Pt w).qenc (.inr ⟨i, sq⟩) = qt at ht48 ⊢
    dsimp only [guardedTSO]
    omega

end GuardedSerBounds

/-! ## §4. General `Rp'` Chain/Honest/Kernels Assembly & `PrefixTrackAObligations` -/

section TrackAInterfaceAndCloser

private theorem haltedPurePrefixRed2Guarded_tight_size_and_nodes_le_for {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp' : Rp' = haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k) :
    Rp'.size ≤ 108000000 ∧
      compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108000000 := by
  subst hRp'
  exact haltedPurePrefixRed2Guarded_tight_size_and_nodes_le S ℓ MP qep w nIO hWin b qStart qs hk hW

end TrackAInterfaceAndCloser

/-! ## §5. Closed Unconditional `Rp'` Certificate & Zero-Binder `X25519Pt` Regime A/B Witnesses -/

section RegimeWitnesses

/-- `For`-parameterized static certificate so constructing `PrefixGuardedStaticClosedCert` never
unfolds `compNodes Rp'.phase`. -/
structure PrefixGuardedStaticClosedCertFor {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (maxCostO : ℕ)
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt))) : Prop where
  budget_ok : 2 * 35 * 123 + 2 * 22000 + 2000 ≤ 65536
  size_and_nodes_le :
    Rp'.size ≤ 108000000 ∧
      compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108000000
  sR_bounds :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let xPO := 22000 * maxCostO + 486 * (nIO + 1)
    let xF := 2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
      (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
    let Δ := bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
    let Δ_tch := bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO + 1000000
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    Δ ≤ Δ_tch ∧
      Hmax (compNatHB nIO) Δ_tch (2 * qTot + 1) +
        max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤
        S_R ∧
      compNatHB nIO + (qTot + qTot + 2) * Δ +
        (compNatTDF w + (35 * Rp'.finish.cost + xF)) + compNatTSF ≤ S_R
  post_ser_time_le :
    ∀ {m : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain},
      m < prefixQTot b qStart qs →
      PrefixReach2Inv S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs)
        (PrefixCanonicalInv S ℓ b qStart) (m + 1) s →
      (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n →
      ∀ (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote),
        rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
          (prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
          (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
        2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
          ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, rs.1) + 5) ≤
          guardedTSO (sessionIOBound ℓ qep n)

/-- Unconditional `#67` compiler/budget/serializer/`compQFit` certificate on
`Rp' := haltedPurePrefixRed2Guarded` at `(B_orig := 22000, cXF := 2000)`. -/
abbrev PrefixGuardedStaticClosedCert {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : Prop :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  PrefixGuardedStaticClosedCertFor S ℓ MP qep w n hWin b qStart qs Rp'
    (max R_orig.handlePre.cost R_orig.handlePost.cost) Rp'.handlePost

private theorem mk_prefixGuardedStaticClosedCertFor {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (maxCostO : ℕ)
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
      (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)))
    (hSz : Rp'.size ≤ 108000000 ∧
      compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108000000)
    (hSR :
      let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let xPO := 22000 * maxCostO + 486 * (nIO + 1)
      let xF := 2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
        (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
      let Δ := bhQueryTightTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO +
        1000000
      let Δ_tch := bhQueryTD w nIO + 35 * max Rp'.handlePre.cost Rp'.handlePost.cost + xPO +
        1000000
      let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
      Δ ≤ Δ_tch ∧
        Hmax (compNatHB nIO) Δ_tch (2 * qTot + 1) +
          max compNatTSI (max compNatTSC (max guardedTSR (max (guardedTSP nIO) (guardedTSO nIO)))) ≤
          S_R ∧
        compNatHB nIO + (qTot + qTot + 2) * Δ +
          (compNatTDF w + (35 * Rp'.finish.cost + xF)) + compNatTSF ≤ S_R)
    (hPost : ∀ {m : ℕ} {s : (PrefixExecSigmaTy S ℓ Pt).denote} {t : (BhG S ℓ).Domain},
      m < prefixQTot b qStart qs →
      PrefixReach2Inv S ℓ (sessionIOBound ℓ qep n) b qStart (prefixQTot b qStart qs)
        (PrefixCanonicalInv S ℓ b qStart) (m + 1) s →
      (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n →
      ∀ (rs : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)).denote),
        rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
          (prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n))
          (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))) →
        2 + 3 + (5 + (bhRespPairSer S ℓ w Pt []).time
          ((e2eTargetGameCodecSat S ℓ Pt w).qenc t, rs.1) + 5) ≤
          guardedTSO (sessionIOBound ℓ qep n)) :
    PrefixGuardedStaticClosedCertFor S ℓ MP qep w n hWin b qStart qs Rp' maxCostO cPost :=
  ⟨by decide, hSz, hSR, hPost⟩

theorem prefixGuardedStaticClosedCert {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    PrefixGuardedStaticClosedCert S ℓ MP qep w n hWin b qStart qs k :=
  mk_prefixGuardedStaticClosedCertFor S ℓ MP qep w n hWin b qStart qs _ _ _
    (haltedPurePrefixRed2Guarded_tight_size_and_nodes_le_for S ℓ MP qep w (sessionIOBound ℓ qep n)
      hWin b qStart qs hk hW _ rfl)
    (guardedRC2_sR_bounds_core S ℓ 22000 2000 qep w n hWin b qStart qs hk (by decide) _ _
      (haltedPurePrefixRed2Guarded_totalCost_le S ℓ MP qep w (hwPos hWin) b qStart qs hk)
      (redsHalted_prefixRed_totalCost_le_min (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
        MP.sp.decT MP.sp.encT b qStart qs k)
      (redsHalted_prefixRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep
        MP.sp.decT MP.sp.encT b qStart qs hk))
    (fun hm hs ht rs hrs =>
      guarded_handlePost_ser_time_le S ℓ MP qep w n hWin b qStart qs k hW hm hs ht rs hrs)

/-- **Regime A `ℓ = 999999` `X25519Pt` (`w = 64, n = 2 ^ 20, ℓ = 999999`)** closed witness
(zero binders). -/
theorem haltedPrefixGuardedClose_witness_regimeA_lmax :
    let w := 64
    let n := 2 ^ 20
    let ℓ := 999999
    let qep := 64
    let S : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b : QueryBudget := { q_ro := 8, q_roRoot := 8, q_total := 16, q_on := 16 }
    let qStart := 4
    let qs : ℕ → ℕ := fun _ => 4
    let MP : ModelPrimArgs ℓ CryptoGames.RFC7748.X25519Pt := adapterBaseMP ℓ
    RAMWordWindow w ∧
    modelWireMin ≤ n ∧
    PrefixGuardedStaticClosedCert S ℓ MP qep w n ⟨by decide, by decide⟩ b qStart qs 2 := by
  intro w n ℓ qep S b qStart qs MP
  exact ⟨⟨by decide, by decide⟩, by decide,
    prefixGuardedStaticClosedCert S ℓ MP qep w n ⟨by decide, by decide⟩ b qStart qs (by decide)
      (by
        unfold RAMWidthOK
        exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by decide)).2 (by decide)))⟩

/-- **Regime B `ℓ = 999999` `X25519Pt` (`w = 192, n = 2 ^ 130, ℓ = 999999`, no `n ≤ ramWireMax`)**
closed witness (zero binders). -/
theorem haltedPrefixGuardedClose_witness_regimeB_lmax :
    let w := 192
    let n := 2 ^ 130
    let ℓ := 999999
    let qep := 2 ^ 30
    let S : Setup :=
      { N_id := 16, N_recv := 4, N_opk := 4, N_no_opk := 4, N_send_opk := 4, N_send_no_opk := 4 }
    let b : QueryBudget := { q_ro := 64, q_roRoot := 64, q_total := 256, q_on := 256 }
    let qStart := 8
    let qs : ℕ → ℕ := fun _ => 16
    let MP : ModelPrimArgs ℓ CryptoGames.RFC7748.X25519Pt := adapterBaseMP ℓ
    RAMWordWindow w ∧
    modelWireMin ≤ n ∧
    PrefixGuardedStaticClosedCert S ℓ MP qep w n ⟨by decide, by decide⟩ b qStart qs 2 := by
  intro w n ℓ qep S b qStart qs MP
  exact ⟨⟨by decide, by decide⟩, by decide,
    prefixGuardedStaticClosedCert S ℓ MP qep w n ⟨by decide, by decide⟩ b qStart qs (by decide)
      (by
        unfold RAMWidthOK
        exact Nat.succ_le_of_lt ((Nat.log_lt_iff_lt_pow (by decide) (by decide)).2 (by decide)))⟩

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
