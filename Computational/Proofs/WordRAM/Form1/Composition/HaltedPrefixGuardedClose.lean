/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (compFullEMFInst / prefixLiftQueryCodecSpecInst in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (haltedPurePrefixRed2Guarded in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
-- proof-setup: allow-public-import (PrefixCanonicalInv / GuardedPrefixReachOK in signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSer -- proof-setup: allow-public-import guardedTDS, guardedTSP, guardedTSR, guardedTSO, guarded_handlePost_ser_time_le re-exported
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
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.Composition.WireBij
import Computational.Proofs.WordRAM.Form1.HeadlineSmallObligations
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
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
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (bhAnsBudgetTight)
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
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (PostLe60 atomicE2EOps_one_le_cost hwPos
  liftC_cost_le60 modelRawTbl_postLe60)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn e2eSessionTargetIfaceR
  liftPureRed2 prefixLiftIface prefixSampCode)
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
open CryptoVerification.E2E.Abstract (sessionIOBound)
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

export HaltedPrefixGuardedSer (guardedTDS guardedTSP guardedTSR guardedTSO
  guarded_handlePost_ser_time_le)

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

end GuardedRC2AndBudgets

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedClose
