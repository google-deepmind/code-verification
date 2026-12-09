/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExact  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.BlobLenLe  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.ByteRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPCCapsChain  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.SokD  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.InlineLitOps
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# Shared Pure-Op `OpTableOKSize`, Active-Tag `SOKD` → `dynX`, & Wide `B_orig` Residual Kit (`HaltedCompPureKit`, D1-7)

Untrusted, proofs only (`Computational/Proofs/`), shared between D1 (`HaltedKindSOKD` /
`HaltedKindRedCodeInst`) and L3 (`HaltedPrefixRedCodeInst`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer
  OracleRangeCodec RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt TwoStageRAMTransducer ansBudgetSum eqOnAnsAt
  ramTime restrictAnsAt stepFuel)
open _root_.MainSecurity.RAMBound (RAMKindBudget ramKindIO ramQueryIOK ramTime0 ramTimeK)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface Ops
  Sig TwoStageCostedReduction Ty atomicE2EOps atomicPureOps atomicSig bits consumeFirstML
  e2eKeyIndTargetIface findML anyML foldML iterM mapML prefixCtxT)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery Primitives
  QueryBounded QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded keyIndAnsBudget)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetByKindN
  bhKindCounts bhQueryKind bhTargetGameSpec e2eTargetGameCodec keyIndReductionBudget)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelStepCostMin mprimAnsBudget sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame kindWire modelRAMTime
  modelRAMTimeByKind modelWireMin prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted redsHalted_familyBounded)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (SiteW compSum)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (WireBij)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (PCCaps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl_bnd compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK RedCode compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG PhaseOKG compileRedB
  compileRedB_tFin compileRedB_tInit phaseOKG_of_genOKC phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize SiteD dynX exactX_le_dynX_size)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.InlineEncodeSessionRecord
  (atomicEncodeSessionRecordTbl atomicEncodeSessionRecordTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl_tblBnd)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_bnd0 spqrStateSplitOp spqrStateSplitOp_OK spqrStateSplitOp_genW_193
  spqrStateSplitOp_len_le spqrStateSplitOp_req_le)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs opFitsK
  wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp aExpr_sound)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR
  atomicSampCodeR_L atomicSampCodeR_R atomicSampCodeR_W atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Form1.BlobLenLe (bigW dynX_le_compSum_opCharge ioW_le_opCapL opCapL)
open Computational.Proofs.WordRAM.Form1.ByteRange (RX aExpr_calls)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  BhAnsWordWFSat KindNoHkdfChain KindNoHkdfLoop NoMPrimHkdfFree RAMPhaseMPrimWordsAt
  bhAnsBudgetTight deqOnAnsAt isSharedRoNoHkdfSafeMPrimQuery noMPrimHkdfFree_bind_iff
  noMPrimHkdfFree_map_iff noMPrimHkdfFree_pure noMPrimHkdfFree_query_bind_iff)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpGuardCap
  prefixLiftAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompiledHaltedAssembly
  (isRight_bound_of_bhTargetAdvPerInstanceBounded wireBij_impl_to_ans)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (compCostAtL
  compFullEMF_extBounds_193 concreteCompileComp_okAtL_on gen_of_concreteOn_ops
  haltedPureKindRedCd_perKind_cost_le haltedPureKindRedCd_size_and_nodes_le
  haltedPureKindRedCd_time_le_modelRAMTime_sessionIO five12_le_sessionIOBound
  nine_ell_le_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompCaps
  (isNoHkdfAtomicOp redsHalted_kindRed_noHkdf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (KindChainWithin
  KindCwCapsLe KindObsChain KindOverUnif KindReachSpec KindSimSpec KindStepRelCanon PreRelCanon
  PrefOverUnif PrefQCapsLe PrefReachSpecT PrefSimSpecT RAMPhaseMPrimCountAt haltedPureKindRedSat_eq_cd
  kindChain_exec_witness_of_dual kindChain_obs_kernel_of_red1_gen kindRedSat mpArgsOfBundle
  phaseOKG_support_of_answersIn phaseOK_support_of_answersIn prefRedSat ramPhaseHaltsStepAt_mono
  redsHalted_kindRed_unlifted_costs_le zeroStepAtZero_r)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
  (haltedKindKernel_eqOnAnsAt haltedKindResamp_spec simMPrimAdv_eq_sim)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active
  haltedPurePrefixRed2Sat nInst_succ_le_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  PrefixLiftQueryCodecSpec SpqrSplitInlineOp TwoUncoveredInlineOps extraTblOfTwoOps
  extraTblOfTwoOps_len extraTblOfTwoOps_ok extraTblOfTwoOps_req extraTblOfTwoOps_w
  fits_and_succ_le_193_of_ramWidthOK nine_ell_add_23_le_sessionIOBound queryLOn_of_queryL
  twoUncoveredOfSpqrSplit)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst ptWidth_eq_and_le)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface compKindIso
  compKindSampCode e2eActiveTag hwPos zeroStepAtZero zeroStepAtZero_kindBudget)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (ExtraPureMFTblOK prefixLiftIface
  prefixSampCode prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF
  compFullEMF_extOKOn_cap compFullTbl compOpSizeCap)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_sigma
  lawful_prefixWire_sigma)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (hio_of_scaled)
open Computational.Proofs.WordRAM.Form1.KindFuel (phaseOKG_mono ramKindBudget_two withKindFuels
  withKindFuels2)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (restrictHonest)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Form1.SokD (SOKD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length
  sessExc sessExcB sessLeafCap sessLeafLe_of_sat sessLeaf_io_le)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)

/-! ## §1. Unconditional `SpqrSplitInlineOp` (`97/97` Pure Ops) & `OpTableOKSize ... 1600 1600` -/

section PureOpTable

@[expose] def spqrSplitInlineOpInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) : SpqrSplitInlineOp ℓ Pt w where
  opSpqrSplit := spqrStateSplitOp ℓ Pt w
  okSpqrSplit := spqrStateSplitOp_OK ℓ Pt w 35 hWin.1
  reqSpqrSplit := spqrStateSplitOp_req_le ℓ Pt w
  lenSpqrSplit := spqrStateSplitOp_len_le ℓ Pt w
  wSpqrSplit := spqrStateSplitOp_genW_193 ℓ Pt hWin.1 hWin.2

@[expose] def compTwoOpsInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) : TwoUncoveredInlineOps ℓ Pt w :=
  twoUncoveredOfSpqrSplit hWin (spqrSplitInlineOpInst ℓ Pt w hWin)

@[expose] def compExtraTblInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) : InlineTbl (atomicPureOps ℓ Pt) :=
  extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)

@[expose] def compFullEMFInst (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) : ExtCode (atomicPureOps ℓ Pt) :=
  compFullEMF ℓ Pt w (compExtraTblInst ℓ Pt w hWin)

theorem compExtraTblInst_eq_orElse (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) :
    compExtraTblInst ℓ Pt w hWin =
      (atomicSpqrStateSplitTbl ℓ Pt w).orElse (atomicEncodeSessionRecordTbl ℓ Pt w) := by
  funext o; cases o <;> rfl

theorem compExtraTblInst_bnd1600 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) {N : ℕ} (hwN : w ≤ N) :
    TblBnd (compExtraTblInst ℓ Pt w hWin)
      (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v)
      7 4221 N (fun _ => 0) := by
  rw [compExtraTblInst_eq_orElse]
  exact TblBnd.orElse
    (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hWin.1 hwN (compSz ℓ Pt w) (fun _ => le_rfl))
    ((atomicEncodeSessionRecordTbl_bnd0 ℓ Pt w ((by decide : 15 ≤ 64).trans (hWin.1.trans hwN))
      hwN (compSz ℓ Pt w) (fun _ => le_rfl)).mono
      (fun _ _ => by omega) le_rfl le_rfl (fun _ => le_rfl))

theorem compFullEMFInst_opTableOKSize (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) :
    OpTableOKSize (compFullEMFInst ℓ Pt w hWin).opX (fun _ => True) 1600 1600
      (compSz ℓ Pt w) := by
  have hw64 := hWin.1
  have h15 : 15 ≤ w := by omega
  let X1600 : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ :=
    fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v
  let Lcap := max 4221 (4 * ((9 * compOpSizeCap + 1) / 64) + 14)
  let Wcap : AtomicPureOp → ℕ := fun o => 88 + 770 * (atomicPureOps ℓ Pt).cost o
  have hAll : TblBnd (compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin)) X1600 7 Lcap w Wcap :=
    TblBnd.orElse (TblBnd.orElse
      ((compMFTbl_bnd ℓ Pt w hw64 h15 le_rfl).mono
        (fun _ _ => by dsimp only [X1600]; omega) le_rfl (Nat.le_max_left _ _) (fun _ => le_rfl))
      ((atomicLitTbl_tblBnd ℓ Pt w compOpSizeCap hw64 h15 (compSz ℓ Pt w)).mono
        (fun _ _ => by dsimp only [X1600]; omega) le_rfl (Nat.le_max_right _ _)
        (fun _ => by dsimp only [Wcap]; omega)))
      ((compExtraTblInst_bnd1600 ℓ Pt w hWin le_rfl).mono
        (fun _ _ => le_rfl) le_rfl (Nat.le_max_left _ _) (fun _ => Nat.zero_le _))
  have hLoop : OpTableOKSize (loopBase (atomicPureOps ℓ Pt)).opX (fun _ => True) 1600 1600 (compSz ℓ Pt w) :=
    fun _ _ _ => Nat.zero_le _
  exact fun o _ x => withInlineE_opTableOKSize (loopBase (atomicPureOps ℓ Pt))
    (compFullTbl ℓ Pt w (compExtraTblInst ℓ Pt w hWin)) hLoop hAll o (Or.inr trivial) x

end PureOpTable

/-! ## §2. Active-Tag `gsupp` Finiteness, `compXB_exactX_on`, `compPureGateHooks`, & `dynX` Bounds -/

section ActiveTagDynX

@[expose] def activeAnsPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (U : I.Tag → Prop) (A : AnsPred I) : AnsPred I := fun g x y => U g ∧ A g x y

@[expose] def AllWireQueriesIn {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (U : I.Tag → Prop) {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True)
    (fun q _ r => match q with | .inl _ => ∀ u, r u | .inr gx => U gx.1 ∧ ∀ y, r y) oa

private theorem allWireQueriesIn_bind {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {ob : α → OracleComp (unifSpec + wireSpec I) β} (ha : AllWireQueriesIn U oa)
    (hb : ∀ a, AllWireQueriesIn U (ob a)) : AllWireQueriesIn U (oa >>= ob) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using hb a
  | query_bind t _ ih =>
    simp only [AllWireQueriesIn, construct_query_bind] at ha
    rw [bind_assoc]; simp only [AllWireQueriesIn, construct_query_bind]
    rcases t with _ | _
    · exact fun v => ih v (ha v)
    · exact ⟨ha.1, fun y => ih y (ha.2 y)⟩

private theorem allWireQueriesIn_coins {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (U : I.Tag → Prop) {α : Type} (p : ProbComp α) :
    AllWireQueriesIn U (simulateQ (wireCoins I) p) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [AllWireQueriesIn]
  | query_bind u _ ih =>
    rw [simulateQ_query_bind]
    refine allWireQueriesIn_bind ?_ ih
    change AllWireQueriesIn U (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= pure)
    simp only [AllWireQueriesIn, construct_query_bind]; exact fun _ => trivial

private theorem allWireQueriesIn_iterM {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α : Type} {f : α → OracleComp (unifSpec + wireSpec I) α}
    (hf : ∀ a, AllWireQueriesIn U (f a)) : ∀ (n : ℕ) (a : α), AllWireQueriesIn U (iterM f n a)
  | 0, _ => by simp [iterM, AllWireQueriesIn]
  | n + 1, a => allWireQueriesIn_bind (hf a) (allWireQueriesIn_iterM hf n)

private theorem allWireQueriesIn_findML {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool}
    (hp : ∀ x, AllWireQueriesIn U (p x)) : ∀ xs : List α, AllWireQueriesIn U (findML p xs)
  | [] => by simp [findML, AllWireQueriesIn]
  | x :: xs => allWireQueriesIn_bind (hp x) fun b => by
      cases b <;> [exact allWireQueriesIn_findML hp xs; simp [AllWireQueriesIn]]

private theorem allWireQueriesIn_anyML {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α : Type} {p : α → OracleComp (unifSpec + wireSpec I) Bool}
    (hp : ∀ x, AllWireQueriesIn U (p x)) : ∀ xs : List α, AllWireQueriesIn U (anyML p xs)
  | [] => by simp [anyML, AllWireQueriesIn]
  | x :: xs => allWireQueriesIn_bind (hp x) fun b => by
      cases b <;> [exact allWireQueriesIn_anyML hp xs; simp [AllWireQueriesIn]]

private theorem allWireQueriesIn_mapML {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α β : Type} {f : α → OracleComp (unifSpec + wireSpec I) β}
    (hf : ∀ x, AllWireQueriesIn U (f x)) : ∀ xs : List α, AllWireQueriesIn U (mapML f xs)
  | [] => by simp [mapML, AllWireQueriesIn]
  | x :: xs => allWireQueriesIn_bind (hf x) fun _ =>
      allWireQueriesIn_bind (allWireQueriesIn_mapML hf xs) fun _ => by simp [AllWireQueriesIn]

private theorem allWireQueriesIn_consumeFirstML {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} {α : Type}
    {p : α → OracleComp (unifSpec + wireSpec I) Bool} (mk : α → α)
    (hp : ∀ x, AllWireQueriesIn U (p x)) :
    ∀ xs : List α, AllWireQueriesIn U (consumeFirstML p mk xs)
  | [] => by simp [consumeFirstML, AllWireQueriesIn]
  | x :: xs => allWireQueriesIn_bind (hp x) fun b => by
      cases b
      · exact allWireQueriesIn_bind (allWireQueriesIn_consumeFirstML mk hp xs) fun _ => by
          simp [AllWireQueriesIn]
      · simp [AllWireQueriesIn]

private theorem allWireQueriesIn_foldML {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {α β : Type} {f : α → β → OracleComp (unifSpec + wireSpec I) β}
    (hf : ∀ x acc, AllWireQueriesIn U (f x acc)) :
    ∀ (xs : List α) (acc : β), AllWireQueriesIn U (foldML f acc xs)
  | [], _ => by simp [foldML, AllWireQueriesIn]
  | x :: xs, acc => allWireQueriesIn_bind (hf x acc) (allWireQueriesIn_foldML hf xs)

theorem wireEval_allWireQueriesIn {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → AllWireQueriesIn U (wireEval cm ρ)
  | _, _, .ret _, _, _ => by simp [wireEval, AllWireQueriesIn]
  | _, _, .bind c k, ρ, h =>
      allWireQueriesIn_bind (wireEval_allWireQueriesIn c ρ h.1)
        (fun x => wireEval_allWireQueriesIn k (.cons x ρ) h.2)
  | _, _, .ite _ c d, ρ, h => by
      dsimp only [wireEval]; split
      · exact wireEval_allWireQueriesIn c ρ h.1
      · exact wireEval_allWireQueriesIn d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by
      dsimp only [wireEval]
      cases e.eval ρ with
      | none => exact wireEval_allWireQueriesIn n ρ h.1
      | some x => exact wireEval_allWireQueriesIn s (.cons x ρ) h.2
  | _, _, .caseSum e l r, ρ, h => by
      dsimp only [wireEval]
      cases e.eval ρ with
      | inl x => exact wireEval_allWireQueriesIn l (.cons x ρ) h.1
      | inr y => exact wireEval_allWireQueriesIn r (.cons y ρ) h.2
  | _, _, .sample _ _, _, _ => allWireQueriesIn_coins U _
  | _, _, .query g e, ρ, hg => by
      dsimp only [wireEval]
      change AllWireQueriesIn U (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, e.eval ρ⟩)) >>= pure)
      simp only [AllWireQueriesIn, construct_query_bind]; exact ⟨hg, fun _ => trivial⟩
  | _, _, .iter n e body, ρ, hb =>
      allWireQueriesIn_iterM (fun a => wireEval_allWireQueriesIn body (.cons a ρ) hb) n (e.eval ρ)
  | _, _, .findM _ _ p, ρ, hp =>
      allWireQueriesIn_findML (fun x => wireEval_allWireQueriesIn p (.cons x ρ) hp) _
  | _, _, .anyM _ _ p, ρ, hp =>
      allWireQueriesIn_anyML (fun x => wireEval_allWireQueriesIn p (.cons x ρ) hp) _
  | _, _, .mapM _ _ f, ρ, hf =>
      allWireQueriesIn_mapML (fun x => wireEval_allWireQueriesIn f (.cons x ρ) hf) _
  | _, _, .consumeFirstM _ _ p mk, ρ, hp =>
      allWireQueriesIn_consumeFirstML (fun x => mk.eval (.cons x ρ))
        (fun x => wireEval_allWireQueriesIn p (.cons x ρ) hp) _
  | _, _, .foldM _ _ z f, ρ, hf =>
      allWireQueriesIn_foldML (fun x acc => wireEval_allWireQueriesIn f (.cons x (.cons acc ρ)) hf)
        _ (z.eval ρ)

private theorem run_ansGuard_eq_activeAnsPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) (hoa : AllWireQueriesIn U oa) :
    (simulateQ (ansGuard I A) oa).run = (simulateQ (ansGuard I (activeAnsPred U A)) oa).run := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t _ ih =>
    simp only [AllWireQueriesIn, construct_query_bind] at hoa
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
      OptionT.run_bind]
    rcases t with _ | ⟨g, x⟩
    · exact bind_congr fun o => by cases o with | none => rfl | some v => exact ih v (hoa v)
    · rw [show ansGuard I A (.inr ⟨g, x⟩) = ansGuard I (activeAnsPred U A) (.inr ⟨g, x⟩) by
        simp only [ansGuard, activeAnsPred, hoa.1, true_and]]
      exact bind_congr fun o => by cases o with | none => rfl | some y => exact ih y (hoa.2 y)

theorem gsupp_eq_activeAnsPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} (A : AnsPred I) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) (hoa : AllWireQueriesIn U oa) :
    gsupp I A oa = gsupp I (activeAnsPred U A) oa := by
  simp only [gsupp, run_ansGuard_eq_activeAnsPred A oa hoa]

theorem gsuppFiniteAll_activeAnsPred {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {U : I.Tag → Prop} {A : AnsPred I} (hA : ∀ g, U g → ∀ x, { y | A g x y }.Finite) :
    GsuppFiniteAll I (activeAnsPred U A) :=
  gsupp_finite_of_ansFinite (activeAnsPred U A) fun g x => by
    by_cases hg : U g
    · exact (hA g hg x).subset fun _ h => h.2
    · convert Set.finite_empty; ext y; simp [activeAnsPred, hg]

theorem exactX_eq_activeAnsPred {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → exactX A E EC cm ρ = exactX (activeAnsPred U A) E EC cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .bind c k, ρ, h => by
      simp only [exactX, exactX_eq_activeAnsPred A E EC c ρ h.1,
        gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ h.1)]
      exact congrArg _ (congrArg sSup
        (Set.image_congr fun x _ => exactX_eq_activeAnsPred A E EC k (.cons x ρ) h.2))
  | _, _, .ite _ c d, ρ, h => by
      simp only [exactX]; congr 1; split
      · exact exactX_eq_activeAnsPred A E EC c ρ h.1
      · exact exactX_eq_activeAnsPred A E EC d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by
      simp only [exactX]
      cases e.eval ρ with
      | none => simp only [Option.elim, exactX_eq_activeAnsPred A E EC n ρ h.1]
      | some v => simp only [Option.elim, exactX_eq_activeAnsPred A E EC s (.cons v ρ) h.2]
  | _, _, .caseSum e l r, ρ, h => by
      simp only [exactX]
      cases e.eval ρ with
      | inl a => simp only [Sum.elim, exactX_eq_activeAnsPred A E EC l (.cons a ρ) h.1]
      | inr b => simp only [Sum.elim, exactX_eq_activeAnsPred A E EC r (.cons b ρ) h.2]
  | _, _, .iter _ e body, ρ, hb => by
      simp only [exactX]; congr 2; refine congrArg sSup ?_; ext v
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun a => ?_
      rw [gsupp_eq_activeAnsPred A _
          (allWireQueriesIn_iterM (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hb)
            k (e.eval ρ)),
        exactX_eq_activeAnsPred A E EC body (.cons a ρ) hb]
  | _, _, .findM _ _ p, ρ, hp | _, _, .anyM _ _ p, ρ, hp | _, _, .mapM _ _ p, ρ, hp => by
      simp only [exactX]; congr 1
      unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX; congr 1
      exact List.map_congr_left fun x _ => exactX_eq_activeAnsPred A E EC p (.cons x ρ) hp
  | _, _, .consumeFirstM _ _ p mk, ρ, hp => by
      simp only [exactX]; congr 1
      unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX; congr 1
      exact List.map_congr_left fun x _ =>
        congrArg (· + exprExtra E mk (.cons x ρ)) (exactX_eq_activeAnsPred A E EC p (.cons x ρ) hp)
  | _, _, .foldM _ l z f, ρ, hf => by
      simp only [exactX]; congr 2; refine congrArg sSup ?_; ext v
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
        and_congr_right fun _ => exists_congr fun acc => ?_
      rw [gsupp_eq_activeAnsPred A _
          (allWireQueriesIn_foldML
            (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hf)
            ((l.eval ρ).take k) (z.eval ρ)),
        exactX_eq_activeAnsPred A E EC f (.cons x (.cons acc ρ)) hf]

theorem dynX_eq_activeAnsPred {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) (W : SiteD O I) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → dynX A W cm ρ = dynX (activeAnsPred U A) W cm ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ => rfl
  | _, _, .bind c k, ρ, h => by
      simp only [dynX, dynX_eq_activeAnsPred A W c ρ h.1,
        gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ h.1)]
      exact congrArg _ (congrArg sSup
        (Set.image_congr fun x _ => dynX_eq_activeAnsPred A W k (.cons x ρ) h.2))
  | _, _, .ite _ c d, ρ, h => by
      simp only [dynX]; congr 1; split
      · exact dynX_eq_activeAnsPred A W c ρ h.1
      · exact dynX_eq_activeAnsPred A W d ρ h.2
  | _, _, .caseOpt e n s, ρ, h => by
      simp only [dynX]
      cases e.eval ρ with
      | none => simp only [Option.elim, dynX_eq_activeAnsPred A W n ρ h.1]
      | some v => simp only [Option.elim, dynX_eq_activeAnsPred A W s (.cons v ρ) h.2]
  | _, _, .caseSum e l r, ρ, h => by
      simp only [dynX]
      cases e.eval ρ with
      | inl a => simp only [Sum.elim, dynX_eq_activeAnsPred A W l (.cons a ρ) h.1]
      | inr b => simp only [Sum.elim, dynX_eq_activeAnsPred A W r (.cons b ρ) h.2]
  | _, _, .iter _ e body, ρ, hb => by
      simp only [dynX]; congr 2; refine congrArg sSup ?_; ext v
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun a => ?_
      rw [gsupp_eq_activeAnsPred A _
          (allWireQueriesIn_iterM (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hb)
            k (e.eval ρ)),
        dynX_eq_activeAnsPred A W body (.cons a ρ) hb]
  | _, _, .findM _ _ p, ρ, hp | _, _, .anyM _ _ p, ρ, hp | _, _, .mapM _ _ p, ρ, hp => by
      simp only [dynX]; congr 1
      unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX; congr 1
      exact List.map_congr_left fun x _ => dynX_eq_activeAnsPred A W p (.cons x ρ) hp
  | _, _, .consumeFirstM _ _ p mk, ρ, hp => by
      simp only [dynX]; congr 1
      unfold Computational.Proofs.WordRAM.Compile.ExprCompile.loopX; congr 1
      exact List.map_congr_left fun x _ =>
        congrArg (· + exprWork W.f mk (.cons x ρ)) (dynX_eq_activeAnsPred A W p (.cons x ρ) hp)
  | _, _, .foldM _ l z f, ρ, hf => by
      simp only [dynX]; congr 2; refine congrArg sSup ?_; ext v
      refine exists_congr fun k => and_congr_right fun _ => exists_congr fun x =>
        and_congr_right fun _ => exists_congr fun acc => ?_
      rw [gsupp_eq_activeAnsPred A _
          (allWireQueriesIn_foldML
            (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hf)
            ((l.eval ρ).take k) (z.eval ρ)),
        dynX_eq_activeAnsPred A W f (.cons x (.cons acc ρ)) hf]

theorem sitesOK_iff_activeAnsPred {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I)
    (R : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ),
      QueriesIn U cm → (SitesOK A R cm ρ ↔ SitesOK (activeAnsPred U A) R cm ρ)
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ | _, _, .query _ _, _, _ => Iff.rfl
  | _, _, .bind c k, ρ, h => by
      simp only [SitesOK, gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ h.1)]
      exact and_congr (sitesOK_iff_activeAnsPred A R c ρ h.1)
        (forall_congr' fun x => imp_congr_right fun _ =>
          sitesOK_iff_activeAnsPred A R k (.cons x ρ) h.2)
  | _, _, .ite _ c d, ρ, h => by
      simp only [SitesOK]
      exact and_congr_right fun _ => and_congr
        (imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R c ρ h.1)
        (imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R d ρ h.2)
  | _, _, .caseOpt e n s, ρ, h => by
      simp only [SitesOK]; refine and_congr_right fun _ => ?_
      cases e.eval ρ with
      | none => exact sitesOK_iff_activeAnsPred A R n ρ h.1
      | some v => exact sitesOK_iff_activeAnsPred A R s (.cons v ρ) h.2
  | _, _, .caseSum e l r, ρ, h => by
      simp only [SitesOK]; refine and_congr_right fun _ => ?_
      cases e.eval ρ with
      | inl a => exact sitesOK_iff_activeAnsPred A R l (.cons a ρ) h.1
      | inr b => exact sitesOK_iff_activeAnsPred A R r (.cons b ρ) h.2
  | _, _, .iter _ e body, ρ, hb => by
      simp only [SitesOK]
      refine and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ =>
        forall_congr' fun a => ?_
      rw [gsupp_eq_activeAnsPred A _
        (allWireQueriesIn_iterM (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hb)
          k (e.eval ρ))]
      exact imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R body (.cons a ρ) hb
  | _, _, .findM _ _ p, ρ, hp | _, _, .anyM _ _ p, ρ, hp | _, _, .mapM _ _ p, ρ, hp => by
      simp only [SitesOK]
      exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
        sitesOK_iff_activeAnsPred A R p (.cons x ρ) hp
  | _, _, .consumeFirstM _ _ p _, ρ, hp => by
      simp only [SitesOK]
      exact and_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
        and_congr_left fun _ => sitesOK_iff_activeAnsPred A R p (.cons x ρ) hp
  | _, _, .foldM _ l z f, ρ, hf => by
      simp only [SitesOK]
      refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun k =>
        imp_congr_right fun _ => forall_congr' fun x => imp_congr_right fun _ =>
        forall_congr' fun acc => ?_
      rw [gsupp_eq_activeAnsPred A _
        (allWireQueriesIn_foldML
          (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hf)
          ((l.eval ρ).take k) (z.eval ρ))]
      exact imp_congr_right fun _ => sitesOK_iff_activeAnsPred A R f (.cons x (.cons acc ρ)) hf

theorem compXB_of_activeAnsPred {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hU : QueriesIn U cm) (h : CompXB (activeAnsPred U A) E EC cm X) : CompXB A E EC cm X := by
  induction h with
  | ret e X' hle => exact .ret e X' hle
  | bind c k X₁ X₂ X' _ _ hle ih1 ih2 =>
      exact .bind c k X₁ X₂ X' (ih1 hU.1) (ih2 hU.2) fun ρ =>
        ⟨(hle ρ).1, fun x hx => (hle ρ).2 x (by
          rwa [← gsupp_eq_activeAnsPred A (wireEval c ρ) (wireEval_allWireQueriesIn c ρ hU.1)])⟩
  | ite b c d X₁ X₂ X' _ _ hle ih1 ih2 => exact .ite b c d X₁ X₂ X' (ih1 hU.1) (ih2 hU.2) hle
  | caseOpt e n s X₁ X₂ X' _ _ hle ih1 ih2 =>
      exact .caseOpt e n s X₁ X₂ X' (ih1 hU.1) (ih2 hU.2) hle
  | caseSum e l r X₁ X₂ X' _ _ hle ih1 ih2 =>
      exact .caseSum e l r X₁ X₂ X' (ih1 hU.1) (ih2 hU.2) hle
  | sample s e X' hle => exact .sample s e X' hle
  | query g e X' hle => exact .query g e X' hle
  | iter n e body Xb Y X' _ hsup hle ih =>
      exact .iter n e body Xb Y X' (ih hU) (fun ρ k hk a ha => hsup ρ k hk a (by
        rwa [← gsupp_eq_activeAnsPred A _
          (allWireQueriesIn_iterM (fun a' => wireEval_allWireQueriesIn body (.cons a' ρ) hU)
            k (e.eval ρ))])) hle
  | findM K l p Xp X' _ hle ih => exact .findM K l p Xp X' (ih hU) hle
  | anyM K l p Xp X' _ hle ih => exact .anyM K l p Xp X' (ih hU) hle
  | mapM K l f Xf X' _ hle ih => exact .mapM K l f Xf X' (ih hU) hle
  | consumeFirstM K l p mk Xp X' _ hle ih => exact .consumeFirstM K l p mk Xp X' (ih hU) hle
  | foldM K l z f Xf Y X' _ hsup hle ih =>
      exact .foldM K l z f Xf Y X' (ih hU) (fun ρ k hk x hx acc ha => hsup ρ k hk x hx acc (by
        rwa [← gsupp_eq_activeAnsPred A _
          (allWireQueriesIn_foldML
            (fun x' acc' => wireEval_allWireQueriesIn f (.cons x' (.cons acc' ρ)) hU)
            ((l.eval ρ).take k) (z.eval ρ))])) hle

theorem compXB_exactX_on {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hA : ∀ g, U g → ∀ x, { y | A g x y }.Finite) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (hU : QueriesIn U cm) : CompXB A E EC cm (exactX A E EC cm) := by
  rw [show exactX A E EC cm = exactX (activeAnsPred U A) E EC cm from
    funext fun ρ => exactX_eq_activeAnsPred A E EC cm ρ hU]
  exact compXB_of_activeAnsPred hU
    (compXB_exactX (activeAnsPred U A) E EC (gsuppFiniteAll_activeAnsPred hA) cm)

theorem exactX_le_dynX_size_on {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {U : I.Tag → Prop} (A : AnsPred I) (E : ExtCode O) (EC : ExtCodeC O I)
    (hA : ∀ g, U g → ∀ x, { y | A g x y }.Finite) {P : O.Op → Prop} {κc κw : ℕ}
    {sz : (o : O.Op) → (O.dom o).denote → ℕ} (hop : OpTableOKSize E.opX P κc κw sz)
    (ws : (s : I.smp.Samp) → (I.smp.sDom s).denote → ℕ)
    (wq : (g : I.Tag) → (I.dom g).denote → ℕ)
    (R : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → Prop)
    (hP : ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      R e ρ → ExprCalls (fun o _ => P o) e ρ)
    (hsc : ∀ s {Γ : List (Ty S₀)} (e : Expr O Γ (I.smp.sDom s)) (ρ : Env Γ),
      R e ρ → EC.sampX s (e.eval ρ) ≤ ws s (e.eval ρ))
    (hqc : ∀ g {Γ : List (Ty S₀)} (e : Expr O Γ (I.dom g)) (ρ : Env Γ),
      R e ρ → EC.queryX g (e.eval ρ) ≤ wq g (e.eval ρ))
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (hU : QueriesIn U cm) (ρ : Env Γ)
    (hR : SitesOK A R cm ρ) :
    exactX A E EC cm ρ ≤ dynX A (SiteD.ofSize κc κw sz ws wq) cm ρ := by
  rw [exactX_eq_activeAnsPred A E EC cm ρ hU, dynX_eq_activeAnsPred A _ cm ρ hU]
  exact exactX_le_dynX_size (activeAnsPred U A) E EC (gsuppFiniteAll_activeAnsPred hA)
    hop ws wq R hP hsc hqc cm ρ ((sitesOK_iff_activeAnsPred A R cm ρ hU).1 hR)

theorem finite_of_wireBij_shortAnsAt {S₀ : Sig} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (hSigma : LawfulBitCodec (Σ q : W.Domain, W.Range q)) {J : Iface S₀ (unifSpec + W)}
    (B : WireBij W J) (b : W.Domain → ℕ) (g : J.Tag) (x : (J.dom g).denote)
    (P : (J.cod g).denote → Prop)
    (hShort : ∀ y, P y → ShortAnsAt W b (B.toQ g x) (B.ansFwd g x y)) : { y | P y }.Finite := by
  let q := B.toQ g x
  let N := (BitCodec.encode q).length + b q
  let φ : (J.cod g).denote → List Bool :=
    fun y => BitCodec.encode (⟨q, B.ansFwd g x y⟩ : Σ q' : W.Domain, W.Range q')
  have hinj : Function.Injective φ := fun y₁ y₂ hEq => by
    have hd1 := hSigma ⟨q, B.ansFwd g x y₁⟩ []
    have hd2 := hSigma ⟨q, B.ansFwd g x y₂⟩ []
    simp only [List.append_nil] at hd1 hd2
    have hDec := congrArg (BitCodec.decode (α := Σ q' : W.Domain, W.Range q')) hEq
    rw [hd1, hd2] at hDec
    have hfwd : B.ansFwd g x y₁ = B.ansFwd g x y₂ :=
      eq_of_heq (Sigma.mk.inj_iff.1 (Prod.mk.inj (Option.some.inj hDec)).1).2
    rw [← B.back_fwd g x y₁, hfwd, B.back_fwd g x y₂]
  exact ((List.finite_length_le Bool N).preimage hinj.injOn).subset fun y hy => hShort y hy

theorem compKindAnsPred_active_finite {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) :
    ∀ g, e2eActiveTag g → ∀ x, { y | compKindAnsPred S ℓ Pt MP w hw cap g x y }.Finite := by
  have hSig := lawful_kindWire_sigma S ℓ Pt hLaw
  let B := compKindBij S ℓ Pt MP w hw
  intro g hg x; rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => e2eOpGuardCap ℓ o)
      (.inl (.inl ⟨o, ho⟩)) x _ fun _ h => h hg
  · nomatch s
  · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => cap)
      (.inl (.inr (.inr .keyInd))) x _ fun _ h => h
  · exact False.elim hg

theorem prefixLiftAnsPred_active_finite {ℓ w capM capS : ℕ} {Pt : Type} [BitCodec Pt]
    (hLaw : LawfulBitCodec Pt) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) :
    ∀ g, e2eActiveTag g → ∀ x,
      { y | prefixLiftAnsPred ℓ Pt MP w hw0 capM capS g x y }.Finite := by
  have hSig := lawful_prefixWire_sigma ℓ Pt hLaw
  let B := prefixWireBij ℓ Pt MP w hw0
  intro g hg x; rcases g with (⟨o, ho⟩ | (s | gS)) | _
  · exact finite_of_wireBij_shortAnsAt hSig B (fun _ => e2eOpGuardCap ℓ o)
      (.inl (.inl ⟨o, ho⟩)) x _ fun _ h => h hg
  · nomatch s
  · cases gS <;>
      exact finite_of_wireBij_shortAnsAt hSig B (fun _ => capS) _ x _
        (by intro _ h; first | exact h | exact h.1)
  · exact False.elim hg

@[expose] def compPureCallExc {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (o : AtomicPureOp)
    (s : Shp ((atomicPureOps ℓ Pt).dom o)) : ℕ :=
  match o, s with
  | .bytesEq m₁ m₂, s' =>
      min (sessExcB L G (.bytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.bytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | .pbytesEq m₁ m₂, s' =>
      min (sessExcB L G (.pbytes m₁) (show (ℕ × ℕ) × (ℕ × ℕ) from s').1)
          (sessExcB L G (.pbytes m₂) (show (ℕ × ℕ) × (ℕ × ℕ) from s').2)
  | o', s' => sessExc L G Nb K _ s' + sessExc L G Nb K _ (H.opShp o' s')

@[expose] def compPureGateHooks {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (w L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) : OpHooks (atomicPureOps ℓ Pt) where
  opShp := H.opShp
  opIo o s := H.opIo o s + 2 ^ w * compPureCallExc L G Nb K H o s

theorem compPureGateHooks_sound {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (w L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt)) :
    (compPureGateHooks w L G Nb K H).Sound (aEnc ℓ Pt) :=
  fun o s x hx => let ⟨h1, h2⟩ := hH o s x hx; ⟨h1, h2.trans (Nat.le_add_right _ _)⟩

@[expose] def compPureCw (ℓ : ℕ) (Pt : Type) (L G Nb K : ℕ) (o : AtomicPureOp) : ℕ :=
  1600 * ((atomicPureOps ℓ Pt).cost o + opCapL (atomicPureOps ℓ Pt) (sessLeafCap ℓ L G) Nb K o)

private theorem compPureCallExc_zero_of_fits {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (w L G Nb K : ℕ) (hw : 0 < w) (H : OpHooks (atomicPureOps ℓ Pt))
    (o : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom o))
    (hf : Fits w (opFitsK * w * ((compPureGateHooks w L G Nb K H).opIo o s + 1))) :
    compPureCallExc L G Nb K H o s = 0 := by
  have hf' : opFitsK * w * (H.opIo o s + 2 ^ w * compPureCallExc L G Nb K H o s + 1) < 2 ^ w := hf
  rcases Nat.eq_zero_or_pos (compPureCallExc L G Nb K H o s) with h0 | hpos
  · exact h0
  · have := Nat.le_mul_of_pos_right (2 ^ w) hpos
    have := Nat.le_mul_of_pos_left (H.opIo o s + 2 ^ w * compPureCallExc L G Nb K H o s + 1)
      (Nat.mul_pos (by decide : 0 < opFitsK) hw)
    omega

private theorem blob_le_of_exc_zero' (L n w s1 s2 : ℕ) (hw : 0 < w)
    (hb : (n + w - 1) / w ≤ s1) (he : 9 * n + 1 ≤ s2)
    (hx : min (w * s1 - L) (s2 - (9 * L + 1)) = 0) : n ≤ L := by
  have := Nat.div_add_mod (n + w - 1) w
  have := Nat.mod_lt (n + w - 1) hw
  have := Nat.mul_le_mul_left w hb
  rcases Nat.min_eq_zero_iff.mp hx with h | h <;> omega

private theorem bytesEq_div_le {w L a b : ℕ} (hw64 : 64 ≤ w) (hmin : min a b ≤ L) :
    min a b / w + 1 ≤ (L + 31) / 32 + 1 := by
  have h1 := Nat.div_le_div_right (c := w) hmin
  have h2 := Nat.div_le_div_left hw64 (by norm_num : 0 < 64) (a := L)
  have h3 := (Nat.div_le_div_left (by norm_num : 32 ≤ 64) (by norm_num : 0 < 32) (a := L)).trans
    (Nat.div_le_div_right (by omega : L ≤ L + 31))
  omega

private theorem atomicPureOp_eq_or_other (o : AtomicPureOp) :
    (∃ m₁ m₂, o = .bytesEq m₁ m₂) ∨ (∃ m₁ m₂, o = .pbytesEq m₁ m₂) ∨
      ((∀ m₁ m₂, o ≠ .bytesEq m₁ m₂) ∧ (∀ m₁ m₂, o ≠ .pbytesEq m₁ m₂)) := by
  cases o with
  | bytesEq m₁ m₂ => exact Or.inl ⟨m₁, m₂, rfl⟩
  | pbytesEq m₁ m₂ => exact Or.inr (Or.inl ⟨m₁, m₂, rfl⟩)
  | _ => exact Or.inr (Or.inr ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩)

private theorem compPureCallExc_other {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (o : AtomicPureOp)
    (s : Shp ((atomicPureOps ℓ Pt).dom o))
    (h1 : ∀ m₁ m₂, o ≠ .bytesEq m₁ m₂) (h2 : ∀ m₁ m₂, o ≠ .pbytesEq m₁ m₂) :
    compPureCallExc L G Nb K H o s = sessExc L G Nb K _ s + sessExc L G Nb K _ (H.opShp o s) := by
  cases o with
  | bytesEq m₁ m₂ => exact absurd rfl (h1 m₁ m₂)
  | pbytesEq m₁ m₂ => exact absurd rfl (h2 m₁ m₂)
  | _ => rfl

private theorem compSz_other (ℓ : ℕ) (Pt : Type) (w : ℕ) (o : AtomicPureOp)
    (x : ((atomicPureOps ℓ Pt).dom o).denote)
    (h1 : ∀ m₁ m₂, o ≠ .bytesEq m₁ m₂) (h2 : ∀ m₁ m₂, o ≠ .pbytesEq m₁ m₂) :
    compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x := by
  cases o with
  | bytesEq m₁ m₂ => exact absurd rfl (h1 m₁ m₂)
  | pbytesEq m₁ m₂ => exact absurd rfl (h2 m₁ m₂)
  | _ => rfl

theorem compPureOpWeight_le_of_gate {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hw64 : 64 ≤ w) (L G Nb K : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    (o : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom o))
    (x : ((atomicPureOps ℓ Pt).dom o).denote) (hx : Sat (aEnc ℓ Pt) _ s x)
    (hf : Fits w (opFitsK * w * ((compPureGateHooks w L G Nb K H).opIo o s + 1))) :
    1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o x ≤
      compPureCw ℓ Pt L G Nb K o := by
  have hex := compPureCallExc_zero_of_fits w L G Nb K (by omega) H o s hf
  rcases atomicPureOp_eq_or_other o with ⟨m₁, m₂, rfl⟩ | ⟨m₁, m₂, rfl⟩ | ⟨hnb, hnp⟩
  · rcases x with ⟨a, b⟩; dsimp only [compPureCallExc] at hex
    have hdiv := bytesEq_div_le hw64 <| (Nat.min_eq_zero_iff.mp hex).elim
      (fun h1 => (Nat.min_le_left _ _).trans (blob_le_of_exc_zero' L a.length m₁ s.1.1 s.1.2
        m₁.pos hx.1.1 (by simpa [aEnc_bytes_length] using hx.1.2) h1))
      (fun h2 => (Nat.min_le_right _ _).trans (blob_le_of_exc_zero' L b.length m₂ s.2.1 s.2.2
        m₂.pos hx.2.1 (by simpa [aEnc_bytes_length] using hx.2.2) h2))
    change 1600 * _ + 1600 * (min a.length b.length / w + 1) ≤
      1600 * (_ + (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1)); omega
  · rcases x with ⟨a, b⟩; dsimp only [compPureCallExc] at hex
    have hdiv := bytesEq_div_le hw64 <| (Nat.min_eq_zero_iff.mp hex).elim
      (fun h1 => (Nat.min_le_left _ _).trans (blob_le_of_exc_zero' L a.length m₁ s.1.1 s.1.2
        m₁.pos hx.1.1 (by simpa [aEnc_pbytes_length] using hx.1.2) h1))
      (fun h2 => (Nat.min_le_right _ _).trans (blob_le_of_exc_zero' L b.length m₂ s.2.1 s.2.2
        m₂.pos hx.2.1 (by simpa [aEnc_pbytes_length] using hx.2.2) h2))
    change 1600 * _ + 1600 * (min a.length b.length / w + 1) ≤
      1600 * (_ + (((L + 31) / 32 + 1 + ((L + 31) / 32 + 1) + 1) + 1)); omega
  · rw [compPureCallExc_other L G Nb K H o s hnb hnp] at hex
    have hio := ioW_le_opCapL (O := atomicPureOps ℓ Pt) (sessLeaf_io_le ℓ L G) o x
      ⟨sessLeafLe_of_sat L G Nb K _ s x hx (Nat.eq_zero_of_add_eq_zero_right hex),
       sessLeafLe_of_sat L G Nb K _ _ _ (hH o s x hx).1 (Nat.eq_zero_of_add_eq_zero_left hex)⟩
    rw [compSz_other ℓ Pt w o x hnb hnp]; unfold compPureCw; rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 1600 hio) _

private theorem foldrAll_of_all {α β : Type} (f : α → β → β) {Q : α → β → Prop}
    (hQ : ∀ x y, Q x y) : ∀ (xs : List α) (z : β), foldrAll f Q xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hQ x _, foldrAll_of_all f hQ xs z⟩

private theorem exprCalls_true {S₀ : Sig} {O : Ops S₀} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      ExprCalls (fun _ _ => True) e ρ
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ a, ρ => ⟨exprCalls_true a ρ, trivial⟩
  | _, _, .mulK _ a, ρ | _, _, .divK _ a, ρ | _, _, .modK _ a, ρ | _, _, .not a, ρ
  | _, _, .fst a, ρ | _, _, .snd a, ρ | _, _, .inl a, ρ | _, _, .inr a, ρ
  | _, _, .some a, ρ | _, _, .len a, ρ | _, _, .tconst a, ρ => exprCalls_true a ρ
  | _, _, .add a b, ρ | _, _, .sub a b, ρ | _, _, .lt a b, ρ | _, _, .eqN a b, ρ
  | _, _, .and a b, ρ | _, _, .pair a b, ρ | _, _, .cons a b, ρ | _, _, .take a b, ρ
  | _, _, .appendL _ a b, ρ | _, _, .tget a b, ρ => ⟨exprCalls_true a ρ, exprCalls_true b ρ⟩
  | _, _, .letE a b, ρ => ⟨exprCalls_true a ρ, exprCalls_true b (.cons (a.eval ρ) ρ)⟩
  | _, _, .ite c a b, ρ | _, _, .tset c a b, ρ =>
      ⟨exprCalls_true c ρ, exprCalls_true a ρ, exprCalls_true b ρ⟩
  | _, _, .caseOpt e n s, ρ => ⟨exprCalls_true e ρ, by
      cases e.eval ρ with
      | none => exact exprCalls_true n ρ
      | some v => exact exprCalls_true s (.cons v ρ)⟩
  | _, _, .caseSum e l r, ρ => ⟨exprCalls_true e ρ, by
      cases e.eval ρ with
      | inl a => exact exprCalls_true l (.cons a ρ)
      | inr b => exact exprCalls_true r (.cons b ρ)⟩
  | _, _, .findB _ l q, ρ | _, _, .anyB _ l q, ρ | _, _, .mapB _ l q, ρ =>
      ⟨exprCalls_true l ρ, fun x _ => exprCalls_true q (.cons x ρ)⟩
  | _, _, .foldrB _ l z f, ρ =>
      ⟨exprCalls_true l ρ, exprCalls_true z ρ,
        foldrAll_of_all _ (fun x acc => exprCalls_true f (.cons x (.cons acc ρ))) _ _⟩

@[expose] def compPureBigL {ℓ : ℕ} {Pt : Type} {ι : Type} {T : OracleSpec ι}
    (I : Iface (atomicSig ℓ Pt) T) (L G Nb K : ℕ) (wq : I.Tag → ℕ) :
    SiteW (atomicPureOps ℓ Pt) I :=
  bigW (compPureCw ℓ Pt L G Nb K) (fun _ => 6) wq

theorem dynX_prefixLift_le_of_sokd {ℓ qep w n : ℕ}
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (L G Nb K : ℕ) (wq : (prefixLiftIface ℓ Pt MP w (hwPos hWin)).Tag → ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    (PG : (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop)
    (hq : ∀ g (sh : Shp ((prefixLiftIface ℓ Pt MP w (hwPos hWin)).dom g)) v,
      Sat (aEnc ℓ Pt) _ sh v → PG _ sh →
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).qc.XQ g v + 6 ≤ wq g)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t)
    (hU : QueriesIn e2eActiveTag cm) (ε : AEnv Γ) (U_out : Shp t)
    (hD : SOKD w (aEnc ℓ Pt)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      (compPureGateHooks w L G Nb K H) PG ε cm U_out) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    CompXB qcs.A E EC cm (exactX qcs.A E EC cm) ∧
      ∀ ρ : Env Γ, EnvSat (aEnc ℓ Pt) ε ρ →
        exactX qcs.A E EC cm ρ ≤
          compSum (compPureBigL (prefixLiftIface ℓ Pt MP w (hwPos hWin)) L G Nb K wq) cm := by
  intro qcs E EC
  have hFin := prefixLiftAnsPred_active_finite (capM := 9 * ℓ + 2 ^ 23)
    (capS := sessionIOBound ℓ qep n) hLaw MP (hwPos hWin)
  refine ⟨compXB_exactX_on qcs.A E EC hFin cm hU, fun ρ hρ => ?_⟩
  have hH' := compPureGateHooks_sound w L G Nb K H hH
  refine (exactX_le_dynX_size_on qcs.A E EC hFin (compFullEMFInst_opTableOKSize ℓ Pt w hWin)
    (fun _ _ => 6) (fun g x => qcs.qc.XQ g x + 6)
    (fun e ρ' => RX w (aEnc ℓ Pt) (compPureGateHooks w L G Nb K H) PG e ρ')
    (fun _ _ _ => exprCalls_true _ _)
    (fun s' _ e ρ' _ => by
      change (prefixSampCode ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') + 6 ≤ 6
      dsimp only [prefixSampCode, atomicSampCodeR]
      rw [unifSampCodeR_XS (atomicBaseRand ℓ Pt w (hwPos hWin)) rfl])
    (fun _ _ _ _ _ => le_rfl) cm hU ρ (hD ρ hρ).2).trans ?_
  exact dynX_le_compSum_opCharge qcs.A
    (SiteD.ofSize 1600 1600 (compSz ℓ Pt w) (fun _ _ => 6) (fun g x => qcs.qc.XQ g x + 6))
    (compPureCw ℓ Pt L G Nb K) (fun _ => 6) wq
    (fun e ρ' => RX w (aEnc ℓ Pt) (compPureGateHooks w L G Nb K H) PG e ρ')
    (fun e ρ' ⟨ε', hε', hok, _⟩ => aExpr_calls w (aEnc ℓ Pt) _ hH' _
      (fun o s x hx hf => compPureOpWeight_le_of_gate hWin.1 L G Nb K H hH o s x hx hf)
      e ε' ρ' hε' hok)
    (fun _ _ _ _ _ => le_rfl)
    (fun g _ e ρ' ⟨ε', hε', hok, hpg⟩ =>
      hq g _ _ (aExpr_sound w (aEnc ℓ Pt) _ hH' e ε' ρ' hε' hok).2 hpg)
    cm ρ (hD ρ hρ).2

end ActiveTagDynX

/-! ## §3. Wide `B_orig` + `memOK snap.touched`-Guarded Residuals & Master Assemblies -/

section WideResiduals

abbrev ramPhaseHaltsStepAt_with_memOK := @HaltedCompNativeChain.ramPhaseHaltsStepAt_with_memOK

theorem redsHalted_prefixRed_unlifted_costs_le {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let cnt := bhKindCounts b qStart qDR
    let R_orig := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
    (R_orig.init.cost + R_orig.chDone.cost + R_orig.resume.cost + R_orig.finish.cost) +
        cnt 0 * max R_orig.handlePre.cost R_orig.handlePost.cost + cnt 1 * 1689 ≤
      2 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  intro qDR qInst cnt R_orig
  let b_on := onlineClampedBudget b
  have hOn : R_orig.totalCost (cnt 0) ≤ bhE2ECostBudget S b_on qStart qDR qInst qep ℓ := by
    have hFam := (redsHalted_familyBounded (Pt := Pt) S ℓ P C K qep decT encT b_on qStart qs).1.2 k hk
    have hEq : (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b_on qStart qDR qInst).prefixRed k =
        R_orig := by dsimp only [R_orig, redsHalted, b_on, onlineClampedBudget]; cases b; simp
    dsimp only [cnt]; rw [Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhKindCounts_zero]
    rw [hEq] at hFam; exact hFam.1
  have hmul0 := Nat.mul_le_mul_left (cnt 0)
    ((Nat.le_add_right (max R_orig.handlePre.cost R_orig.handlePost.cost)
      (e2eTargetGameCodec S ℓ Pt).codecCost).trans
      (Nat.le_max_right (ReductionDsl.e2eSessionTargetIface ℓ Pt).uCost _))
  have hdsl : (R_orig.init.cost + R_orig.chDone.cost + R_orig.resume.cost + R_orig.finish.cost) +
      cnt 0 * max R_orig.handlePre.cost R_orig.handlePost.cost ≤ 2 * R_orig.totalCost (cnt 0) := by
    unfold TwoStageCostedReduction.totalCost; omega
  have hRo := Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.roStep_mul_le_roTableTerm
    (min b.q_on b.q_total) (min b.q_ro b.q_total) qStart qDR 1689 (by omega)
  dsimp only at hRo
  change (R_orig.init.cost + R_orig.chDone.cost + R_orig.resume.cost + R_orig.finish.cost) +
      cnt 0 * max R_orig.handlePre.cost R_orig.handlePost.cost + cnt 1 * 1689 ≤
    2 * CryptoVerification.E2E.bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
  rw [Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind.bhE2ECostBudgetByKind_eq_online_add_roTable]
  change _ + min b.q_ro b.q_total * 1689 ≤ _
  dsimp only [R_orig, cnt, qDR, qInst, b_on, onlineClampedBudget] at hOn hmul0 hdsl hRo ⊢; omega

theorem ramKindBudget_wide_sessionIO {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (B_orig cXF qep w n : ℕ)
    (hw64 : 64 ≤ w) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (E : ExtCode (atomicPureOps ℓ Pt))
    (EC : ExtCodeC (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (rc : RedCode) (f0 f1 : ℕ) {XF Xa Xb kF kF0 kA kB : ℕ}
    (hB : 35 * 122 + B_orig + cXF ≤ 65536)
    (hXF : let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      phaseOverhead rc.init + phaseOverhead rc.fin ≤
        cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF)
    (hf0 : let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qInst := Finset.sup (Finset.range qStart) qs
      let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
      let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart qDR qInst).kindRed
      f0 ≤ 35 * Rk.handle.cost + B_orig * R_orig.handle.cost + Xa)
    (hf1 : let b_on := onlineClampedBudget b
      f1 ≤ 35 * (122 * (2 * bits b_on.q_total + 1610)) +
        B_orig * (2 * bits b_on.q_total + 1610) + Xb)
    (hXF_sc : let nIO := sessionIOBound ℓ qep n
      let qDR := ∑ i ∈ Finset.range qStart, qs i
      let qTot := b.q_total + qStart + qDR
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0)
    (hXa_sc : Xa ≤ kA * (sessionIOBound ℓ qep n + 1))
    (hXb_sc : Xb ≤ kB * (sessionIOBound ℓ qep n + 1))
    (hk : kF + kA + kB + 36 ≤ 1024) (hk0 : kF0 ≤ 1024) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    let R_kind := zeroStepAtZero qTot R_base
    let Tm_kind := modelRAMTimeByKind S ℓ qep b qStart qs nIO
    RAMKindBudget R_base w nIO 2 cnt Tm_kind ∧ RAMKindBudget R_kind w nIO 2 cnt Tm_kind := by
  intro nIO qDR qInst qTot cnt Rk R_base R_kind Tm_kind
  let CB := bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  let cRo := 2 * bits (onlineClampedBudget b).q_total + 1610
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
    b qStart qDR qInst).kindRed
  have hCostL := haltedPureKindRedCd_perKind_cost_le S ℓ Pt (mpArgsOfBundle MP) qep w (hwPos hWin)
    b qStart qs (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl
    (by simp only [e2eTargetGameCodecSat, e2eTargetGameCodec]; decide)
  dsimp only at hCostL
  rw [← haltedPureKindRedSat_eq_cd S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst] at hCostL
  have hCostO := (redsHalted_kindRed_unlifted_costs_le (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep
    MP.sP.decT MP.sP.encT b qStart qs).2
  dsimp only at hCostO
  have hfix : (compileRedB 35 w E EC Rk rc).tInit + (compileRedB 35 w E EC Rk rc).tFin ≤
      35 * (Rk.init.cost + Rk.finish.cost) + cXF * CB + XF := by
    simp only [compileRedB_tInit, compileRedB_tFin]; unfold phaseOverhead at hXF
    dsimp only [CB, qDR, qInst] at hXF ⊢; omega
  have hio := hio_of_scaled w nIO qTot cnt hw64 (five12_le_sessionIOBound ℓ qep n)
    (by dsimp only [cnt, bhKindCounts, qTot, qDR]; omega)
    (by dsimp only [cnt, bhKindCounts, qTot, qDR]; omega) hXF_sc hXa_sc hXb_sc hk hk0
  have hBase : RAMKindBudget R_base w nIO 2 cnt Tm_kind := by
    refine ramKindBudget_two (compileRedB 35 w E EC Rk rc) f0 f1 w nIO cnt _ ?_
    have hL35 := Nat.mul_le_mul_left 35 hCostL
    have hOB := Nat.mul_le_mul_left B_orig (show cnt 0 * R_orig.handle.cost + cnt 1 * cRo ≤ CB by
      dsimp only [R_orig, cnt, cRo, CB, qDR, qInst] at hCostO ⊢; omega)
    have hCB := Nat.mul_le_mul_right CB hB
    have h0 := Nat.mul_le_mul_left (cnt 0) (Nat.add_le_add_right hf0 (ramKindIO w nIO))
    have h1 := Nat.mul_le_mul_left (cnt 1) (Nat.add_le_add_right hf1 (ramKindIO w nIO))
    dsimp only [Tm_kind, modelRAMTimeByKind, ramTime, ramTimeK, ramQueryIOK, ramTime0,
      Rk, R_orig, CB, cRo, cnt, qTot, qDR, qInst, nIO] at hfix hL35 hOB hCB h0 h1 hio ⊢
    nlinarith
  exact ⟨hBase, (zeroStepAtZero_kindBudget qTot R_base w nIO 2 cnt Tm_kind).2 hBase⟩

structure HaltedKindRedCodeResidualWide {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    where
  rc : RedCode
  cP : ℕ
  cP_le : cP ≤ 2 ^ 20
  rc_caps : PCCaps (2 ^ 193) cP rc.init ∧ PCCaps (2 ^ 193) cP rc.step ∧ PCCaps (2 ^ 193) cP rc.fin
  rc_dst : rc.init.dst ≤ 2 ^ 192 ∧ rc.step.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192
  f0 : ℕ
  f1 : ℕ
  B_orig : ℕ
  cXF : ℕ
  cX_unif : ℕ
  cW_unif : ℕ
  c0_unif : ℕ
  XF : ℕ
  Xa : ℕ
  Xb : ℕ
  kF : ℕ
  kF0 : ℕ
  kA : ℕ
  kB : ℕ
  over_unif : KindOverUnif S ℓ qep n b qStart qs rc cX_unif cW_unif c0_unif
  kind_params :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs; let qTot := b.q_total + qStart + qDR
    let b_on := onlineClampedBudget b; let Rk := kindRedSat S ℓ MP qep w hWin b qStart qs
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qDR qInst).kindRed
    35 * 122 + B_orig + cXF ≤ 65536 ∧
      phaseOverhead rc.init + phaseOverhead rc.fin ≤ cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF ∧
      f0 ≤ 35 * Rk.handle.cost + B_orig * R_orig.handle.cost + Xa ∧
      f1 ≤ 35 * (122 * (2 * bits b_on.q_total + 1610)) + B_orig * (2 * bits b_on.q_total + 1610) + Xb ∧
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0 ∧ Xa ≤ kA * (nIO + 1) ∧ Xb ≤ kB * (nIO + 1) ∧
      kF + kA + kB + 36 ≤ 1024 ∧ kF0 ≤ 1024
  cInit : ℕ
  wInit : ℕ
  cFin : ℕ
  wFin : ℕ
  cStepK : Fin 2 → ℕ
  wStepK : Fin 2 → ℕ
  cw_caps_le : KindCwCapsLe S ℓ MP qep n b qStart qs cInit wInit cFin wFin cStepK wStepK
  InvN : ℕ → RAMSnapshot numRegs → (kindRedSat S ℓ MP qep w hWin b qStart qs).σ.denote → Prop
  Reach : ℕ → (kindRedSat S ℓ MP qep w hWin b qStart qs).σ.denote → Prop
  fS : (BhG S ℓ).Domain → ℕ
  XS : Env [(kindRedSat S ℓ MP qep w hWin b qStart qs).σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ
  xb_step : CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc)
    (kindRedSat S ℓ MP qep w hWin b qStart qs).handle XS
  reach_ok : KindReachSpec S ℓ MP w (sessionIOBound ℓ qep n) (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hwPos hWin) (kindRedSat S ℓ MP qep w hWin b qStart qs) qcs.A Reach
  phases_sim : KindSimSpec S ℓ MP w (sessionIOBound ℓ qep n) (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hwPos hWin) (kindRedSat S ℓ MP qep w hWin b qStart qs) (extraTblOfTwoOps twoOps) qcs.qc qcs.A rc f0 f1 InvN Reach fS XS
  phases_halt :
    let nIO := sessionIOBound ℓ qep n; let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S; let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
    let Rk := kindRedSat S ℓ MP qep w hWin b qStart qs
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let qBufOK : ℕ → List Bool → Prop := fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq
    (RAMPhaseHaltsStepAt W_chal w R_base.initP R_base.tInit R_base.tInit S_R ansChal memOK (fun _ snap₀ => ∃ s₀, InvN qTot snap₀ s₀ ∧ Reach qTot s₀) (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.initP R_base.tInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.initP R_base.tInit cInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.initP R_base.tInit wInit ansChal (RAMSnapshot.empty numRegs) (BitCodec.encode ())) ∧
    (∀ m snap s (gq : (BhGA S ℓ).Domain), m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → memOK snap.touched →
      let tH := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq; let ki := bhQueryKind gq
      RAMPhaseHaltsStepAt W_chal w R_base.handleP tH tH S_R ansChal memOK
        (fun outBits snap' => outBits ≠ [] →
          (∃ ans : (BhGA S ℓ).Range gq, BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) = BitCodec.encode gq ++ outBits) ∧
          outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧ BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧ ∃ s', InvN m snap' s' ∧ Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.handleP tH ansChal snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.handleP tH (cStepK ki) ansChal snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.handleP tH (wStepK ki) ansChal snap (BitCodec.encode gq)) ∧
    (∀ m snap s (b_out : Bool), m ≤ qTot → InvN m snap s → Reach m s → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R_base.finishP R_base.tFin R_base.tFin S_R ansChal memOK (fun _ _ => True) snap (BitCodec.encode b_out) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK R_base.finishP R_base.tFin ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.finishP R_base.tFin cFin ansChal snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.finishP R_base.tFin wFin ansChal snap (BitCodec.encode b_out))

@[expose] def haltedKindWideBaseTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ)
    (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    OracleRAMTransducer :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  withKindFuels (compileRedB 35 w E EC Rk res.rc) [res.f0, res.f1]

@[expose] def haltedKindWideTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs twoOps qcs) :
    OracleRAMTransducer :=
  zeroStepAtZero (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res)

theorem haltedKindWideTransducer_bundle {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (_hLaw : LawfulBitCodec Pt)
    (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (_hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (_hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n)
    (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))
    (qcs : CompKindQueryCodecSpec S ℓ
      (mpArgsOfBundle ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w n hWin b
      qStart qs (compTwoOpsInst ℓ Pt w hWin) qcs) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin) qcs res
    ∃ (S_R T_R_exec c_R_exec W_R_exec : ℕ),
      R_kind.r ≤ 256 ∧
      S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
      c_R_exec ≤ c_min ∧
      2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
      KindChainWithin (Pt := Pt) S ℓ w nIO qTot (cnt 0) (cnt 1) S_R T_R_exec c_R_exec W_R_exec R_kind ∧
      KindObsChain S ℓ MP w nIO qTot (cnt 0) (cnt 1) R_kind ∧
      ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
        BhTargetAdvPerInstanceBounded S B_A b qStart qs → AllGameQueriesFit nIO B_A →
        AllBhKiQueriesFit S ℓ n B_A →
        ∃ oa_resamp : OracleComp (unifSpec + keyIndSpec S) Bool,
          QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki ∧ AllGameQueriesFit n oa_resamp ∧
          eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (R_kind.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot)) ∧
          deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
            (Re.kindRed.eval (fun _ => B_A) ()) oa_resamp := by
  intro nIO qDR qInst qTot cnt c_min MP b_ki Re R_kind
  have hPt := (ptWidth_eq_and_le hPtWidth).2.2
  let hw0 := hwPos hWin
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let MP_args := mpArgsOfBundle MP
  let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
    modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  let extraTbl := extraTblOfTwoOps twoOps
  let E := compFullEMF ℓ Pt w extraTbl
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt) (compKindSampCode S ℓ Pt MP_args w hw0) qcs.qc
  let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
  have hrLe : R_kind.r ≤ 256 := by
    rw [show R_kind.r = numRegs by unfold R_kind haltedKindWideTransducer; rw [zeroStepAtZero_r]; rfl]
    decide
  obtain ⟨⟨hBK_u, hcW_u, hc0_u⟩, hover_u⟩ := res.over_unif
  have hTimeCd := haltedPureKindRedCd_time_le_modelRAMTime_sessionIO S ℓ Pt MP_args 35 qep w n hw0
    b qStart qs (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl
    (by simp only [e2eTargetGameCodecSat, e2eTargetGameCodec]; decide) E EC res.rc [res.f0, res.f1]
    hover_u hBK_u hcW_u hc0_u
  dsimp only at hTimeCd; rw [← haltedPureKindRedSat_eq_cd S ℓ MP_args qep w hWin b qStart qDR qInst] at hTimeCd
  obtain ⟨hB_k, hXF_k, hf0_k, hf1_k, hXF_sc, hXa_sc, hXb_sc, hk_sum, hk0⟩ := res.kind_params
  obtain ⟨hKB_base, _⟩ := ramKindBudget_wide_sessionIO S ℓ MP res.B_orig res.cXF qep w n hWin.1
    hWin b qStart qs E EC res.rc res.f0 res.f1 hB_k hXF_k hf0_k hf1_k hXF_sc hXa_sc hXb_sc hk_sum hk0
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  let InvH : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop :=
    fun m snap s => res.InvN m snap s ∧ memOK snap.touched
  obtain ⟨hHInit0, hHStep0, hHFin0⟩ := res.phases_halt
  obtain ⟨hChainUnif, hChainKind, hObs, hKernelsAll⟩ :=
    kindChain_obs_kernel_of_red1_gen S ℓ MP w nIO qTot (cnt 0) (cnt 1) hw0 hWin.1 hWin.2 Rk
      (haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hW)
      (haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst)
      extraTbl (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A qcs.qc_ok
      (qcs.honest_to_A_sessionIO hWin hPt hP hSpqr)
      res.rc res.f0 res.f1 S_R res.cInit res.wInit res.cFin res.wFin res.cStepK res.wStepK
      res.InvN InvH res.Reach res.fS res.XS res.xb_step res.reach_ok res.phases_sim
      ⟨⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h)
          (fun _ _ ⟨hm, s₀, hI₀, hR₀⟩ => ⟨s₀, ⟨hI₀, hm⟩, hR₀⟩)
          (ramPhaseHaltsStepAt_with_memOK hHInit0.1), hHInit0.2⟩,
        fun m snap s gq hm hIH hR hlen =>
          let hS := hHStep0 m snap s gq hm hIH.1 hR hlen hIH.2
          ⟨ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h)
            (fun _ _ ⟨hm', hp⟩ hne =>
              let ⟨hA, hT, hWF, s', hI', hR'⟩ := hp hne; ⟨hA, hT, hWF, s', ⟨hI', hm'⟩, hR'⟩)
            (ramPhaseHaltsStepAt_with_memOK hS.1), hS.2⟩,
        fun m snap s b_out hm hIH hR => hHFin0 m snap s b_out hm hIH.1 hR hIH.2⟩
  have hBaseKB : R_base.tInit + cnt 0 * (res.f0 + ramKindIO w nIO) +
      cnt 1 * (res.f1 + ramKindIO w nIO) + R_base.tFin ≤
      modelRAMTimeByKind S ℓ qep b qStart qs nIO := by
    have hsum := hKB_base.2; rw [Fin.sum_univ_two] at hsum
    change R_base.tInit + (cnt 0 * (res.f0 + ramKindIO w nIO) +
      cnt 1 * (res.f1 + ramKindIO w nIO)) + R_base.tFin ≤ modelRAMTimeByKind S ℓ qep b qStart qs nIO at hsum; omega
  obtain ⟨T_R_exec, c_R_exec, W_R_exec, hcExec, hBudExec, hChain⟩ :=
    kindChain_exec_witness_of_dual S ℓ MP qep w n b qStart qs R_base res.f0 res.f1 S_R
      res.cInit res.wInit res.cFin res.wFin res.cStepK res.wStepK hTimeCd.2 hBaseKB
      res.cw_caps_le hChainUnif hChainKind
  refine ⟨S_R, T_R_exec, c_R_exec, W_R_exec, hrLe, le_rfl, hcExec, hBudExec, hChain, hObs,
    fun B_A hBh hFit hFitKi => ?_⟩
  obtain ⟨hQB, hFitRs, hDeq⟩ := haltedKindResamp_spec (Pt := Pt) S ℓ hS P C K qep decT encT
    b qStart qs w n hw0 hnMin B_A hBh hFitKi
  have himpl := wireBij_impl_to_ans (compKindBij S ℓ Pt MP_args w hw0)
    (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ MP_args.sim (keyIndSpec S)) qcs.A
    fun g z a ha => by
      dsimp only [MP_args, mpArgsOfBundle] at ha
      rw [← simMPrimAdv_eq_sim MP (keyIndSpec S)] at ha
      exact CompKindQueryCodecSpec.honest_to_A_sessionIO (MP := MP) hWin hPt hP hSpqr qcs g z a ha
  exact ⟨(reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw0) Re.kindRed).eval
      (fun _ => B_A) (), hQB, hFitRs,
    haltedKindKernel_eqOnAnsAt S ℓ MP qep w hWin b qStart qs
      (nInst_succ_le_two_pow_of_ramWidthOK hWin hW) R_base qcs.A himpl B_A
      ((hKernelsAll B_A hFit).2.2 (isRight_bound_of_bhTargetAdvPerInstanceBounded hBh)).1, hDeq⟩

local instance instBhGRangeBitCodecWide {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    BitCodec ((BhG S ℓ).Range t) := OracleRangeCodec.codec t

structure HaltedPrefixRedCodeResidualWide {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep w n : ℕ) (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (twoOps : TwoUncoveredInlineOps ℓ Pt w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) (sessionIOBound ℓ qep n)) where
  rc : RedCode2
  cP : ℕ
  cP_le : cP ≤ 2 ^ 20
  rc_caps : PCCaps (2 ^ 193) cP rc.init ∧ PCCaps (2 ^ 193) cP rc.pre ∧
    PCCaps (2 ^ 193) cP rc.cd ∧ PCCaps (2 ^ 193) cP rc.res ∧
    PCCaps (2 ^ 193) cP rc.post ∧ PCCaps (2 ^ 193) cP rc.fin
  rc_dst : rc.init.dst ≤ 2 ^ 192 ∧ rc.pre.dst ≤ 2 ^ 192 ∧ rc.cd.dst ≤ 2 ^ 192 ∧
    rc.res.dst ≤ 2 ^ 192 ∧ rc.post.dst ≤ 2 ^ 192 ∧ rc.fin.dst ≤ 2 ^ 192
  a₁ : ℕ
  b₁ : ℕ
  a₂ : ℕ
  b₂ : ℕ
  B_orig : ℕ
  cXF : ℕ
  cX_unif : ℕ
  cW_unif : ℕ
  c0_unif : ℕ
  XF : ℕ
  Xa : ℕ
  Xb : ℕ
  kF : ℕ
  kF0 : ℕ
  kA : ℕ
  kB : ℕ
  over_unif : PrefOverUnif S ℓ qep n b qStart qs rc cX_unif cW_unif c0_unif
  kind_params :
    let nIO := sessionIOBound ℓ qep n; let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs; let qTot := b.q_total + qStart + qDR
    let Rp := prefRedSat S ℓ MP qep w hWin b qStart qs k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k
    35 * 244 + 2 * B_orig + cXF ≤ 65536 ∧
      phaseOverhead rc.init + phaseOverhead rc.cd + phaseOverhead rc.res + phaseOverhead rc.fin ≤
        cXF * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ + XF ∧
      max a₁ a₂ ≤ 35 * max Rp.handlePre.cost Rp.handlePost.cost + B_orig * max R_orig.handlePre.cost R_orig.handlePost.cost + Xa ∧
      max b₁ b₂ ≤ 35 * (122 * 1689) + B_orig * 1689 + Xb ∧
      XF ≤ kF * ((qTot + 1) * (nIO + 1)) + kF0 ∧ Xa ≤ kA * (nIO + 1) ∧ Xb ≤ kB * (nIO + 1) ∧
      kF + kA + kB + 36 ≤ 1024 ∧ kF0 ≤ 1024
  qInit : ℕ
  qCD : ℕ
  qRes : ℕ
  qFin : ℕ
  qPreK : Fin 2 → ℕ
  qPostK : Fin 2 → ℕ
  q_caps_le : PrefQCapsLe S ℓ MP qep w hWin b qStart qs k qInit qCD qRes qFin qPreK qPostK
  PausedT : (BhG S ℓ).Domain → Prop
  Inv1 : ℕ → RAMSnapshot numRegs → (prefRedSat S ℓ MP qep w hWin b qStart qs k).σ.denote → Prop
  Inv2 : ℕ → RAMSnapshot numRegs → (prefRedSat S ℓ MP qep w hWin b qStart qs k).σ.denote → Prop
  InvP : (BhG S ℓ).Domain → RAMSnapshot numRegs → (prefRedSat S ℓ MP qep w hWin b qStart qs k).π.denote →
    (prefRedSat S ℓ MP qep w hWin b qStart qs k).σ.denote → Prop
  Reach1 : ℕ → (prefRedSat S ℓ MP qep w hWin b qStart qs k).σ.denote → Prop
  Reach2 : ℕ → (prefRedSat S ℓ MP qep w hWin b qStart qs k).σ.denote → Prop
  ReachP : (BhG S ℓ).Domain → (prefRedSat S ℓ MP qep w hWin b qStart qs k).π.denote →
    (prefRedSat S ℓ MP qep w hWin b qStart qs k).σ.denote → Prop
  fP : (BhG S ℓ).Domain → ℕ
  fO : (BhG S ℓ).Domain → ℕ
  XS₁ : Env [(prefRedSat S ℓ MP qep w hWin b qStart qs k).σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ
  XS₂ : Env [(prefRedSat S ℓ MP qep w hWin b qStart qs k).σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ
  xb_pre : CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc)
    (prefRedSat S ℓ MP qep w hWin b qStart qs k).handlePre XS₁
  xb_post : CompXB qcs.A (compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps))
    (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc)
    (prefRedSat S ℓ MP qep w hWin b qStart qs k).handlePost XS₂
  reach_ok : PrefReachSpecT S ℓ MP w (sessionIOBound ℓ qep n) (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hwPos hWin) (prefRedSat S ℓ MP qep w hWin b qStart qs k) qcs.A PausedT Reach1 Reach2 ReachP
  post_honest_resp :
    let nIO := sessionIOBound ℓ qep n; let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let eW := WireIso.ofBij (prefixWireBij ℓ Pt MP w (hwPos hWin)); let Rp := prefRedSat S ℓ MP qep w hWin b qStart qs k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w; let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
    let respOK : (t : (BhG S ℓ).Domain) → (BhG S ℓ).Range t → Prop :=
      fun t a => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t a ∧ BhAnsWordWFSat w S ℓ t a
    ∀ m t s, Q_in t → m < qTot → Reach2 (m + 1) s →
      ∀ v ∈ support (simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ eW.impl)
        (wireEval Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)))), respOK t (Cd.rdec t v.1)
  phases_sim : PrefSimSpecT S ℓ MP w (sessionIOBound ℓ qep n) (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hwPos hWin) (prefRedSat S ℓ MP qep w hWin b qStart qs k) (extraTblOfTwoOps twoOps) qcs.qc qcs.A
    rc a₁ b₁ a₂ b₂ PausedT Inv1 Inv2 InvP Reach1 Reach2 ReachP fP fO XS₁ XS₂
    (fun t m p q => p.1 = BitCodec.encode ((prefixWire S ℓ Pt).game.decR t p.1) ∧
      (prefixWire S ℓ Pt).game.decR t p.1 = q.1 ∧ Inv2 m p.2 q.2)
  phases_halt :
    let nAns := sessionGameAnsBound ℓ qep n; let nIO := sessionIOBound ℓ qep n
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let W_chal := MPrimG ℓ Pt + SessG ℓ; let ansChal := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => nAns)
    let Rp := prefRedSat S ℓ MP qep w hWin b qStart qs k
    let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let R := withKindFuels2 (compileRed2B 35 w E EC Rp rc) [a₁, b₁] [a₂, b₂]; let ws := prefixWire S ℓ Pt
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let qBufOK₁ : ℕ → List Bool → Prop := fun _ bs => bs.head? = some false
    let qBufOK₂ : ℕ → List Bool → Prop := fun rawLen bs =>
      match bs with | false :: _ => True | _ => rawLen ≤ nIO + 1 ∧ ∃ sq : (SessG ℓ).Domain, bs = true :: BitCodec.encode sq
    (∀ x₁ : Unit, (ws.cIn₁.encode x₁).length ≤ nIO →
      RAMPhaseHaltsStepAt W_chal w R.initP R.tInit qInit S_R ansChal memOK
        (fun outBits snap₀ => (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧ ∃ s₀, Inv1 qTot snap₀ s₀ ∧ Reach1 qTot s₀)
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.initP R.tInit ansChal (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x₁)) ∧
    (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv1 (m + 1) snap s →
      Reach1 (m + 1) s → ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t) (qPreK ki) S_R ansChal memOK
        (fun outBits snap' => match outBits with
          | true :: chBits => PausedT t ∧ (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧ ∃ pv s', InvP t snap' pv s' ∧ ReachP t pv s'
          | false :: respBits => respBits = BitCodec.encode (ws.game.decR t respBits) ∧ ∃ s', Inv1 m snap' s' ∧ Reach1 m s'
          | [] => True) snap (ws.game.encQ t) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.handlePreP (stepFuel w R.tPre R.tPreK ws.game t) ansChal snap (ws.game.encQ t)) ∧
    (∀ m snap s (bOut : Bool), m ≤ qTot → Inv1 m snap s → Reach1 m s →
      (ws.cAOut.encode bOut).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.chDoneP R.tCD qCD S_R ansChal memOK
        (fun chBits snap' => (∃ ch tail, ws.cCh.decode chBits = some (ch, tail)) ∧ ∃ s₂, Inv2 qTot snap' s₂ ∧ Reach2 qTot s₂)
        snap (ws.cAOut.encode bOut) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₁ R.chDoneP R.tCD ansChal snap (ws.cAOut.encode bOut)) ∧
    (∀ snap pv s (t : (BhG S ℓ).Domain) (x₂ : Bool), PausedT t → (ws.game.encQ t).length ≤ nIO →
      InvP t snap pv s → ReachP t pv s → (ws.cIn₂.encode x₂).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.resumeP R.tRes qRes S_R ansChal memOK
        (fun respBits snap₁ => respBits = [] ∨ (respBits = BitCodec.encode (ws.game.decR t respBits) ∧ ∃ s₁, Inv2 qTot snap₁ s₁ ∧ Reach2 qTot s₁))
        snap (ws.cIn₂.encode x₂) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.resumeP R.tRes ansChal snap (ws.cIn₂.encode x₂)) ∧
    (∀ m snap s (t : (BhG S ℓ).Domain) (ki : Fin 2), m < qTot → Inv2 (m + 1) snap s →
      Reach2 (m + 1) s → ws.game.kind t = ki.val → (ws.game.encQ t).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t) (qPostK ki) S_R ansChal memOK
        (fun outBits snap' => outBits = [] ∨ (outBits = BitCodec.encode (ws.game.decR t outBits) ∧ ∃ s', Inv2 m snap' s' ∧ Reach2 m s'))
        snap (ws.game.encQ t) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.handlePostP (stepFuel w R.tPost R.tPostK ws.game t) ansChal snap (ws.game.encQ t)) ∧
    (∀ m snap s (bOut x₂ : Bool), m ≤ qTot → Inv2 m snap s → Reach2 m s →
      (ws.cAOut.encode bOut).length ≤ nIO → (ws.cIn₂.encode x₂).length ≤ nIO → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R.finishP R.tFin qFin S_R ansChal memOK
        (fun outBits _ => ∃ out tail, ws.cOut.decode outBits = some (out, tail))
        snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂) ∧
      RAMPhaseCanonQueriesWhere W_chal w qBufOK₂ R.finishP R.tFin ansChal snap (ws.cAOut.encode bOut ++ ws.cIn₂.encode x₂))

end WideResiduals

/-! ## §5. Shared-RO `NoMPrimHkdfFree` Chain for `haltedKindWideTransducer` -/

section KindNoHkdf

@[expose] def mprimMinBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (MPrimGA ℓ Pt).Domain → ℕ :=
  fun q => min (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprimTightBudget ℓ q)
    (mprimAnsBudget ℓ q)

theorem mprimMinBudget_shortAnsAt (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (q : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range q)
    (ha : a ∈ support ((_root_.SignalPqxdh.primImpl MP.P +
      _root_.SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
        MP.sP.decT MP.sP.lam) q)) :
    ShortAnsAt (MPrimGA ℓ Pt) (mprimMinBudget ℓ) q a := by
  have h1 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprim_tightShortAnsAt
    ℓ Pt hPt MP hP hSpqr q a ha
  have h2 := Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprim_shortAnsAt
    ℓ Pt hPt MP hP hSpqr q a ha
  unfold ShortAnsAt at h1 h2 ⊢; unfold mprimMinBudget; omega

@[expose] def kindNoHkdfAnsBudget (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] :
    (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ :=
  ansBudgetSum (W₂ := keyIndSpec S) (mprimMinBudget ℓ) (keyIndAnsBudget S)

theorem kindNoHkdfAnsBudget_le_tight {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain) :
    kindNoHkdfAnsBudget S ℓ q ≤
      ansBudgetSum (W₂ := keyIndSpec S)
        (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprimTightBudget ℓ)
        (keyIndAnsBudget S) q := by
  rcases q with mp | kq
  · exact Nat.min_le_left _ _
  · exact le_rfl

private def e2eActiveTagNoHkdf {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW}
    {MP : ModelPrimArgs ℓ Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} :
    (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eIface ℓ Pt W MP I).Tag → Prop
  | .inl (.inl ⟨o, _⟩) => isNoHkdfAtomicOp o = true
  | .inl (.inr (.inl _)) => False
  | .inl (.inr (.inr _)) => True
  | .inr _ => False

private theorem pureKindRedOf_queriesIn_activeNoHkdf (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (R_orig : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool)
    (hNoH : RedOps (fun o => isNoHkdfAtomicOp o = true) R_orig) :
    RedQueriesIn e2eActiveTagNoHkdf
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.pureKindRedOf S ℓ Pt MP w hw R_orig) := by
  let R₀ : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (bhTargetGameSpec S ℓ (BitVec 512)) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool :=
    reSampR (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) R_orig
  have hRe : RedOps (fun o =>
      ∀ (h : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true),
        (@e2eActiveTagNoHkdf ℓ Pt _ (keyIndSpec S) MP
          (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw))
          (.inl (.inl ⟨o, h⟩))) R₀ := by
    let Q := fun o =>
      ∀ (h : (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true),
        (@e2eActiveTagNoHkdf ℓ Pt _ (keyIndSpec S) MP
          (Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw))
          (.inl (.inl ⟨o, h⟩))
    have hImp : ∀ o, isNoHkdfAtomicOp o = true → Q o := fun _ ho _ => ho
    exact ⟨Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono hImp _
        ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC
          (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) _ R_orig.init).2 hNoH.1),
      Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono hImp _
        ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC
          (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) _ R_orig.handle).2 hNoH.2.1),
      Computational.Proofs.WordRAM.Compile.LiftOpsOn.CompOps.mono hImp _
        ((Computational.Proofs.WordRAM.Compile.ReSamp.compOps_reSampC
          (I := e2eKeyIndTargetIface S ℓ Pt) (atomicSampFn ℓ Pt w hw) _ R_orig.finish).2 hNoH.2.2)⟩
  have hInl := Computational.Proofs.WordRAM.Compile.LiftOpsOn.redQueriesIn_inlRed _
    (Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRest ℓ Pt (keyIndSpec S)) _
    (Computational.Proofs.WordRAM.Compile.LiftOpsOn.redQueriesIn_liftRed
      (I := Computational.Proofs.WordRAM.Form1.Composition.Inst1.e2eKeyIndTargetIfaceR S ℓ Pt w hw)
      (Emb := Computational.Proofs.ReductionDsl.OpQueryModelSim.modelE ℓ Pt (keyIndSpec S))
      (tbl := Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (stbl := Computational.Proofs.ReductionDsl.OpQuerySess.noStbl _)
      (fun _ hs => nomatch hs) R₀ hRe
      ⟨Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true _,
        Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true _,
        Computational.Proofs.WordRAM.Compile.CompCompileOn.queriesIn_true _⟩)
  unfold Computational.Proofs.WordRAM.Form1.Composition.Inst1.pureKindRedOf
  have hP := Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.queriesIn_pureifyRed _
    (Computational.Proofs.WordRAM.Form1.Composition.Inst1.redOps_isPure_liftRestRed
      ℓ Pt (keyIndSpec S) MP R₀)
    hInl.init hInl.handle hInl.finish
  exact ⟨hP.1, hP.2.1, hP.2.2⟩

private theorem haltedPureKindRedSat_queriesIn_activeNoHkdf {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    RedQueriesIn e2eActiveTagNoHkdf
      (haltedPureKindRedSat S ℓ MP qep w hw b qStart qDR qInst) := by
  rw [haltedPureKindRedSat,
    Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.redQueriesIn_withCodecSat_iff]
  exact pureKindRedOf_queriesIn_activeNoHkdf S ℓ Pt MP w (hwPos hw)
    (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).kindRed
    (redsHalted_kindRed_noHkdf S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst)

private theorem compKindIso_toQ_safe {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    (g : (compKindIface S ℓ Pt MP w hw0).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw0).dom g).denote)
    (hAct : e2eActiveTag g) (hNoH : e2eActiveTagNoHkdf g)
    (mp : (MPrimGA ℓ Pt).Domain)
    (hq : (compKindIso S ℓ Pt MP w hw0).toQ ⟨g, x⟩ = .inl mp) :
    isSharedRoNoHkdfSafeMPrimQuery mp = true := by
  dsimp only [compKindIso, compKindBij,
    Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eWireBij,
    Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2ePrimBij,
    WireIso.ofBij, Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift] at hq
  rcases g with (⟨o, ho⟩ | ⟨_, hs⟩ | tg) | r
  · rcases o with (o | o) | (o | o) | (o | o | o)
    · cases ho
    · cases o <;> cases hq <;> rfl
    · cases o; cases hq; rfl
    · cases o; cases hq; rfl
    · cases o with | hmacSha256Op _ => cases hAct | _ => cases hq; rfl
    · cases o <;> cases hq <;> rfl
    · cases o with | hkdfDerive96 => cases hNoH | _ => cases hq; rfl
  · exact False.elim hAct
  · cases hq
  · exact False.elim hAct

private theorem noMPrimHkdfFree_simulateQ_of_allWireQueriesIn
    {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec (compKindIface S ℓ Pt MP w hw0)) α)
    (hW1 : AllWireQueriesIn e2eActiveTag oa)
    (hW2 : AllWireQueriesIn e2eActiveTagNoHkdf oa) :
    NoMPrimHkdfFree
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ
        (compKindIso S ℓ Pt MP w hw0).impl) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => rw [simulateQ_pure]; exact noMPrimHkdfFree_pure a
  | query_bind t mx ih =>
    simp only [AllWireQueriesIn, construct_query_bind] at hW1 hW2
    rw [simulateQ_query_bind, noMPrimHkdfFree_bind_iff]
    refine ⟨?_, fun y _ => ih y
      (by rcases t with u | gx; exact hW1 y; exact hW1.2 y)
      (by rcases t with u | gx; exact hW2 y; exact hW2.2 y)⟩
    simp only [OracleQuery.input_query, monadLift_self, QueryImpl.apply_compose]
    rcases t with u | ⟨g, x⟩
    · rw [WireIso.impl_inl]
      change NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u))))
      rw [simulateQ_query]; simp only [OracleQuery.input_query, restrictAnsAt]
      change NoMPrimHkdfFree
        ((query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inl u)) >>= pure)
      rw [noMPrimHkdfFree_query_bind_iff]; exact fun _ => noMPrimHkdfFree_pure _
    · rw [WireIso.impl_inr, simulateQ_map, noMPrimHkdfFree_map_iff]
      change NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
          (.inr ((compKindIso S ℓ Pt MP w hw0).toQ ⟨g, x⟩)))))
      rw [simulateQ_query]
      simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map]
      dsimp only [restrictAnsAt]; rw [noMPrimHkdfFree_map_iff]
      change NoMPrimHkdfFree
        (((query (spec := unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (.inr ((compKindIso S ℓ Pt MP w hw0).toQ ⟨g, x⟩)) :
            OracleComp (unifSpec + MainSecurity.specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB) _) >>=
          pure))
      rw [noMPrimHkdfFree_query_bind_iff]
      cases hq : (compKindIso S ℓ Pt MP w hw0).toQ ⟨g, x⟩ with
      | inr _ => exact fun _ => noMPrimHkdfFree_pure _
      | inl mp =>
          exact ⟨compKindIso_toQ_safe g x hW1.1 hW2.1 mp hq, fun _ => noMPrimHkdfFree_pure _⟩

private theorem noMPrimHkdfFree_of_phaseCoup {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw0) Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hC : let impl := restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ
            (compKindIso S ℓ Pt MP w hw0).impl
      Coup Rel
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (MainSecurity.evalRAMPhase (spec := wireSpec (compKindIface S ℓ Pt MP w hw0))
            w RAMMacros.none p fuel snap bs))
        (simulateQ (Computational.Proofs.WordRAM.Compile.Simulation.liftImpl impl)
          (m <$> wireEval cm ρ)))
    (hQ1 : QueriesIn e2eActiveTag cm) (hQ2 : QueriesIn e2eActiveTagNoHkdf cm) :
    NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
      (MainSecurity.evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
        p fuel snap bs)) := by
  let eW := compKindIso S ℓ Pt MP w hw0
  dsimp only at hC
  rw [Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl,
    Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_liftImpl] at hC
  obtain ⟨J, h1, h2, _⟩ := hC
  have h1' : Option.map Prod.fst <$> J.run =
      Option.some <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ eW.impl)
        (MainSecurity.evalRAMPhase (spec := wireSpec (compKindIface S ℓ Pt MP w hw0)) w RAMMacros.none p fuel snap bs) := by
    have := congrArg OptionT.run h1
    simpa [OptionT.run_map, OptionT.lift] using this
  have h2' : Option.map Prod.snd <$> J.run =
      Option.some <$> simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ eW.impl)
        (m <$> wireEval cm ρ) := by
    have := congrArg OptionT.run h2
    simpa [OptionT.run_map, OptionT.lift] using this
  have hWire : NoMPrimHkdfFree (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      ansB ∘ₛ eW.impl) (m <$> wireEval cm ρ)) := by
    rw [simulateQ_map, noMPrimHkdfFree_map_iff]
    exact noMPrimHkdfFree_simulateQ_of_allWireQueriesIn ansB _
      (wireEval_allWireQueriesIn cm ρ hQ1) (wireEval_allWireQueriesIn cm ρ hQ2)
  have hJ : NoMPrimHkdfFree J.run :=
    (noMPrimHkdfFree_map_iff (Option.map Prod.snd) J.run).1
      (h2'.symm ▸ (noMPrimHkdfFree_map_iff Option.some _).2 hWire)
  have hPhase := (noMPrimHkdfFree_map_iff Option.some _).1
    (h1' ▸ (noMPrimHkdfFree_map_iff (Option.map Prod.fst) J.run).2 hJ)
  rwa [Computational.Proofs.WordRAM.Session.WireTransport.evalRAMPhase_transport eW,
    ← QueryImpl.simulateQ_compose]

private theorem kindRedCode_noHkdf_of_red1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO qTot cnt0 cnt1 : ℕ)
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (Rk : CostedReduction (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0)
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (hOps : RedOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rk)
    (hU : RedQueriesIn e2eActiveTag Rk) (hUNoH : RedQueriesIn e2eActiveTagNoHkdf Rk)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (extraTbl_ok : ExtraPureMFTblOK ℓ w extraTbl)
    (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (qc_ok : QueryCodeOKOn (O := atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 e2eActiveTag qc)
    (ansB : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (hAns : AnswersIn (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB ∘ₛ
      (compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw0).impl) A)
    (rc : RedCode) (f0 f1 : ℕ)
    (InvN : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop) (Reach : ℕ → Rk.σ.denote → Prop)
    (fS : (BhG S ℓ).Domain → ℕ) (XS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (xb_step : CompXB A (compFullEMF ℓ Pt w extraTbl)
      (concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc) Rk.handle XS)
    (hReach : KindReachSpec S ℓ MP w nIO qTot hw0 Rk A Reach)
    (hSim : KindSimSpec S ℓ MP w nIO qTot hw0 Rk extraTbl qc A rc f0 f1 InvN Reach fS XS) :
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    KindNoHkdfChain (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 ansB (zeroStepAtZero qTot R_base) := by
  intro E EC R_base
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0
  let eW := compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw0
  let implB := restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := atomicSampCodeR_ok35' (O := atomicPureOps ℓ Pt) (I := J) (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) A hw64 rfl
  have hGen := gen_of_concreteOn_ops E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc e2eActiveTag Rk hExtOn hSampOK qc_ok hOps hU (le_refl 35) hwB
  have genStepL := concreteCompileComp_okAtL_on E (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc e2eActiveTag hExtOn hSampOK qc_ok (le_refl 35) hwB xb_step hOps.2.1 hU.handle
  obtain ⟨hRinit, hRstep⟩ := hReach
  obtain ⟨⟨XI, hXI, bXI⟩, ⟨XF0, hXF0, bXF0⟩, ⟨reqI, reqS, reqF⟩, ⟨fitsI, fitsS, fitsF⟩, hfS, dsInit, dsStep, dsFin⟩ := hSim
  have hInitOK := phaseOK_of_genOKC (hGen.init hXI) rc.init reqI _ _ _ bXI _ _ dsInit fitsI
  have hFinOK : ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
      PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R_base.finishP R_base.tFin snap
        ((kindWire S ℓ Pt).cAOut.encode bOut) Rk.finish (.cons s (.cons bOut .nil)) id
        (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o) :=
    fun m snap s bOut hm hI hR => phaseOKG_of_genOKC (hGen.finish hXF0) rc.fin reqF _ _ _
      (bXF0 m snap s bOut hm hI hR) _ _ (dsFin m snap s bOut hm hI hR) (fitsF m snap s bOut hm hI hR)
  have hLoop : ∀ (fuel k0 k1 : ℕ) (snap : RAMSnapshot numRegs) (s : Rk.σ.denote),
      fuel ≤ qTot → InvN fuel snap s → Reach fuel s → KindNoHkdfLoop S ℓ w nIO ansB R_base fuel k0 k1 snap := by
    intro fuel; induction fuel with
    | zero =>
      intro _ _ snap s hle hI hR bOut
      exact noMPrimHkdfFree_of_phaseCoup (Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_coup _ _ _ _ _ _ _ _ _ _ _ _
        (hFinOK 0 snap s bOut hle hI hR) _ hAns) hU.finish hUNoH.finish
    | succ m ih =>
      intro _ _ snap s hle hI hR
      refine ⟨fun bOut => noMPrimHkdfFree_of_phaseCoup (Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_coup _ _ _ _ _ _ _ _ _ _ _ _
        (hFinOK (m + 1) snap s bOut hle hI hR) _ hAns) hU.finish hUNoH.finish, fun gq hlen _ => ?_⟩
      obtain ⟨hfle, hds⟩ := dsStep m gq snap s hlen (by omega) hI hR
      have hStepM := phaseOKG_mono w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A R_base.handleP
        (hfle.trans (hfS gq hlen)) snap ((kindWire S ℓ Pt).game.encQ gq) Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) id
        (KindStepRelCanon S ℓ (mpArgsOfBundle MP) w hw0 Rk gq (InvN m))
        (phaseOKG_of_genOKCF genStepL rc.step reqS snap ((kindWire S ℓ Pt).game.encQ gq) _ _ le_rfl id _ hds (fitsS m gq snap s hlen (by omega) hI hR))
      refine ⟨noMPrimHkdfFree_of_phaseCoup (Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_coup _ _ _ _ _ _ _ _ _ _ _ _
        hStepM _ hAns) hU.handle hUNoH.handle, fun pair hpair => ?_⟩
      obtain ⟨v, hvG, _, hRel⟩ := phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
        R_base.handleP _ snap (BitCodec.encode gq) Rk.handle _ id _ hStepM implB hAns pair hpair
      exact ih _ _ pair.2 v.2 (by omega) hRel.2.2.2.2.2 (hRstep m s (by omega) hR gq hlen v hvG)
  have hBaseChain : KindNoHkdfChain S ℓ w nIO qTot cnt0 cnt1 ansB R_base := by
    refine ⟨noMPrimHkdfFree_of_phaseCoup (Computational.Proofs.WordRAM.Compile.Transducer.phaseOK_coup _ _ _ _ _ _ _ _ _ _ _ _
      hInitOK _ hAns) hU.init hUNoH.init, fun p₀ hp₀ => ?_⟩
    obtain ⟨v₀, hv₀G, _, _, hI₀⟩ := phaseOK_support_of_answersIn eW w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A
      R_base.initP R_base.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode ()) Rk.init (.cons () .nil) id _ hInitOK implB hAns p₀ hp₀
    exact hLoop qTot cnt0 cnt1 p₀.2 v₀.2 le_rfl hI₀ (hRinit v₀ hv₀G)
  rcases Nat.eq_zero_or_pos qTot with hq0 | hqPos
  · subst hq0; dsimp only [zeroStepAtZero, ↓reduceIte, KindNoHkdfChain, KindNoHkdfLoop]; exact hBaseChain
  · rwa [show zeroStepAtZero qTot R_base = R_base by simp [zeroStepAtZero, Nat.ne_of_gt hqPos]]

theorem haltedKindWideTransducer_noHkdf {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin) qcs) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin) qcs res
    KindNoHkdfChain (Pt := Pt) S ℓ w nIO qTot (cnt 0) (cnt 1)
      (kindNoHkdfAnsBudget S ℓ) R_kind := by
  intro nIO qDR qTot cnt R_kind
  let qInst := Finset.sup (Finset.range qStart) qs; let hw0 : 0 < w := hwPos hWin
  let MP_args := mpArgsOfBundle MP; let twoOps := compTwoOpsInst ℓ Pt w hWin
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  let eW := compKindIso S ℓ Pt MP_args w hw0
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S; let ansB := kindNoHkdfAnsBudget (Pt := Pt) S ℓ
  have hAns : AnswersIn (restrictAnsAt (spec := W_chal) ansB ∘ₛ eW.impl) qcs.A := by
    intro g x y hy; rw [QueryImpl.apply_compose] at hy
    simp only [WireIso.impl_inr, simulateQ_map, support_map, Set.mem_image] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    change u ∈ support (simulateQ (restrictAnsAt (spec := W_chal) ansB)
      (liftM (OracleSpec.query (spec := unifSpec + W_chal) (.inr (eW.toQ ⟨g, x⟩))))) at hu
    rw [simulateQ_query] at hu
    simp only [OracleQuery.cont_query, OracleQuery.input_query, id_map, restrictAnsAt,
      support_map, Set.mem_image] at hu
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := hu
    let a' : (MPrimG ℓ Pt + keyIndSpec S) ((compKindBij S ℓ Pt MP_args w hw0).toQ g x) := a
    have hShortTight : ShortAnsAt (MPrimG ℓ Pt + keyIndSpec S)
        (ansBudgetSum (W₂ := keyIndSpec S)
          (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.mprimTightBudget ℓ)
          (keyIndAnsBudget S))
        ((compKindBij S ℓ Pt MP_args w hw0).toQ g x)
        ((compKindBij S ℓ Pt MP_args w hw0).ansFwd g x
          ((compKindBij S ℓ Pt MP_args w hw0).ansBack g x a')) := by
      rw [(compKindBij S ℓ Pt MP_args w hw0).fwd_back g x a']
      exact Nat.le_trans ha (Nat.add_le_add_left (kindNoHkdfAnsBudget_le_tight _) _)
    exact qcs.A_of_shortAnsAt (nine_ell_add_23_le_sessionIOBound ℓ qep n) g x _ hShortTight
  exact kindRedCode_noHkdf_of_red1 S ℓ MP w nIO qTot (cnt 0) (cnt 1) hw0 hWin.1 hWin.2 Rk
    (haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hW)
    (haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst)
    (haltedPureKindRedSat_queriesIn_activeNoHkdf S ℓ MP_args qep w hWin b qStart qDR qInst)
    (extraTblOfTwoOps twoOps) (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A qcs.qc_ok ansB hAns
    res.rc res.f0 res.f1 res.InvN res.Reach res.fS res.XS res.xb_step res.reach_ok res.phases_sim

end KindNoHkdf

end Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
