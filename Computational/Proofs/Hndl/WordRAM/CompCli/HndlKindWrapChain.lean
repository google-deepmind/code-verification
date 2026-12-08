/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes -- proof-setup: allow-public-import hndlKindRes17 appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase -- proof-setup: allow-public-import hndlKindWrapTransducer appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import HndlKindChainWithin, HndlKindObsChain, hndlWrapKindRed appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound, hndlKeyIndAnsBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import HaltedKindRedCodeResidualWide, compTwoOpsInst, haltedKindWideBaseTransducer appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr -- proof-setup: allow-public-import compKindQueryCodecSpec17 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public signatures
public import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness -- proof-setup: allow-public-import HaltedTargetAdvPerInstanceBounded appears in public signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim -- proof-setup: allow-public-import PhaseOKG appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Guard -- proof-setup: allow-public-import AnswersIn appears in public signatures
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser -- proof-setup: allow-public-import sEnc appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Transducer -- proof-setup: allow-public-import PhaseOK appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain -- proof-setup: allow-public-import KindStepRelCanon appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations -- proof-setup: allow-public-import KindP6Obligations appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon -- proof-setup: allow-public-import compKindExactBuf appears in public signatures
public import Computational.Proofs.WordRAM.Form1.RestrictSupport -- proof-setup: allow-public-import supportWhere appears in public signatures

import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryRest
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.ReductionDsl.OpQueryWire
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExprCompileOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhasesHaltClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.KindHandle
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# HNDL Stage-2 Kind Transducer Chain Certificate (`HndlKindWrapChain`)

Proves static bounds, split-time slack arithmetic, and `HndlKindChainWithin` on `hndlKindWrapTransducer`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapChain

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMStep OracleRAMTransducer TransducerWireSpec AllGameQueriesFit
  Fits RAMWidthOK RAMWordWindow ShortAnsAt RAMPhaseHaltsStepAt
  RAMPhaseCanonQueriesWhere ramRunHaltsAt
  ramCanonQueriesWhere ramLoad ramStep ramStepWithin ramRunWithin
  ramRunPhase evalRAMPhase runRAMHandleLoop packBits unpackWords writeWords bitsToNat wordsFor
  ramInstrBits ramProgramBits stepFuel ramTime ansBudgetSum
  restrictAnsAt eqOnAnsAt supportAnsAt decodeOrDefault)
open _root_.MainSecurity.RAMBound (ramTimeK ramQueryIOK ramTime0 ramKindIO)
open _root_.ReductionDsl (Ty Sig Ops Expr Comp Env Var Iface CostedReduction GameCodec
  atomicE2EOps atomicSig e2eKeyIndTargetIface keyIndQenc keyIndQdec smQenc liftRen)
open _root_.SignalPqxdh (Setup QueryBudget Primitives KeyIndQuery KeyIndResponse KeyIndAdversary
  CryptoWellFormedPrimitivesδ keyIndSpec QueryBounded BoundedAdv)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget SpqrOutBounded SetupFits32)
open _root_.CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhTargetGameSpec bhKindCounts bhQueryKind bhE2ECostBudget
  bhE2ECostBudgetByKindN keyIndReductionBudget)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelStepCostMin mprimAnsBudget simMPrimAdv sessionIOBound sessionGameAnsBound sessionAnsSlack)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG bhGame modelWireMin modelRAMTime
  modelRAMTimeByKind kindWire)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlCliWireBound hndlKeyIndAnsBudget
  hndlBhAnsBudget bhAnsBudgetTight_le_hndlBhAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (hndlKeyIndAnsChal
  hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal hndlKeyIndAnsChal_eq_classic_of_ne
  hndlKeyIndAnsBudget_eq_classic_of_ne keyIndAnsBudget_le_hndlKeyIndAnsBudget
  HndlKindLoopWithin HndlKindChainWithin HndlKindObsLoop HndlKindObsChain
  ramRun_transfer_of_noBadQuery evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery
  eqOnAnsAt_congr_of_noBadQuery ramMPrimCountAt_mono_T ramMPrimWordsAt_mono_T
  ramMPrim_zero_of_noFalseHead ramMPrim_of_pureExec ramMPrim_shiftLift8
  hndlWrapKindImpl hndlWrapKindRed deqOnAnsAt_hndlWrapKindRed_reSampR
  hndlWrapKindRed_redsHalted_adv_eq_tracked hndlWrapKindRed_redsHalted_queryBounded
  hndlWrapKindRed_redsHalted_allQueriesFit)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (emb8 s0 s1 s2 s3 liftRegs8 shiftLift8
  shiftLiftInstr8 proj8 CfgLiftRel shiftLift8_length
  liftRegs8_relocPhaseBitsTight_le prepend_shiftLift8_relocPhaseBitsTight_le
  hndlKindPrologue hndlKindPrologue_length hndlKindPrologue_querySites hndlKindPrologue_haltSites
  revDhHandlerCode revDh_iff_len_word encInRevDhBits encInRevDhBits_len encInRevDhBits_nat
  encOutRevDhKiBits encOutRevDhKiBits_len encOutRevDhKiBits_nat packBits_getD)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec unproj8 proj8_unproj8
  revDhHandlerCode_exec evalRAMPhase_shiftLift8_restrictHonest ramRunHaltsAt_mono_fuel
  ramCanonQueriesWhere_mono_fuel_of_halts ramRunWithin_mono_fuel_of_halts
  eqOnAnsAt_to_restrictHonest)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_sum)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl SampQTbl liftE liftC guardQ qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_mono
  wireQDom_bind_iff wireQDom_of_queriesIn wireQDom_of_compQFit
  ramPhaseCanonQueriesWhere_of_desSerOK_wireIso ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq compLen)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin
  WireQueriesWithin compQFit wireEval_queriesWithin compileRedB PhaseOKG)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp wireBridge wireEval
  wireSpec numRegs regHp)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (regSt writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR SampFn queries_reSampC)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight deqOnAnsAt ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (compKindExactBuf
  concreteCompileComp_canonAtL_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (gen_of_concreteOn_ops
  concreteCompileComp_okAtL_on)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt
  mpArgsOfBundle phaseOK_support_of_answersIn phaseOKG_support_of_answersIn phaseOKG_mono_rel
  ramMPrimCountAt ramPhaseHaltsStepAt_mono haltedPureKindRedSat_eq_cd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
  (HaltedKindRedCodeResidualWide compTwoOpsInst haltedKindWideBaseTransducer
  haltedKindWideTransducer ramPhaseHaltsStepAt_with_memOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat
  haltedPureKindRedSat_opSize_le_cap haltedPureKindRedSat_queriesIn_active
  withCodecSat e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inr_eq_of_le e2eTargetGameCodecSat_qenc_inr)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes
  (hndlKindRes17 hndlKindRes17_rc hndlKindRes17_InvN hndlKindRes17_Reach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindInvN kindReach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindC lowerKindE
  haltedPureKindRedSat_phases_eq_lowerKindC lowerKindC_ret lowerKindC_bind lowerKindC_caseSum_pure
  lowerKindC_ite_pure lowerKindC_ite_nq lowerKindC_caseOpt_pure lowerKindC_caseOpt_nq
  lowerKindC_sample_pure lowerKindC_query_pure lowerKindE_pure pureifyComp pureifyExpr
  compOps_isPure_liftE_kind compOps_isPure_liftC_kind)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KindReach
  KindReach.step_noop compKindQueryCodecSpec17 compKindQueryCode17_canonOn_exact)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps
  extraTblOfTwoOps_ok)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindBij compKindIso
  compKindSampCode e2eActiveTag hwPos zeroStepAtZero zeroStepAtZero_total)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF
  compFullEMF_extOKOn_cap compUnInl_queries queriesIn_compUnInl)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
  (haltedKindWideTransducer_relocBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels phaseOKG_mono)
open Computational.Proofs.WordRAM.Form1.KindHandle (phaseOKG_of_genOKCF)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery
  lawful_keyIndResponse)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length
  wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux advHaltSitesAux)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy liftTy_denote_eq
  liftVal liftVal_heq)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (atomicSmQT prepLocalSmE2EE
  prepLocalSmInTy)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (finishKindClampedE sessHTy)
open Computational.Proofs.E2E.Dsl.KindRedHalted (HaltedKindSubprograms kindRedHalted
  kindHandleHalted kindStartStepHaltedC drvKindHaltedTy mkAtomicTestSessionE
  mkAtomicRevealSpkSkE eval_mkAtomicTestSessionE eval_mkAtomicRevealSpkSkE keyIndQdec_keyIndQenc)
open Computational.Proofs.E2E.Dsl.KindRedHaltedInst (mkKindSubprogramsHaltedClamped)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (env_get_zero env_get_succ)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)

open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase (
  Q_noRevDh hndlKindStepSlack hndlKindStepSlack_bounds hndlKindWrapBaseTransducer
  hndlKindWrapTransducer hndlKindWrapTransducer_relocBitsTight_le
  compKindExactBuf_noRevDh_imp_ne compKindExactBuf_noRevDh_imp_kindQBufOK
  rBase_noRevDh_canon kindInvN_preserved_of_lowMem hndlKindPrologue_dispatch
  stepFuel_hndlWrap_eq support_restrictAnsAt_eq_of_noBadQuery
  simulateQ_restrictAnsAt_liftM_probComp_ki eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki
  eval_lowerKindC_sim wireEval_compKindIso_eq_eval
  ramMPrimCountAt_mono_rem ramMPrimWordsAt_mono_rem
  mem_supportWhere_evalRAMPhase_of_simMPrim evalRAMPhase_post_of_haltsStepAt
  stepFuel_bhGame_two_le_loc mem_gsupp_of_answersIn_loc
  isRight_bound_of_bhTargetAdvPerInstanceBounded_loc)

private instance instBitCodecWChalRevDh {Pt : Type} (S : Setup) (ℓ : ℕ) :
    BitCodec ((MPrimGA ℓ Pt + keyIndSpec S).Range (.inr .revealDhSecrets)) :=
  inferInstanceAs (BitCodec KeyIndResponse)

set_option maxHeartbeats 1200000 in
/-- **HNDL Stage-2 Chain Certificate (`hndlKindWrap_chain`):**
proves static bounds, time-slack arithmetic, and `HndlKindChainWithin` on `hndlKindWrapTransducer`. -/
theorem hndlKindWrap_chain {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ)
    (hLaw : LawfulBitCodec Pt)
    (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (_hP : CryptoWellFormedPrimitivesδ P)
    (_hSpqr : SpqrOutBounded P)
    (_hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hWin : RAMWordWindow w) (_hnMin : modelWireMin ≤ n)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hObl : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations.KindP6Obligations
      S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w (hndlCliWireBound S b qStart n) hWin
      b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w (hndlCliWireBound S b qStart n)
        (mpArgsOfBundle ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩) hWin hLaw hPtWidth)) :
    let n_h := hndlCliWireBound S b qStart n
    let nIO := sessionIOBound ℓ qep n_h
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let res := hndlKindRes17 S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl
    let R_wrap := hndlKindWrapTransducer S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth res
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let T_R_wrap := ramTime c_min qTot nIO + qTot * (nIO + 1)
    let c_R_exec := c_min
    let W_R_exec := 21800 * c_min + 32 * (qTot * (nIO + 1))
    R_wrap.r ≤ 256 ∧
    relocTransducer1BitsTight R_wrap ≤ 341000000 ∧
    R_wrap.initP.length + R_wrap.handleP.length + R_wrap.finishP.length ≤ 600300 ∧
    2 * T_R_wrap + 12 * W_R_exec + 128 * c_R_exec ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
    HndlKindChainWithin (Pt := Pt) S ℓ b b_ki qStart w nIO qTot (cnt 0) (cnt 1)
      S_R T_R_wrap c_R_exec W_R_exec R_wrap := by
  intro n_h nIO qDR qTot cnt c_min MP b_ki res R_wrap
  let qInst := Finset.sup (Finset.range qStart) qs
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst.ptWidth_eq_and_le hPtWidth).2.2
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  let hw0 : 0 < w := hwPos hWin
  have hwB : 35 ≤ 2 ^ w := by
    have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64; omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let MP_args := mpArgsOfBundle MP
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n_h MP_args hWin hLaw hPtWidth
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  let extraTbl := extraTblOfTwoOps twoOps
  let E := compFullEMF ℓ Pt w extraTbl
  let sc := compKindSampCode S ℓ Pt MP_args w hw0
  let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n_h hWin b qStart qs twoOps qcs res
  let R_wrapBase := hndlKindWrapBaseTransducer S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth res
  let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
    modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
  let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansClassic : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)
  let ansChal : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S b_ki)
  let Δ_step := hndlKindStepSlack S b_ki w
  let mMax := max 1 (wordsFor w (11 + hndlKeyIndAnsChal S b_ki .revealDhSecrets))
  let kindQBufOK : ℕ → List Bool → Prop := fun _ qbs =>
    match qbs with
    | false :: _ => True
    | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq
  have hrc : res.rc = kindNatRC S ℓ MP qep w n_h hWin b qStart qs twoOps qcs :=
    hndlKindRes17_rc S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl
  have hInvNEq : res.InvN = kindInvN S ℓ MP qep w n_h hWin b qStart qs twoOps qcs :=
    hndlKindRes17_InvN S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl
  have hReachEq : res.Reach = kindReach S ℓ MP qep w n_h hWin b qStart qs :=
    hndlKindRes17_Reach S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl
  obtain ⟨hrWrap, hRelocWrap, hLenWrap⟩ :=
    hndlKindWrapTransducer_relocBitsTight_le S ℓ MP qep w n_h hWin b qStart qs
      hLaw hPtWidth hW res hrc
  obtain ⟨hChalLeIO, hmMaxLtHB, hDeltaLeIO⟩ := hndlKindStepSlack_bounds S ℓ qep b qStart n w hw64
  have hLawW : LawfulBitCodec W_chal.Domain :=
    lawfulBitCodec_sum (Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful.lawful_mPrimG_domain (ℓ := ℓ) (Pt := Pt) hLaw)
      (lawful_keyIndQuery S)
  -- Time budget arithmetic (`T_R_wrap = ramTime c_min qTot nIO + qTot * (nIO + 1)`)
  let T_R_base := ramTime c_min qTot nIO
  let T_R_wrap := T_R_base + qTot * (nIO + 1)
  let c_R_exec := c_min
  let W_R_exec := 21800 * c_min + 32 * (qTot * (nIO + 1))
  have hBudWrap : 2 * T_R_wrap + 12 * W_R_exec + 128 * c_R_exec ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := by
    have hqLe : qTot * (nIO + 1) ≤ (qTot + 1) * (nIO + 1) :=
      Nat.mul_le_mul_right (nIO + 1) (Nat.le_succ qTot)
    have hRamGe : 65536 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) ≤ ramTime c_min qTot nIO := by
      unfold ramTime ramTimeK ramQueryIOK ramTime0; clear * -; omega
    dsimp only [T_R_wrap, T_R_base, c_R_exec, W_R_exec]; clear * - hqLe hRamGe; omega
  -- Pull base time & cost bounds from `res` (exact same calculation as `haltedKindWideTransducer_bundle`)
  have hcc64 : (e2eTargetGameCodecSat S ℓ Pt w).codecCost ≤ 64 := by
    simp only [e2eTargetGameCodecSat, CryptoVerification.E2E.e2eTargetGameCodec]; decide
  have hRkCd := haltedPureKindRedSat_eq_cd S ℓ MP_args qep w hWin b qStart qDR qInst
  obtain ⟨⟨hBK_u, hcW_u, hc0_u⟩, hover_u⟩ := res.over_unif
  have hTimeCd := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.haltedPureKindRedCd_time_le_modelRAMTime_sessionIO
    S ℓ Pt MP_args 35 qep w n_h hw0 b qStart qs (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hcc64
    E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qcs.qc)
    res.rc [res.f0, res.f1] hover_u hBK_u hcW_u hc0_u
  dsimp only at hTimeCd
  rw [← hRkCd] at hTimeCd
  obtain ⟨_, hTotTime⟩ := hTimeCd
  obtain ⟨hB_k, hXF_k, hf0_k, hf1_k, hXF_sc, hXa_sc, hXb_sc, hk_sum, hk0⟩ := res.kind_params
  obtain ⟨hKB_base, _⟩ := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.ramKindBudget_wide_sessionIO
    S ℓ MP res.B_orig res.cXF qep w n_h hw64 hWin b qStart qs E
    (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qcs.qc)
    res.rc res.f0 res.f1 hB_k hXF_k hf0_k hf1_k hXF_sc hXa_sc hXb_sc hk_sum hk0
  have hUnCost := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.redsHalted_kindRed_unlifted_costs_le
    (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT b qStart qs
  dsimp only at hUnCost
  obtain ⟨hUnCostU, hUnCostK⟩ := hUnCost
  obtain ⟨hcI, hcF, hcS0, hcS1, hwI, hwF, hwS0, hwS1⟩ := res.cw_caps_le
  let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
  set R_orig := Re.kindRed
  -- Base phase-halting + no-`.revealDhSecrets` canonical query certs on `R_base`
  obtain ⟨hHInit, hHStep, hHFin⟩ := res.phases_halt
  obtain ⟨hCanInit0, hCanStepNoRev, hCanFin0⟩ :=
    rBase_noRevDh_canon S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hW res
  have hAnsEqNoRev : ∀ q : W_chal.Domain, q ≠ .inr .revealDhSecrets →
      ansClassic q = ansChal q := by
    intro q hne
    rcases q with mq | kq
    · rfl
    · exact (hndlKeyIndAnsChal_eq_classic_of_ne S b_ki (fun h => hne (congrArg Sum.inr h))).symm
  -- Transfer `R_base.initP`, `R_base.finishP`, and non-`.revealDhSecrets` `R_base.handleP` to `ansChal`
  have hInitChal :
      RAMPhaseHaltsStepAt W_chal w R_base.initP R_base.tInit R_base.tInit S_R ansChal memOK
        (fun _ snap₀ => ∃ s₀, res.InvN qTot snap₀ s₀ ∧ res.Reach qTot s₀)
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere W_chal w kindQBufOK R_base.initP R_base.tInit ansChal
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.initP R_base.tInit res.cInit ansChal
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.initP R_base.tInit res.wInit ansChal
        (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
    have hTr := fun c₀ (hl : ramLoad w (RAMSnapshot.empty numRegs) (BitCodec.encode ()) = some c₀) =>
      ramRun_transfer_of_noBadQuery (Q := R_base.tInit) (S := S_R) (ans₂ := ansChal) (memOK := memOK)
        (post := fun _ snap₀ => ∃ s₀, res.InvN qTot snap₀ s₀ ∧ res.Reach qTot s₀)
        hLawW (fun _ _ hf => False.elim hf) (c_rem := res.cInit) (W_rem := res.wInit)
        (hCanInit0 c₀ hl)
    obtain ⟨c₀, hl₀, hHI₀⟩ := hHInit.1
    refine ⟨⟨c₀, hl₀, (hTr c₀ hl₀).2.1 hHI₀⟩,
      fun c hl => Computational.Proofs.WordRAM.Compile.CanonQueries.ramCanonQueriesWhere_mono
        W_chal (fun _ _ hf => False.elim hf) _ _ _ _ _ (hTr c hl).1,
      fun c hl => (hTr c hl).2.2.1 (hHInit.2.2.1 c hl),
      fun c hl => (hTr c hl).2.2.2 (hHInit.2.2.2 c hl)⟩
  have hFinChal : ∀ m snap s (b_out : Bool),
      m ≤ qTot → res.InvN m snap s → res.Reach m s → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R_base.finishP R_base.tFin R_base.tFin S_R ansChal memOK
        (fun _ _ => True) snap (BitCodec.encode b_out) ∧
      RAMPhaseCanonQueriesWhere W_chal w kindQBufOK R_base.finishP R_base.tFin ansChal
        snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.finishP R_base.tFin res.cFin ansChal
        snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.finishP R_base.tFin res.wFin ansChal
        snap (BitCodec.encode b_out) := by
    intro m snap s b_out hm hI hR hM
    obtain ⟨hHF, -, hMC, hMW⟩ := hHFin m snap s b_out hm hI hR hM
    have hCan0 := hCanFin0 m snap s b_out hm hI hR
    have hTr := fun c₀ (hl : ramLoad w snap (BitCodec.encode b_out) = some c₀) =>
      ramRun_transfer_of_noBadQuery (Q := R_base.tFin) (S := S_R) (ans₂ := ansChal) (memOK := memOK)
        (post := fun _ _ => True) hLawW (fun _ _ hf => False.elim hf)
        (c_rem := res.cFin) (W_rem := res.wFin) (hCan0 c₀ hl)
    obtain ⟨c₀, hl₀, hHF₀⟩ := hHF
    refine ⟨⟨c₀, hl₀, (hTr c₀ hl₀).2.1 hHF₀⟩,
      fun c hl => Computational.Proofs.WordRAM.Compile.CanonQueries.ramCanonQueriesWhere_mono
        W_chal (fun _ _ hf => False.elim hf) _ _ _ _ _ (hTr c hl).1,
      fun c hl => (hTr c hl).2.2.1 (hMC c hl),
      fun c hl => (hTr c hl).2.2.2 (hMW c hl)⟩
  have hStepNoRevChal : ∀ m snap s (gq : (BhGA S ℓ).Domain),
      m < qTot → res.InvN (m + 1) snap s → res.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → memOK snap.touched →
      gq ≠ .inl (.inl .revealDhSecrets) →
      let tH := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq
      let ki := bhQueryKind gq
      RAMPhaseHaltsStepAt W_chal w R_base.handleP tH tH S_R ansChal memOK
        (fun outBits snap' =>
          outBits ≠ [] →
            (∃ ans : (BhGA S ℓ).Range gq,
              BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
                BitCodec.encode gq ++ outBits) ∧
            outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
            BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
            ∃ s', res.InvN m snap' s' ∧ res.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W_chal w kindQBufOK R_base.handleP tH ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimCountAt W_chal w R_base.handleP tH (res.cStepK ki) ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W_chal w R_base.handleP tH (res.wStepK ki) ansChal
        snap (BitCodec.encode gq) := by
    intro m snap s gq hm hI hR hgq hM hne tH ki
    obtain ⟨hHS, -, hMC, hMW⟩ := hHStep m snap s gq hm hI hR hgq hM
    have hCan0 := hCanStepNoRev m snap s gq hm hI hR hgq hne
    have hBufEq : ∀ rawLen bs,
        compKindExactBuf S MP_args hw0 (Q_noRevDh S ℓ w MP_args hw0) rawLen bs →
        ∃ q : W_chal.Domain, bs = BitCodec.encode q ∧ ansClassic q = ansChal q := by
      intro rawLen bs hbuf
      obtain ⟨q, hbs, hqne⟩ := compKindExactBuf_noRevDh_imp_ne S ℓ w MP_args hw0 hbuf
      exact ⟨q, hbs, hAnsEqNoRev q hqne⟩
    have hTr := fun c₀ (hl : ramLoad w snap (BitCodec.encode gq) = some c₀) =>
      ramRun_transfer_of_noBadQuery (Q := tH) (S := S_R) (ans₂ := ansChal) (memOK := memOK)
        (post := fun outBits snap' =>
          outBits ≠ [] →
            (∃ ans : (BhGA S ℓ).Range gq,
              BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
                BitCodec.encode gq ++ outBits) ∧
            outBits.length ≤ bhAnsBudgetTight S ℓ gq ∧
            BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
            ∃ s', res.InvN m snap' s' ∧ res.Reach m s')
        hLawW hBufEq (c_rem := res.cStepK ki) (W_rem := res.wStepK ki) (hCan0 c₀ hl)
    obtain ⟨c₀, hl₀, hHS₀⟩ := hHS
    refine ⟨⟨c₀, hl₀, (hTr c₀ hl₀).2.1 hHS₀⟩,
      fun c hl => Computational.Proofs.WordRAM.Compile.CanonQueries.ramCanonQueriesWhere_mono
        W_chal (fun rawLen bs hbuf => by
          rcases bs with _ | ⟨_ | _, _⟩ <;>
            exact compKindExactBuf_noRevDh_imp_kindQBufOK S ℓ w MP_args hw0 (rawLen := rawLen) hbuf)
        _ _ _ _ _ (hTr c hl).1,
      fun c hl => (hTr c hl).2.2.1 (hMC c hl),
      fun c hl => (hTr c hl).2.2.2 (hMW c hl)⟩
  -- Helper: `ramLoad` lifts cleanly from `proj8 snap` to `snap` (identical `touched` & `Fits`)
  have hLoadProj : ∀ (snap : RAMSnapshot (R_base.r + 8)) (bs : List Bool) (c₁ : RAMCfg R_base.r),
      ramLoad w (proj8 snap) bs = some c₁ →
      ∃ c₀ : RAMCfg (R_base.r + 8), ramLoad w snap bs = some c₀ ∧ CfgLiftRel 0 0 c₀ c₁ := by
    intro snap bs c₁ hL1
    unfold ramLoad at hL1 ⊢; dsimp only at hL1 ⊢
    by_cases hFit : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1)
    · simp only [hFit] at hL1 ⊢
      injection hL1 with hc1; subst hc1
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hFit] at hL1; cases hL1
  have hLoadUnproj : ∀ (snap : RAMSnapshot (R_base.r + 8)) (bs : List Bool) (c₀ : RAMCfg (R_base.r + 8)),
      ramLoad w snap bs = some c₀ →
      ∃ c₁ : RAMCfg R_base.r, ramLoad w (proj8 snap) bs = some c₁ ∧ CfgLiftRel 0 0 c₀ c₁ := by
    intro snap bs c₀ hL0
    unfold ramLoad at hL0 ⊢; dsimp only at hL0 ⊢
    by_cases hFit : Fits w bs.length ∧ Fits w ((packBits w bs).length + 1)
    · simp only [hFit] at hL0 ⊢
      injection hL0 with hc0; subst hc0
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hFit] at hL0; cases hL0
  -- Slice lemmas for `liftRegs8` and `hndlKindPrologue w ++ shiftLift8 44 R_base.handleP`
  have hSliceLift : ∀ (p₀ : RAMProgram R_base.r) k,
      (liftRegs8 p₀)[k + 0]? = (p₀[k]?).map (shiftLiftInstr8 0) := fun p₀ k => by
    simp [liftRegs8, shiftLift8]
  have hSliceHandle : ∀ k,
      (hndlKindPrologue (r := R_base.r) w ++ shiftLift8 44 R_base.handleP)[k + 44]? =
        (R_base.handleP[k]?).map (shiftLiftInstr8 44) := fun k => by
    rw [List.getElem?_append_right (by rw [hndlKindPrologue_length]; omega),
      hndlKindPrologue_length, Nat.add_sub_cancel, shiftLift8, List.getElem?_map]
  have hSliceRev : ∀ j < 34,
      (hndlKindPrologue (r := R_base.r) w ++ shiftLift8 44 R_base.handleP)[10 + j]? =
        (revDhHandlerCode (r := R_base.r) w 443 11 10)[j]? := fun j hj => by
    rw [List.getElem?_append_left (by rw [hndlKindPrologue_length]; omega)]
    unfold hndlKindPrologue
    have hL10 : ([RAMInstr.const s0 0, .load s1 s0, .const s2 12, .branch (.eq s1 s2) 5, .jump 44,
        .const s0 1, .load s3 s0, .const s2 884, .branch (.eq s3 s2) 10, .jump 44] :
        RAMProgram (R_base.r + 8)).length = 10 := rfl
    rw [List.getElem?_append_right (by rw [hL10]; omega), hL10, Nat.add_sub_cancel_left]
  -- Lift `R_wrapBase.initP`, `R_wrapBase.finishP`, `R_wrapBase.handleP` under `ansChal`
  have hWrapInit :
      RAMPhaseHaltsStepAt W_chal w R_wrapBase.initP R_wrapBase.tInit R_wrapBase.tInit S_R ansChal memOK
        (fun _ snap₀ => ∃ s₀, res.InvN qTot (proj8 snap₀) s₀ ∧ res.Reach qTot s₀)
        (RAMSnapshot.empty R_wrapBase.r) (BitCodec.encode ()) ∧
      RAMPhaseCanonQueriesWhere W_chal w kindQBufOK R_wrapBase.initP R_wrapBase.tInit ansChal
        (RAMSnapshot.empty R_wrapBase.r) (BitCodec.encode ()) ∧
      RAMPhaseMPrimCountAt W_chal w R_wrapBase.initP R_wrapBase.tInit res.cInit ansChal
        (RAMSnapshot.empty R_wrapBase.r) (BitCodec.encode ()) ∧
      RAMPhaseMPrimWordsAt W_chal w R_wrapBase.initP R_wrapBase.tInit res.wInit ansChal
        (RAMSnapshot.empty R_wrapBase.r) (BitCodec.encode ()) := by
    obtain ⟨⟨c₁, hL1, hH1⟩, hC1, hM1, hW1⟩ := hInitChal
    have hProjEmpty : proj8 (RAMSnapshot.empty R_wrapBase.r) = RAMSnapshot.empty R_base.r := rfl
    obtain ⟨c₀, hL0, hRel0⟩ := hLoadProj (RAMSnapshot.empty R_wrapBase.r) (BitCodec.encode ()) c₁
      (by rwa [hProjEmpty])
    refine ⟨⟨c₀, hL0, Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramRunHaltsAt_shiftLift8
        (off := 0) (Δt := 0) (hSliceLift R_base.initP) le_rfl R_base.tInit R_base.tInit le_rfl hRel0 hH1⟩,
      fun c hl => by
        obtain ⟨c', hl', hRel'⟩ := hLoadUnproj _ _ c hl
        rw [hProjEmpty] at hl'
        exact Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramCanonQueriesWhere_shiftLift8
          (off := 0) (Δt := 0) (hSliceLift R_base.initP) le_rfl le_rfl R_base.tInit hRel' (hC1 c' hl'),
      fun c hl => by
        obtain ⟨c', hl', hRel'⟩ := hLoadUnproj _ _ c hl
        rw [hProjEmpty] at hl'
        have hcEq : c' = c₁ := Option.some.inj (hl'.symm.trans hL1); subst hcEq
        exact (ramMPrim_shiftLift8 (off := 0) (steps := 0) (W_rem := 0)
          (hSliceLift R_base.initP) le_rfl le_rfl hRel' hH1).1 (hM1 c' hl'),
      fun c hl => by
        obtain ⟨c', hl', hRel'⟩ := hLoadUnproj _ _ c hl
        rw [hProjEmpty] at hl'
        have hcEq : c' = c₁ := Option.some.inj (hl'.symm.trans hL1); subst hcEq
        exact (ramMPrim_shiftLift8 (off := 0) (steps := 0) (c_rem := 0)
          (hSliceLift R_base.initP) le_rfl le_rfl hRel' hH1).2 (hW1 c' hl')⟩
  have hWrapFin : ∀ m (snap : RAMSnapshot R_wrapBase.r) s (b_out : Bool),
      m ≤ qTot → res.InvN m (proj8 snap) s → res.Reach m s → memOK snap.touched →
      RAMPhaseHaltsStepAt W_chal w R_wrapBase.finishP R_wrapBase.tFin R_wrapBase.tFin S_R ansChal memOK
        (fun _ _ => True) snap (BitCodec.encode b_out) ∧
      RAMPhaseCanonQueriesWhere W_chal w kindQBufOK R_wrapBase.finishP R_wrapBase.tFin ansChal
        snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimCountAt W_chal w R_wrapBase.finishP R_wrapBase.tFin res.cFin ansChal
        snap (BitCodec.encode b_out) ∧
      RAMPhaseMPrimWordsAt W_chal w R_wrapBase.finishP R_wrapBase.tFin res.wFin ansChal
        snap (BitCodec.encode b_out) := by
    intro m snap s b_out hm hI hR hM
    obtain ⟨⟨c₁, hL1, hH1⟩, hC1, hM1, hW1⟩ := hFinChal m (proj8 snap) s b_out hm hI hR hM
    obtain ⟨c₀, hL0, hRel0⟩ := hLoadProj snap (BitCodec.encode b_out) c₁ hL1
    refine ⟨⟨c₀, hL0, Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramRunHaltsAt_shiftLift8
        (off := 0) (Δt := 0) (hSliceLift R_base.finishP) le_rfl R_base.tFin R_base.tFin le_rfl hRel0 hH1⟩,
      fun c hl => by
        obtain ⟨c', hl', hRel'⟩ := hLoadUnproj snap _ c hl
        exact Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramCanonQueriesWhere_shiftLift8
          (off := 0) (Δt := 0) (hSliceLift R_base.finishP) le_rfl le_rfl R_base.tFin hRel' (hC1 c' hl'),
      fun c hl => by
        obtain ⟨c', hl', hRel'⟩ := hLoadUnproj snap _ c hl
        have hcEq : c' = c₁ := Option.some.inj (hl'.symm.trans hL1); subst hcEq
        exact (ramMPrim_shiftLift8 (off := 0) (steps := 0) (W_rem := 0)
          (hSliceLift R_base.finishP) le_rfl le_rfl hRel' hH1).1 (hM1 c' hl'),
      fun c hl => by
        obtain ⟨c', hl', hRel'⟩ := hLoadUnproj snap _ c hl
        have hcEq : c' = c₁ := Option.some.inj (hl'.symm.trans hL1); subst hcEq
        exact (ramMPrim_shiftLift8 (off := 0) (steps := 0) (c_rem := 0)
          (hSliceLift R_base.finishP) le_rfl le_rfl hRel' hH1).2 (hW1 c' hl')⟩
  -- Key step lemma on `R_wrapBase.handleP` (both `.revealDhSecrets` and non-`.revealDhSecrets` arms!)
  have hWrapStep : ∀ m (snap : RAMSnapshot R_wrapBase.r) s (gq : (BhGA S ℓ).Domain),
      m < qTot → res.InvN (m + 1) (proj8 snap) s → res.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → memOK snap.touched →
      let tH := stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) gq
      let ki := bhQueryKind gq
      RAMPhaseHaltsStepAt W_chal w R_wrapBase.handleP tH tH S_R ansChal memOK
        (fun outBits snap' =>
          outBits ≠ [] →
            (∃ ans : (BhGA S ℓ).Range gq,
              BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
                BitCodec.encode gq ++ outBits) ∧
            outBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
            BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
            ∃ s', res.InvN m (proj8 snap') s' ∧ res.Reach m s')
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere W_chal w kindQBufOK R_wrapBase.handleP tH ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimCountAt W_chal w R_wrapBase.handleP tH (res.cStepK ki) ansChal
        snap (BitCodec.encode gq) ∧
      RAMPhaseMPrimWordsAt W_chal w R_wrapBase.handleP tH (res.wStepK ki) ansChal
        snap (BitCodec.encode gq) := by
    intro m snap s gq hm hI hR hgq hM tH ki
    let tH_base := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq
    have htHEq : tH = tH_base + Δ_step := stepFuel_hndlWrap_eq w R_base Δ_step gq
    have hDeltaGe52 : 52 ≤ Δ_step := by dsimp only [Δ_step, hndlKindStepSlack]; omega
    have hNioFits : Fits w (nIO + 2 ^ 20 + w) := by
      have hW0 : 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
          modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1 < 2 ^ w := by
        have hLog := Nat.lt_pow_succ_log_self (by decide : 1 < 2)
          (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
            modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1)
        have hW' := hW
        unfold RAMWidthOK at hW'
        have hLogMono := Nat.log_mono_right (b := 2) (Nat.le_mul_of_pos_right
          (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
            modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) (show 0 < w + 1 by omega))
        have hPowLe : 2 ^ (Nat.log 2 (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
            modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) + 1) ≤ 2 ^ w :=
          Nat.pow_le_pow_right (by decide) (by dsimp only [nIO, n_h] at hLogMono ⊢; clear * - hW' hLogMono; omega)
        exact lt_of_lt_of_le hLog hPowLe
      have hmt : 1024 * (nIO + 1) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
        have hmul : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := by
          have h := Nat.mul_le_mul_right (nIO + 1) (show 1 ≤ qTot + 1 by omega)
          rw [one_mul] at h; exact h
        have hrt : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
          dsimp only [qTot, qDR, modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]
          clear * -; omega
        clear * - hmul hrt; omega
      have hnIOGe : 2 ^ 28 ≤ nIO := by
        dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; clear * -; omega
      have h1 : nIO + 2 ^ 20 + w ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
          modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO := by
        clear * - hmt hnIOGe hw192; omega
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (Nat.le_succ _) hW0)
    by_cases hRev : gq = .inl (.inl .revealDhSecrets)
    · subst hRev
      have hPack1 : (packBits w (BitCodec.encode
          (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))).length = 1 := by
        rw [packBits_length hw0]
        change wordsFor w encInRevDhBits.length = 1
        rw [encInRevDhBits_len]; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
        rw [show 12 + w - 1 = 11 + 1 * w by omega, Nat.add_mul_div_right _ _ hw0,
          Nat.div_eq_of_lt (by omega)]
      have hFit12 : Fits w (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)).length := by
        change Fits w encInRevDhBits.length; rw [encInRevDhBits_len]
        exact lt_of_lt_of_le (by decide) hPow64
      have hFitPack2 : Fits w ((packBits w (BitCodec.encode
          (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))).length + 1) := by
        rw [hPack1]; exact lt_of_lt_of_le (by decide) hPow64
      have hL0 : ramLoad w snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) =
          some ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0
            ((BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)).length ::
              packBits w (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)))⟩,
            0, 0, snap.touched ∪ Finset.range ((packBits w (BitCodec.encode
              (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))).length + 1)⟩ := by
        unfold ramLoad; simp only [hFit12, hFitPack2, and_self, ↓reduceIte]
      obtain ⟨c₁, hL1, _⟩ := hLoadUnproj snap _ _ hL0
      set c₀ := RAMCfg.mk 0 ⟨snap.data.regs, writeWords snap.data.mem 0
        ((BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)).length ::
          packBits w (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)))⟩
        0 0 (snap.touched ∪ Finset.range ((packBits w (BitCodec.encode
          (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))).length + 1))
      have hmMaxLtSR : mMax < S_R := by
        have hHB : compNatHB nIO < S_R := by
          have hmul : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := by
            have h := Nat.mul_le_mul_right (nIO + 1) (show 1 ≤ qTot + 1 by omega)
            rw [one_mul] at h; exact h
          have hrt : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
            dsimp only [qTot, qDR, modelRAMTime, ramTime, ramTimeK, ramQueryIOK, ramTime0]
            clear * -; omega
          have hnIOGe : 2 ^ 28 ≤ nIO := by
            dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; clear * -; omega
          dsimp only [S_R]; unfold compNatHB; clear * - hmul hrt hnIOGe; omega
        exact lt_trans hmMaxLtHB hHB
      have hBaseMem : memOK (Finset.range S_R) := fun a ha => Finset.mem_range.mp ha
      have hBaseCard : (Finset.range S_R).card ≤ S_R := by simp
      have hRangeSub : Finset.range mMax ⊆ Finset.range S_R :=
        Finset.range_mono (Nat.le_of_lt hmMaxLtSR)
      have hTch0Sub : c₀.touched ⊆ Finset.range S_R := by
        intro a ha
        simp only [c₀, Finset.mem_union, Finset.mem_range] at ha ⊢
        rcases ha with h1 | h2
        · exact hM a h1
        · rw [hPack1] at h2
          have hm1 : 1 ≤ mMax := le_max_left _ _
          clear * - h2 hm1 hmMaxLtSR; omega
      have hCard0 : c₀.touched.card ≤ S_R := (Finset.card_le_card hTch0Sub).trans hBaseCard
      have hMem0 : memOK c₀.touched := fun a ha => Finset.mem_range.mp (hTch0Sub ha)
      have h10LeTH : 10 ≤ tH := by clear * - htHEq hDeltaGe52; omega
      obtain ⟨cP, hPE, hpcP, htP, hqP, hmemP, hembP, htchP⟩ :=
        (hndlKindPrologue_dispatch hw64 R_base.handleP memOK snap (.inl (.inl .revealDhSecrets))
          hL0 hL1 h10LeTH hCard0 hMem0).1 rfl
      have hQ0Enc : BitCodec.encode (.inr .revealDhSecrets : W_chal.Domain) = encOutRevDhKiBits := rfl
      have hQ0Dec : BitCodec.decode (α := W_chal.Domain)
          (BitCodec.encode (.inr .revealDhSecrets : W_chal.Domain)) =
          some (.inr .revealDhSecrets, []) := by
        simpa using hLawW (.inr .revealDhSecrets) []
      have hPairEnc : ∀ ans : KeyIndResponse,
          (BitCodec.encode (⟨.inr .revealDhSecrets, ans⟩ : Σ q' : W_chal.Domain, W_chal.Range q')).drop 11 =
            BitCodec.encode ans ∧
          11 ≤ (BitCodec.encode (⟨.inr .revealDhSecrets, ans⟩ : Σ q' : W_chal.Domain, W_chal.Range q')).length := by
        intro ans
        have hE : BitCodec.encode (⟨.inr .revealDhSecrets, ans⟩ : Σ q' : W_chal.Domain, W_chal.Range q') =
            BitCodec.encode (.inr .revealDhSecrets : W_chal.Domain) ++ BitCodec.encode ans := rfl
        rw [hE, hQ0Enc]
        refine ⟨by rw [List.drop_append_of_le_length (by rw [encOutRevDhKiBits_len]),
          List.drop_eq_nil_of_le (by rw [encOutRevDhKiBits_len]), List.nil_append],
          by simp [encOutRevDhKiBits_len]⟩
      let qBufRev : ℕ → List Bool → Prop := fun _ bs => bs = BitCodec.encode (.inr .revealDhSecrets : W_chal.Domain)
      have hDeltaEq : Δ_step = 22 * mMax + 30 := rfl
      have hExec := revDhHandlerCode_exec (W := MPrimGA ℓ Pt + keyIndSpec S) (w := w) (qConst := 443) (qLen := 11)
        (basePC := 10) (T := tH) (Q := tH) (S := S_R) (fuel := tH - 8)
        (memOK := memOK) (fun _ _ hSub hm' a ha => hm' a (hSub ha))
        (ansW := ansChal) (qBufOK := qBufRev)
        (post := fun outBits snap' =>
          outBits ≠ [] →
            (∃ ans : (BhGA S ℓ).Range (.inl (.inl .revealDhSecrets)),
              BitCodec.encode (⟨.inl (.inl .revealDhSecrets), ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
                BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) ++ outBits) ∧
            outBits.length ≤ hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) ∧
            BhAnsWordWFSat w S ℓ (.inl (.inl .revealDhSecrets))
              ((bhGame S ℓ).decR (.inl (.inl .revealDhSecrets)) outBits) ∧
            ∃ s', res.InvN m (proj8 snap') s' ∧ res.Reach m s')
        R_wrapBase.handleP hSliceRev (by decide) (by omega) (.inr .revealDhSecrets)
        (by rw [hQ0Enc]; exact encOutRevDhKiBits_len) (by rw [hQ0Enc]; exact encOutRevDhKiBits_nat)
        hQ0Dec rfl hPairEnc cP hpcP mMax le_rfl (Finset.range S_R)
        hBaseCard hBaseMem hRangeSub (by rw [htchP]; exact hTch0Sub)
        (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by omega) hPow64)
        (lt_of_le_of_lt (by
          change 11 + hndlKeyIndAnsChal S b_ki .revealDhSecrets + w - 1 ≤ nIO + 2 ^ 20 + w
          dsimp only [b_ki, nIO, n_h] at hChalLeIO ⊢
          clear * - hChalLeIO; omega) hNioFits)
        (lt_of_le_of_lt (by
          have h1 : mMax ≤ nIO + 1 := by
            have hD : 22 * mMax + 30 ≤ nIO + 1 := hDeltaLeIO
            clear * - hD; omega
          clear * - h1; omega) hNioFits)
        (by clear * - htHEq hDeltaGe52 hqP; omega)
        (by clear * - htHEq htP hDeltaEq; omega)
        (by clear * - htHEq hDeltaEq; omega)
        (fun (ans : KeyIndResponse) c' hSh hMemHi hRegsC _ _ _ => by
          have hLenOut : (BitCodec.encode ans).length ≤ hndlKeyIndAnsChal S b_ki .revealDhSecrets := by
            have hE : (BitCodec.encode (⟨.inr .revealDhSecrets, ans⟩ : Σ q' : W_chal.Domain, W_chal.Range q')).length =
                11 + (BitCodec.encode ans).length := by
              change (BitCodec.encode (.inr .revealDhSecrets : W_chal.Domain) ++ BitCodec.encode ans).length = _
              rw [List.length_append, hQ0Enc, encOutRevDhKiBits_len]
            have hSh' : 11 + (BitCodec.encode ans).length ≤ 11 + hndlKeyIndAnsChal S b_ki .revealDhSecrets := by
              rw [← hE]; exact hSh
            clear * - hSh'; omega
          have hRegsEq : (proj8 ⟨c'.data, c'.touched⟩).data.regs = (proj8 snap).data.regs := by
            funext j; exact (hRegsC j).trans (hembP j)
          have hMemHiSnap : ∀ a ≥ compNatHB nIO,
              (proj8 ⟨c'.data, c'.touched⟩).data.mem a = (proj8 snap).data.mem a := by
            intro a ha
            have h1 := hMemHi a (le_trans (Nat.le_of_lt hmMaxLtHB) ha)
            have h2 : cP.data.mem a = c₀.data.mem a := congrFun hmemP a
            have h3 : c₀.data.mem a = snap.data.mem a := by
              dsimp only [c₀]
              apply writeWords_input_ge
              rw [hPack1]; unfold compNatHB at ha; omega
            exact h1.trans (h2.trans h3)
          rw [hInvNEq] at hI ⊢; rw [hReachEq] at hR ⊢
          obtain ⟨hI', hR'⟩ := kindInvN_preserved_of_lowMem S ℓ MP qep w n_h hWin b qStart qs
            hLaw hPtWidth hI hR hRegsEq hMemHiSnap
          exact ⟨⟨ans, rfl⟩, hLenOut, trivial, s, hI', hR'⟩)
      have hfEq : 8 + (tH - 8) = tH := Nat.add_sub_cancel' (by clear * - htHEq hDeltaGe52; omega)
      have hHaltAll := hPE.ramRunHaltsAt (Nat.zero_le _) hExec.1
      rw [hfEq] at hHaltAll
      have hCanAll := hPE.ramCanonQueriesWhere hExec.2.1
      rw [hfEq] at hCanAll
      have hMpZero := ramMPrim_zero_of_noFalseHead (fun _ bs hbs => by rw [hbs]; simp [hQ0Enc, encOutRevDhKiBits]) hCanAll
      refine ⟨⟨c₀, hL0, hHaltAll⟩,
        fun c hl => by
          have hc : c = c₀ := Option.some.inj (hl.symm.trans hL0); subst hc
          exact Computational.Proofs.WordRAM.Compile.CanonQueries.ramCanonQueriesWhere_mono
            W_chal (fun _ bs hbs => by rw [hbs]; exact ⟨.revealDhSecrets, rfl⟩) _ _ _ _ _ hCanAll,
        fun c hl => by
          have hc : c = c₀ := Option.some.inj (hl.symm.trans hL0); subst hc
          exact ramMPrimCountAt_mono_rem
            (Nat.zero_le _) hMpZero.1,
        fun c hl => by
          have hc : c = c₀ := Option.some.inj (hl.symm.trans hL0); subst hc
          exact ramMPrimWordsAt_mono_rem
            (Nat.zero_le _) hMpZero.2⟩
    · -- Non-`.revealDhSecrets` arm: `hndlKindPrologue` jumps to PC 44 in `steps ≤ 9`, then `shiftLift8 44 R_base.handleP`
      obtain ⟨⟨c₁, hL1, hH1⟩, hC1, hM1, hW1⟩ := hStepNoRevChal m (proj8 snap) s gq hm hI hR hgq hM hRev
      obtain ⟨c₀, hL0, hRel0⟩ := hLoadProj snap (BitCodec.encode gq) c₁ hL1
      have hTch0Sub : c₀.touched ⊆ Finset.range S_R := by
        unfold ramLoad at hL0; dsimp only at hL0
        by_cases hFit : Fits w (BitCodec.encode gq).length ∧ Fits w ((packBits w (BitCodec.encode gq)).length + 1)
        · simp only [hFit] at hL0; injection hL0 with hc0; rw [← hc0]
          intro a ha
          simp only [Finset.mem_union, Finset.mem_range] at ha ⊢
          rcases ha with h1 | h2
          · exact hM a h1
          · have hPL : (packBits w (BitCodec.encode gq)).length ≤ nIO := by
              rw [packBits_length hw0]
              exact (wordsFor_le_self w _).trans hgq
            dsimp only [S_R]; clear * - h2 hPL; omega
        · simp only [hFit] at hL0; cases hL0
      have hc0q : c₀.queries = 0 := by
        unfold ramLoad at hL0; dsimp only at hL0
        by_cases hFit : Fits w (BitCodec.encode gq).length ∧ Fits w ((packBits w (BitCodec.encode gq)).length + 1)
        · simp only [hFit] at hL0; injection hL0 with hc0; rw [← hc0]
        · simp only [hFit] at hL0; cases hL0
      have hCard0 : c₀.touched.card ≤ S_R :=
        (Finset.card_le_card hTch0Sub).trans (by simp)
      have hMem0 : memOK c₀.touched := fun a ha => Finset.mem_range.mp (hTch0Sub ha)
      have h10LeTH : 10 ≤ tH := by clear * - htHEq hDeltaGe52; omega
      obtain ⟨steps, cP, hStepsLe, hPE, hRelP⟩ :=
        (hndlKindPrologue_dispatch hw64 R_base.handleP memOK snap gq hL0 hL1 h10LeTH hCard0 hMem0).2 hRev
      have hfEq : steps + (tH - steps) = tH := Nat.add_sub_cancel' (by clear * - htHEq hDeltaGe52 hStepsLe; omega)
      have hHaltPost := Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramRunHaltsAt_shiftLift8
        hSliceHandle (by clear * - htHEq hDeltaGe52 hStepsLe; omega : tH_base + steps ≤ tH)
        tH_base (tH - steps) (by clear * - htHEq hDeltaGe52 hStepsLe; omega) hRelP hH1
      have hHaltPostW : ramRunHaltsAt W_chal w R_wrapBase.handleP tH tH S_R ansChal memOK
          (fun outBits snap' =>
            outBits ≠ [] →
              (∃ ans : (BhGA S ℓ).Range gq,
                BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
                  BitCodec.encode gq ++ outBits) ∧
              outBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
              BhAnsWordWFSat w S ℓ gq ((bhGame S ℓ).decR gq outBits) ∧
              ∃ s', res.InvN m (proj8 snap') s' ∧ res.Reach m s')
          (tH - steps) cP :=
        Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.ramRunHaltsAt_mono
          (by clear * - htHEq hDeltaGe52; omega : tH_base ≤ tH) le_rfl (fun _ h => h)
          (fun outBits snap' hp hne =>
            ⟨(hp hne).1, (hp hne).2.1.trans (bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart gq),
              (hp hne).2.2.1, (hp hne).2.2.2⟩)
          hHaltPost
      have hCanPost := Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramCanonQueriesWhere_shiftLift8_of_halts
        hSliceHandle (by clear * - htHEq hDeltaGe52 hStepsLe; omega : tH_base + steps ≤ tH)
        tH_base (tH - steps) (by clear * - htHEq hDeltaGe52 hStepsLe; omega) hRelP hH1 (hC1 c₁ hL1)
      have hMpPostC := (ramMPrim_shiftLift8 (W_rem := 0) hSliceHandle
        (by clear * - htHEq hDeltaGe52 hStepsLe; omega : tH_base + steps ≤ tH)
        (by clear * - htHEq hDeltaGe52 hStepsLe; omega : tH_base ≤ tH - steps) hRelP hH1).1 (hM1 c₁ hL1)
      have hMpPostW := (ramMPrim_shiftLift8 (c_rem := 0) hSliceHandle
        (by clear * - htHEq hDeltaGe52 hStepsLe; omega : tH_base + steps ≤ tH)
        (by clear * - htHEq hDeltaGe52 hStepsLe; omega : tH_base ≤ tH - steps) hRelP hH1).2 (hW1 c₁ hL1)
      have hHaltAll := hPE.ramRunHaltsAt (by rw [hc0q]; exact Nat.zero_le _) hHaltPostW
      rw [hfEq] at hHaltAll
      have hCanAll : ramCanonQueriesWhere W_chal w kindQBufOK R_wrapBase.handleP tH ansChal tH c₀ := by
        have h := hPE.ramCanonQueriesWhere hCanPost
        rwa [hfEq] at h
      have hMpCAll : ramMPrimCountAt W_chal w R_wrapBase.handleP tH ansChal tH (res.cStepK ki) c₀ := by
        have h := (ramMPrim_of_pureExec (W_rem := 0) hPE).1 hMpPostC
        rwa [hfEq] at h
      have hMpWAll : ramMPrimWordsAt W_chal w R_wrapBase.handleP tH ansChal tH (res.wStepK ki) c₀ := by
        have h := (ramMPrim_of_pureExec (c_rem := 0) hPE).2 hMpPostW
        rwa [hfEq] at h
      refine ⟨⟨c₀, hL0, hHaltAll⟩,
        fun c hl => by
          have hc : c = c₀ := Option.some.inj (hl.symm.trans hL0); subst hc
          exact hCanAll,
        fun c hl => by
          have hc : c = c₀ := Option.some.inj (hl.symm.trans hL0); subst hc
          exact hMpCAll,
        fun c hl => by
          have hc : c = c₀ := Option.some.inj (hl.symm.trans hL0); subst hc
          exact hMpWAll⟩
  -- Assemble `HndlKindChainWithin` on `R_wrap` (`zeroStepAtZero qTot R_wrapBase`)
  have hChainWrap :
      HndlKindChainWithin (Pt := Pt) S ℓ b b_ki qStart w nIO qTot (cnt 0) (cnt 1)
        S_R T_R_wrap c_R_exec W_R_exec R_wrap := by
    have hLoopBaseUnif : ∀ (cS wS : ℕ),
        res.cStepK 0 ≤ cS → res.cStepK 1 ≤ cS → res.wStepK 0 ≤ wS → res.wStepK 1 ≤ wS →
        ∀ (m k0 k1 T_rem c_rem W_rem : ℕ) (snap : RAMSnapshot R_wrapBase.r) (s : Rk.σ.denote),
          m ≤ qTot →
          R_wrapBase.tFin + m * R_wrapBase.tStep ≤ T_rem →
          res.cFin + m * cS ≤ c_rem →
          res.wFin + m * wS ≤ W_rem →
          memOK snap.touched → res.InvN m (proj8 snap) s → res.Reach m s →
          HndlKindLoopWithin (Pt := Pt) S ℓ b b_ki qStart w nIO S_R R_wrapBase
            m k0 k1 T_rem c_rem W_rem snap := by
      intro cS wS hc0 hc1 hw0s hw1s m
      induction m with
      | zero =>
          intro k0 k1 T_rem c_rem W_rem snap s hle hT hC hW_rem hm hI hR b_out
          obtain ⟨hSF, hCF, hCntF, hWF⟩ := hWrapFin 0 snap s b_out hle hI hR hm
          exact ⟨R_wrapBase.tFin, res.cFin, res.wFin, le_rfl, by omega, by omega, by omega,
            hSF, hCF, hCntF, hWF⟩
      | succ m ih =>
          intro k0 k1 T_rem c_rem W_rem snap s hle hT hC hW_rem hm hI hR
          refine ⟨fun b_out => ?_, fun gq hlen _ => ?_⟩
          · obtain ⟨hSF, hCF, hCntF, hWF⟩ := hWrapFin (m + 1) snap s b_out hle hI hR hm
            exact ⟨R_wrapBase.tFin, res.cFin, res.wFin, le_rfl, by omega, by omega, by omega,
              hSF, hCF, hCntF, hWF⟩
          · let tH := stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) gq
            let ki := bhQueryKind gq
            have htH_le : tH ≤ R_wrapBase.tStep := Nat.min_le_left _ _
            have hkiC : res.cStepK ki ≤ cS := by
              rcases hki : ki with ⟨_ | ⟨_ | _⟩, hklt⟩
              · exact hc0
              · exact hc1
              · omega
            have hkiW : res.wStepK ki ≤ wS := by
              rcases hki : ki with ⟨_ | ⟨_ | _⟩, hklt⟩
              · exact hw0s
              · exact hw1s
              · omega
            obtain ⟨hSH, hCH, hCntH, hWH⟩ := hWrapStep m snap s gq (by omega) hI hR hlen hm
            have hmStep : R_wrapBase.tStep + (R_wrapBase.tFin + m * R_wrapBase.tStep) ≤ T_rem := by
              rw [Nat.succ_mul] at hT; omega
            have hmC : cS + (res.cFin + m * cS) ≤ c_rem := by rw [Nat.succ_mul] at hC; omega
            have hmW : wS + (res.wFin + m * wS) ≤ W_rem := by rw [Nat.succ_mul] at hW_rem; omega
            refine ⟨tH, res.cStepK ki, res.wStepK ki, le_rfl, by omega, by omega, by omega,
              ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ (ramPhaseHaltsStepAt_with_memOK hSH),
              hCH, hCntH, hWH⟩
            intro outBits snap' ⟨hm', hp⟩ hne'
            obtain ⟨hAns, hBud, hWF, s', hI', hR'⟩ := hp hne'
            exact ⟨hAns, hBud, hWF, ih _ _ (T_rem - tH) (c_rem - res.cStepK ki) (W_rem - res.wStepK ki)
              snap' s' (by omega) (by omega) (by omega) (by omega) hm' hI' hR'⟩
    have hLoopBaseKind :
        ∀ (m k0 k1 T_rem c_rem W_rem : ℕ) (snap : RAMSnapshot R_wrapBase.r) (s : Rk.σ.denote),
          m ≤ qTot →
          k0 * (res.f0 + ramKindIO w nIO) +
            k1 * (res.f1 + ramKindIO w nIO) + m * Δ_step + R_wrapBase.tFin ≤ T_rem →
          k0 * res.cStepK 0 + k1 * res.cStepK 1 + res.cFin ≤ c_rem →
          k0 * res.wStepK 0 + k1 * res.wStepK 1 + res.wFin ≤ W_rem →
          memOK snap.touched → res.InvN m (proj8 snap) s → res.Reach m s →
          HndlKindLoopWithin (Pt := Pt) S ℓ b b_ki qStart w nIO S_R R_wrapBase
            m k0 k1 T_rem c_rem W_rem snap := by
      intro m
      induction m with
      | zero =>
          intro k0 k1 T_rem c_rem W_rem snap s hle hT hC hW_rem hm hI hR b_out
          obtain ⟨hSF, hCF, hCntF, hWF⟩ := hWrapFin 0 snap s b_out hle hI hR hm
          exact ⟨R_wrapBase.tFin, res.cFin, res.wFin, le_rfl, by omega, by omega, by omega,
            hSF, hCF, hCntF, hWF⟩
      | succ m ih =>
          intro k0 k1 T_rem c_rem W_rem snap s hle hT hC hW_rem hm hI hR
          refine ⟨fun b_out => ?_, fun gq hlen hkpos => ?_⟩
          · obtain ⟨hSF, hCF, hCntF, hWF⟩ := hWrapFin (m + 1) snap s b_out hle hI hR hm
            exact ⟨R_wrapBase.tFin, res.cFin, res.wFin, le_rfl, by omega, by omega, by omega,
              hSF, hCF, hCntF, hWF⟩
          · let tH := stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) gq
            let ki := bhQueryKind gq
            have htH_base_le : stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq ≤
                (if ki = 1 then res.f1 else res.f0) + ramKindIO w nIO :=
              stepFuel_bhGame_two_le_loc
                w R_base.tStep res.f0 res.f1 nIO gq hlen
            have htH_le : tH ≤ (if ki = 1 then res.f1 else res.f0) + ramKindIO w nIO + Δ_step := by
              have hEq : tH = stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq + Δ_step :=
                stepFuel_hndlWrap_eq w R_base Δ_step gq
              rw [hEq]
              split_ifs at htH_base_le ⊢ <;> omega
            obtain ⟨hSH, hCH, hCntH, hWH⟩ := hWrapStep m snap s gq (by omega) hI hR hlen hm
            rcases hki : ki with ⟨_ | ⟨_ | _⟩, hklt⟩
            · have hne : (⟨0, hklt⟩ : Fin 2) ≠ 1 := by intro h; injection h with h'; omega
              have heq0 : (⟨0, hklt⟩ : Fin 2) = 0 := rfl
              simp only [ki, hki, hne, ↓reduceIte] at hkpos htH_le ⊢
              simp only [ki, hki, heq0] at hCntH hWH
              have hk1 : k0 - 1 + 1 = k0 := by omega
              have hT0 : ((res.f0 + ramKindIO w nIO) + Δ_step) +
                  ((k0 - 1) * (res.f0 + ramKindIO w nIO) +
                    k1 * (res.f1 + ramKindIO w nIO) + m * Δ_step + R_wrapBase.tFin) ≤ T_rem := by
                have hmul := Nat.add_mul (k0 - 1) 1 (res.f0 + ramKindIO w nIO)
                rw [hk1, one_mul] at hmul
                have hmD : (m + 1) * Δ_step = m * Δ_step + Δ_step := Nat.succ_mul m Δ_step
                dsimp only [Δ_step] at hT hmD ⊢; clear * - hT hmul hmD; omega
              have hc0_le : res.cStepK 0 + ((k0 - 1) * res.cStepK 0 + k1 * res.cStepK 1 + res.cFin) ≤ c_rem := by
                have hmul := Nat.add_mul (k0 - 1) 1 (res.cStepK 0)
                rw [hk1, one_mul] at hmul; clear * - hC hmul; omega
              have hw0_le : res.wStepK 0 + ((k0 - 1) * res.wStepK 0 + k1 * res.wStepK 1 + res.wFin) ≤ W_rem := by
                have hmul := Nat.add_mul (k0 - 1) 1 (res.wStepK 0)
                rw [hk1, one_mul] at hmul; clear * - hW_rem hmul; omega
              refine ⟨tH, res.cStepK 0, res.wStepK 0, le_rfl, by omega, by omega, by omega,
                ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ (ramPhaseHaltsStepAt_with_memOK hSH),
                hCH, hCntH, hWH⟩
              intro outBits snap' ⟨hm', hp⟩ hne'
              obtain ⟨hAns, hBud, hWF, s', hI', hR'⟩ := hp hne'
              exact ⟨hAns, hBud, hWF, ih (k0 - 1) k1 (T_rem - tH) (c_rem - res.cStepK 0)
                (W_rem - res.wStepK 0) snap' s' (by omega) (by omega) (by omega) (by omega) hm' hI' hR'⟩
            · have heq1 : (⟨1, hklt⟩ : Fin 2) = 1 := rfl
              simp only [ki, hki, heq1, ↓reduceIte] at hkpos htH_le hSH hCntH hWH ⊢
              have hk1 : k1 - 1 + 1 = k1 := by omega
              have hT1 : ((res.f1 + ramKindIO w nIO) + Δ_step) +
                  (k0 * (res.f0 + ramKindIO w nIO) +
                    (k1 - 1) * (res.f1 + ramKindIO w nIO) + m * Δ_step + R_wrapBase.tFin) ≤ T_rem := by
                have hmul := Nat.add_mul (k1 - 1) 1 (res.f1 + ramKindIO w nIO)
                rw [hk1, one_mul] at hmul
                have hmD : (m + 1) * Δ_step = m * Δ_step + Δ_step := Nat.succ_mul m Δ_step
                dsimp only [Δ_step] at hT hmD ⊢; clear * - hT hmul hmD; omega
              have hc1_le : res.cStepK 1 + (k0 * res.cStepK 0 + (k1 - 1) * res.cStepK 1 + res.cFin) ≤ c_rem := by
                have hmul := Nat.add_mul (k1 - 1) 1 (res.cStepK 1)
                rw [hk1, one_mul] at hmul; clear * - hC hmul; omega
              have hw1_le : res.wStepK 1 + (k0 * res.wStepK 0 + (k1 - 1) * res.wStepK 1 + res.wFin) ≤ W_rem := by
                have hmul := Nat.add_mul (k1 - 1) 1 (res.wStepK 1)
                rw [hk1, one_mul] at hmul; clear * - hW_rem hmul; omega
              refine ⟨tH, res.cStepK 1, res.wStepK 1, le_rfl, by omega, by omega, by omega,
                ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ (ramPhaseHaltsStepAt_with_memOK hSH),
                hCH, hCntH, hWH⟩
              intro outBits snap' ⟨hm', hp⟩ hne'
              obtain ⟨hAns, hBud, hWF, s', hI', hR'⟩ := hp hne'
              exact ⟨hAns, hBud, hWF, ih k0 (k1 - 1) (T_rem - tH) (c_rem - res.cStepK 1)
                (W_rem - res.wStepK 1) snap' s' (by omega) (by omega) (by omega) (by omega) hm' hI' hR'⟩
            · omega
    have hBaseTot : R_base.tInit + qTot * R_base.tStep + R_base.tFin ≤
        ramTime (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) qTot nIO := by
      have h0 : (zeroStepAtZero qTot R_base).tInit + qTot * (zeroStepAtZero qTot R_base).tStep +
          (zeroStepAtZero qTot R_base).tFin ≤ modelRAMTime S ℓ qep b qStart qs nIO := hTotTime
      rw [zeroStepAtZero_total] at h0
      exact h0
    have hBaseKBTot : R_base.tInit +
        (cnt 0 * (res.f0 + ramKindIO w nIO) + cnt 1 * (res.f1 + ramKindIO w nIO)) +
        R_base.tFin ≤ ramTime (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) qTot nIO := by
      have hsum := hKB_base.2
      rw [Fin.sum_univ_two] at hsum
      exact hsum
    have hcnt0Le : cnt 0 ≤ qTot := by
      dsimp only [cnt, bhKindCounts, qTot, qDR]
      clear * -; omega
    have hcnt1Le : cnt 1 ≤ qTot := by
      dsimp only [cnt, bhKindCounts, qTot, qDR]
      clear * -; omega
    have hUnCostU' : R_orig.init.cost + qTot * R_orig.handle.cost + R_orig.finish.cost ≤
        CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := hUnCostU
    have hUnCostK' : R_orig.init.cost + R_orig.finish.cost +
        cnt 0 * R_orig.handle.cost +
        cnt 1 * (2 * _root_.ReductionDsl.bits (onlineClampedBudget b).q_total + 1610) ≤
        bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := hUnCostK
    rcases Nat.eq_zero_or_pos qTot with hq0 | hqPos
    · have hWrapZ : R_wrap = { R_wrapBase with tStep := 0 } := by
        dsimp only [R_wrap, hndlKindWrapTransducer, zeroStepAtZero]
        change (if qTot = 0 then { R_wrapBase with tStep := 0 } else R_wrapBase) = _
        simp only [hq0, ↓reduceIte]
      have hTotZ : R_wrapBase.tInit + R_wrapBase.tFin ≤ T_R_wrap := by
        have h0 : R_base.tInit + R_base.tFin ≤ ramTime (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) qTot nIO := by
          clear * - hBaseTot; omega
        have h1 : R_base.tInit + R_base.tFin ≤ ramTime (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) qTot nIO := by
          clear * - hBaseKBTot; omega
        have hti : R_wrapBase.tInit = R_base.tInit := rfl
        have htf : R_wrapBase.tFin = R_base.tFin := rfl
        rw [hti, htf]
        dsimp only [T_R_wrap, T_R_base, c_min, modelStepCostMin]
        rcases Nat.le_total (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
            (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) with hle | hle
        · rw [min_eq_left hle]; clear * - h0; omega
        · rw [min_eq_right hle]; clear * - h1; omega
      have hcZ : res.cInit + res.cFin ≤ c_R_exec := by
        have hU : R_orig.init.cost + R_orig.finish.cost ≤ CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
          clear * - hUnCostU'; omega
        have hK : R_orig.init.cost + R_orig.finish.cost ≤ bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
          clear * - hUnCostK'; omega
        dsimp only [c_R_exec, c_min, modelStepCostMin]
        rcases Nat.le_total (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
            (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) with hle | hle
        · rw [min_eq_left hle]; clear * - hcI hcF hU; omega
        · rw [min_eq_right hle]; clear * - hcI hcF hK; omega
      have hwZ : res.wInit + res.wFin ≤ W_R_exec := by
        have hU : R_orig.init.cost + R_orig.finish.cost ≤ CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := by
          clear * - hUnCostU'; omega
        have hK : R_orig.init.cost + R_orig.finish.cost ≤ bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
          clear * - hUnCostK'; omega
        dsimp only [W_R_exec, c_min, modelStepCostMin]
        rcases Nat.le_total (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
            (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) with hle | hle
        · rw [min_eq_left hle]; clear * - hwI hwF hU; omega
        · rw [min_eq_right hle]; clear * - hwI hwF hK; omega
      have hInitM := ramPhaseHaltsStepAt_with_memOK hWrapInit.1
      rw [hWrapZ]
      unfold HndlKindChainWithin
      rw [hq0]
      refine ⟨R_wrapBase.tInit, res.cInit, res.wInit, le_rfl,
        by clear * - hTotZ; omega, by clear * - hcZ; omega, by clear * - hwZ; omega,
        ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ hInitM,
        hWrapInit.2.1, hWrapInit.2.2.1, hWrapInit.2.2.2⟩
      rintro _ snap₀ ⟨hm₀, s₀, hI₀, hR₀⟩ b_out
      rw [hq0] at hI₀ hR₀
      obtain ⟨hSF, hCF, hCntF, hWF⟩ := hWrapFin 0 snap₀ s₀ b_out (by omega) hI₀ hR₀ hm₀
      exact ⟨R_wrapBase.tFin, res.cFin, res.wFin, le_rfl,
        by clear * - hTotZ; omega, by clear * - hcZ; omega, by clear * - hwZ; omega,
        hSF, hCF, hCntF, hWF⟩
    · have hWrapEq : R_wrap = R_wrapBase := by
        have hne : qTot ≠ 0 := Nat.ne_of_gt hqPos
        dsimp only [R_wrap, hndlKindWrapTransducer, zeroStepAtZero]
        change (if qTot = 0 then { R_wrapBase with tStep := 0 } else R_wrapBase) = R_wrapBase
        simp only [hne, ↓reduceIte]
      rw [hWrapEq]
      have hInitM := ramPhaseHaltsStepAt_with_memOK hWrapInit.1
      rcases Nat.le_total (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ)
          (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) with hle | hle
      · have hcmin_eq : c_min = CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ := min_eq_left hle
        have hBaseTime : R_base.tInit + qTot * R_base.tStep + R_base.tFin ≤ T_R_base := by
          dsimp only [T_R_base]; rw [hcmin_eq]; exact hBaseTot
        have hWrapTime : R_wrapBase.tInit + qTot * R_wrapBase.tStep + R_wrapBase.tFin ≤ T_R_wrap := by
          have hti : R_wrapBase.tInit = R_base.tInit := rfl
          have hts : R_wrapBase.tStep = R_base.tStep + Δ_step := rfl
          have htf : R_wrapBase.tFin = R_base.tFin := rfl
          rw [hti, hts, htf]
          have hMul : qTot * (R_base.tStep + Δ_step) = qTot * R_base.tStep + qTot * Δ_step := by ring
          have hQDelta : qTot * Δ_step ≤ qTot * (nIO + 1) := Nat.mul_le_mul_left qTot hDeltaLeIO
          dsimp only [T_R_wrap]; clear * - hBaseTime hMul hQDelta; omega
        have hcSum : res.cInit + qTot * R_orig.handle.cost + res.cFin ≤ c_R_exec := by
          dsimp only [c_R_exec]; rw [hcmin_eq]
          clear * - hcI hcF hUnCostU'; omega
        have hwSum : res.wInit + qTot * (21800 * R_orig.handle.cost + 16 * (nIO + 1)) + res.wFin ≤ W_R_exec := by
          have hmul : qTot * (21800 * R_orig.handle.cost + 16 * (nIO + 1)) =
              21800 * (qTot * R_orig.handle.cost) + 16 * (qTot * (nIO + 1)) := by ring
          dsimp only [W_R_exec]; rw [hcmin_eq]
          clear * - hwI hwF hmul hUnCostU'; omega
        refine ⟨R_wrapBase.tInit, res.cInit, res.wInit, le_rfl,
          by clear * - hWrapTime; omega, by clear * - hcSum; omega, by clear * - hwSum; omega,
          ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ hInitM,
          hWrapInit.2.1, hWrapInit.2.2.1, hWrapInit.2.2.2⟩
        rintro _ snap₀ ⟨hm₀, s₀, hI₀, hR₀⟩
        exact hLoopBaseUnif R_orig.handle.cost (21800 * R_orig.handle.cost + 16 * (nIO + 1))
          hcS0 (hcS1.trans (Nat.min_le_left _ _))
          hwS0 (hwS1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 21800 (Nat.min_le_left _ _)) _))
          qTot (cnt 0) (cnt 1) (T_R_wrap - R_wrapBase.tInit) (c_R_exec - res.cInit)
          (W_R_exec - res.wInit) snap₀ s₀ le_rfl
          (by clear * - hWrapTime; omega) (by clear * - hcSum; omega) (by clear * - hwSum; omega)
          hm₀ hI₀ hR₀
      · have hcmin_eq : c_min = bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := min_eq_right hle
        have hBaseKB : R_base.tInit + cnt 0 * (res.f0 + ramKindIO w nIO) +
            cnt 1 * (res.f1 + ramKindIO w nIO) + R_base.tFin ≤ T_R_base := by
          dsimp only [T_R_base]; rw [hcmin_eq]; clear * - hBaseKBTot; omega
        have hWrapKB : R_wrapBase.tInit + cnt 0 * (res.f0 + ramKindIO w nIO) +
            cnt 1 * (res.f1 + ramKindIO w nIO) + qTot * Δ_step + R_wrapBase.tFin ≤ T_R_wrap := by
          have hti : R_wrapBase.tInit = R_base.tInit := rfl
          have htf : R_wrapBase.tFin = R_base.tFin := rfl
          have hQDelta : qTot * Δ_step ≤ qTot * (nIO + 1) := Nat.mul_le_mul_left qTot hDeltaLeIO
          rw [hti, htf]; dsimp only [T_R_wrap]; clear * - hBaseKB hQDelta; omega
        have hcSum : res.cInit + cnt 0 * res.cStepK 0 + cnt 1 * res.cStepK 1 + res.cFin ≤ c_R_exec := by
          have h0 := Nat.mul_le_mul_left (cnt 0) hcS0
          have h1 := Nat.mul_le_mul_left (cnt 1) (hcS1.trans (Nat.min_le_right _ _))
          dsimp only [c_R_exec]; rw [hcmin_eq]
          clear * - hcI hcF h0 h1 hUnCostK'; omega
        have hwSum : res.wInit + cnt 0 * res.wStepK 0 + cnt 1 * res.wStepK 1 + res.wFin ≤ W_R_exec := by
          have hwS0' : res.wStepK 0 ≤ 21800 * R_orig.handle.cost + 16 * (nIO + 1) := hwS0
          have hwS1' : res.wStepK 1 ≤
              21800 * (2 * _root_.ReductionDsl.bits (onlineClampedBudget b).q_total + 1610) + 16 * (nIO + 1) :=
            hwS1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 21800 (Nat.min_le_right _ _)) _)
          have h0 := Nat.mul_le_mul_left (cnt 0) hwS0'
          have h1 := Nat.mul_le_mul_left (cnt 1) hwS1'
          have hio0 : cnt 0 * (nIO + 1) ≤ qTot * (nIO + 1) := Nat.mul_le_mul_right _ hcnt0Le
          have hio1 : cnt 1 * (nIO + 1) ≤ qTot * (nIO + 1) := Nat.mul_le_mul_right _ hcnt1Le
          have hmul0 : cnt 0 * (21800 * R_orig.handle.cost + 16 * (nIO + 1)) =
              21800 * (cnt 0 * R_orig.handle.cost) + 16 * (cnt 0 * (nIO + 1)) := by ring
          have hmul1 : cnt 1 * (21800 * (2 * _root_.ReductionDsl.bits (onlineClampedBudget b).q_total + 1610) +
              16 * (nIO + 1)) =
              21800 * (cnt 1 * (2 * _root_.ReductionDsl.bits (onlineClampedBudget b).q_total + 1610)) +
                16 * (cnt 1 * (nIO + 1)) := by ring
          dsimp only [W_R_exec]; rw [hcmin_eq]
          clear * - hwI hwF h0 h1 hio0 hio1 hmul0 hmul1 hUnCostK'; omega
        refine ⟨R_wrapBase.tInit, res.cInit, res.wInit, le_rfl,
          by clear * - hWrapKB; omega, by clear * - hcSum; omega, by clear * - hwSum; omega,
          ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ hInitM,
          hWrapInit.2.1, hWrapInit.2.2.1, hWrapInit.2.2.2⟩
        rintro _ snap₀ ⟨hm₀, s₀, hI₀, hR₀⟩
        exact hLoopBaseKind qTot (cnt 0) (cnt 1) (T_R_wrap - R_wrapBase.tInit) (c_R_exec - res.cInit)
          (W_R_exec - res.wInit) snap₀ s₀ le_rfl
          (by clear * - hWrapKB; omega) (by clear * - hcSum; omega) (by clear * - hwSum; omega)
          hm₀ hI₀ hR₀
  exact ⟨hrWrap, hRelocWrap, hLenWrap, hBudWrap, hChainWrap⟩


end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapChain
