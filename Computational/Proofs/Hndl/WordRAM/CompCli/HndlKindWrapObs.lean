/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase -- proof-setup: allow-public-import hndlKindWrapTransducer appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import HndlKindChainWithin, HndlKindObsChain, hndlWrapKindRed appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound, hndlKeyIndAnsBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import HaltedKindRedCodeResidualWide, compTwoOpsInst, haltedKindWideBaseTransducer appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes -- proof-setup: allow-public-import hndlKindRes17 appears in public signatures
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
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Spec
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
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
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
# HNDL Stage-2 Kind Transducer Observational Chain & Phase Certs (`HndlKindWrapObs`)

Proves `HndlKindObsChain` on `hndlKindWrapTransducer` and exposes the phase-level `PhaseOK` / `PhaseOKG` and `eqOnAnsAt` certificates for `HndlKindWrap`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapObs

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

private theorem phaseOK_from_sim_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w nIO qTot : ℕ)
    (hw0 : 0 < w) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (Rk : CostedReduction (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0) (BhG S ℓ)
      (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (hOps : Computational.Proofs.WordRAM.Compile.CodeSizeDepth.RedOps
      (fun o => (_root_.ReductionDsl.atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap) Rk)
    (hU : RedQueriesIn e2eActiveTag Rk)
    (extraTbl : Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl
      (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    (extraTbl_ok : Computational.Proofs.WordRAM.Form1.Composition.Inst2.ExtraPureMFTblOK ℓ w extraTbl)
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0))
    (qc_ok : Computational.Proofs.WordRAM.Compile.CompCompileOn.QueryCodeOKOn
      (O := _root_.ReductionDsl.atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
      A 35 e2eActiveTag qc)
    (rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode) (f0 f1 : ℕ)
    (InvN : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop)
    (Reach : ℕ → Rk.σ.denote → Prop)
    (fS : (BhG S ℓ).Domain → ℕ)
    (XS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (xb_step : Computational.Proofs.WordRAM.Compile.CompCompile.CompXB A
      (compFullEMF ℓ Pt w extraTbl)
      (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC
        (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc) Rk.handle XS)
    (hSim :
      let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0
      let Cd := e2eTargetGameCodecSat S ℓ Pt w
      let E := compFullEMF ℓ Pt w extraTbl
      let EC := Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC
        (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc
      let ws := kindWire S ℓ Pt
      let Q_in : (BhG S ℓ).Domain → Prop := fun t => (BitCodec.encode t).length ≤ nIO
      (∃ XI, Computational.Proofs.WordRAM.Compile.CompCompile.CompXB A E EC Rk.init XI ∧
        XI (.cons () .nil) ≤ rc.init.xMax) ∧
      (∃ XF0, Computational.Proofs.WordRAM.Compile.CompCompile.CompXB A E EC Rk.finish XF0 ∧
        ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
          XF0 (.cons s (.cons bOut .nil)) ≤ rc.fin.xMax) ∧
      (compReq E EC Rk.init ≤ rc.init.room ∧
        compReq E EC Rk.handle ≤ rc.step.room ∧
        compReq E EC Rk.finish ≤ rc.fin.room) ∧
      (Computational.Proofs.WordRAM.Compile.Spec.compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.init (.cons () .nil) ∧
        (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
          Computational.Proofs.WordRAM.Compile.Spec.compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.handle
            (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
          Computational.Proofs.WordRAM.Compile.Spec.compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.finish
            (.cons s (.cons bOut .nil)))) ∧
      (∀ t, Q_in t → fS t ≤ stepFuel w
        (Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 rc.step Rk.handle) [f0, f1] ws.game t) ∧
      Computational.Proofs.WordRAM.Compile.CompileRed.DesSerOK J w RAMMacros.none
        (@sEnc (atomicSig ℓ Pt) _) rc.init
        (compilePhase w E EC rc.init Rk.init) (compLen E EC Rk.init)
        (35 * Rk.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode ())
        (.prod .unit Rk.σ) (.cons () .nil : Env [.unit]) id
        (fun p q => ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) ∧
      (∀ m t snap s, Q_in t → m < qTot → InvN (m + 1) snap s → Reach (m + 1) s →
        rc.step.tPre + (35 * Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.compCostAtL Rk.handle
            (.cons s (.cons (Cd.qenc t) .nil)) +
            XS (.cons s (.cons (Cd.qenc t) .nil))) + rc.step.tSuf + 1 ≤ fS t ∧
          Computational.Proofs.WordRAM.Compile.CompileSim.DesSerOKG J w RAMMacros.none
            (@sEnc (atomicSig ℓ Pt) _) A rc.step
            (compilePhase w E EC rc.step Rk.handle) (compLen E EC Rk.handle)
            (35 * Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.compCostAtL Rk.handle
              (.cons s (.cons (Cd.qenc t) .nil)) +
              XS (.cons s (.cons (Cd.qenc t) .nil)))
            snap (ws.game.encQ t) Rk.handle (.cons s (.cons (Cd.qenc t) .nil)) id
            (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindStepRelCanon
              S ℓ (mpArgsOfBundle MP) w hw0 Rk t (InvN m))) ∧
      (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
        Computational.Proofs.WordRAM.Compile.CompileSim.DesSerOKG J w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) A rc.fin
          (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish)
          (35 * Rk.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut) Rk.finish
          (.cons s (.cons bOut .nil)) id
          (fun p o => ws.cOut.decodeOut p.1 = o))) :
    let E := compFullEMF ℓ Pt w extraTbl
    let EC := Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC
      (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0) qc
    let R_base := withKindFuels (compileRedB 35 w E EC Rk rc) [f0, f1]
    PhaseOK w RAMMacros.none (@sEnc _ _) A R_base.initP R_base.tInit
      (RAMSnapshot.empty numRegs) ((kindWire S ℓ Pt).cIn.encode ()) Rk.init (.cons () .nil) id
      (fun p q => (kindWire S ℓ Pt).cAIn.decodeOut p.1 = q.1 ∧ InvN qTot p.2 q.2) ∧
    (∀ m t snap s, m < qTot → (BitCodec.encode t).length ≤ nIO →
      InvN (m + 1) snap s → Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc _ _) A R_base.handleP
        (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) t)
        snap ((kindWire S ℓ Pt).game.encQ t) Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindStepRelCanon
          S ℓ (mpArgsOfBundle MP) w hw0 Rk t (InvN m))) ∧
    (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
      PhaseOKG w RAMMacros.none (@sEnc _ _) A R_base.finishP R_base.tFin snap
        ((kindWire S ℓ Pt).cAOut.encode bOut) Rk.finish (.cons s (.cons bOut .nil)) id
        (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o)) := by
  intro E EC R_base
  have hwB : 23 * w + 30 ≤ 128 * 35 := by omega
  let sc := compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w hw0
  have hExtOn := compFullEMF_extOKOn_cap ℓ Pt w 35 hw64 (by decide) RAMMacros.none extraTbl
    extraTbl_ok.1 extraTbl_ok.2
  have hSampOK := Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR_ok35'
    (O := _root_.ReductionDsl.atomicPureOps ℓ Pt)
    (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw0)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) A hw64 rfl
  have hGen := gen_of_concreteOn_ops E sc qc e2eActiveTag Rk hExtOn hSampOK qc_ok hOps hU
    (le_refl 35) hwB
  have genStepL := concreteCompileComp_okAtL_on E sc qc e2eActiveTag hExtOn hSampOK qc_ok
    (le_refl 35) hwB xb_step hOps.2.1 hU.handle
  obtain ⟨⟨XI, hXI, bXI⟩, ⟨XF0, hXF0, bXF0⟩, ⟨reqI, reqS, reqF⟩,
    ⟨fitsI, fitsS, fitsF⟩, hfS, dsInit, dsStep, dsFin⟩ := hSim
  refine ⟨
    Computational.Proofs.WordRAM.Compile.CompileRed.phaseOK_of_genOKC (hGen.init hXI)
      rc.init reqI _ _ _ bXI _ _ dsInit fitsI,
    fun m t snap s hm ht hI hR => ?_,
    fun m snap s bOut hm hI hR =>
      Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_of_genOKC (hGen.finish hXF0)
        rc.fin reqF _ _ _ (bXF0 m snap s bOut hm hI hR) _ _
        (dsFin m snap s bOut hm hI hR) (fitsF m snap s bOut hm hI hR)⟩
  obtain ⟨hfle, hds⟩ := dsStep m t snap s ht hm hI hR
  exact phaseOKG_mono w RAMMacros.none (@sEnc _ _) A _ (hfle.trans (hfS t ht)) _ _ _ _ _ _
    (phaseOKG_of_genOKCF genStepL rc.step reqS snap ((kindWire S ℓ Pt).game.encQ t) _ _ le_rfl
      id _ hds (fitsS m t snap s ht hm hI hR))

set_option maxHeartbeats 1200000 in
/-- **HNDL Stage-2 Observational Chain & Phase-Coupling Certs (`hndlKindWrap_eval_and_obs`):**
proves `HndlKindObsChain` on `hndlKindWrapTransducer` and exposes the phase-level `PhaseOK` /
`PhaseOKG` / `eqOnAnsAt` helpers for `HndlKindWrap.hndlKindWrapTransducer_bundle`. -/
theorem hndlKindWrap_eval_and_obs {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ)
    (hLaw : LawfulBitCodec Pt)
    (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P)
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
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    let _c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let _Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let res := hndlKindRes17 S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl
    let R_wrap := hndlKindWrapTransducer S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth res
    let MP_args := mpArgsOfBundle MP
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n_h MP_args hWin hLaw hPtWidth
    let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n_h hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin) qcs res
    let R_wrapBase := hndlKindWrapBaseTransducer S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth res
    let S_R := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2
    let memOK : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < S_R
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let eW := compKindIso S ℓ Pt MP_args w (hwPos hWin)
    let implObs := restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ
      simMPrimAdv ℓ Pt MP (keyIndSpec S)
    HndlKindObsChain S ℓ MP b b_ki qStart w nIO qTot (cnt 0) (cnt 1) R_wrap ∧
    PhaseOK w RAMMacros.none (@sEnc _ _) qcs.A R_base.initP R_base.tInit
      (RAMSnapshot.empty numRegs) ((kindWire S ℓ Pt).cIn.encode ()) Rk.init (.cons () .nil) id
      (fun p q => (kindWire S ℓ Pt).cAIn.decodeOut p.1 = q.1 ∧ res.InvN qTot p.2 q.2) ∧
    (∀ m t snap s, m < qTot → (BitCodec.encode t).length ≤ nIO →
      res.InvN (m + 1) snap s → res.Reach (m + 1) s →
      PhaseOKG w RAMMacros.none (@sEnc _ _) qcs.A R_base.handleP
        (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) t)
        snap ((kindWire S ℓ Pt).game.encQ t) Rk.handle
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) id
        (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindStepRelCanon
          S ℓ MP_args w (hwPos hWin) Rk t (res.InvN m))) ∧
    (∀ m snap s bOut, m ≤ qTot → res.InvN m snap s → res.Reach m s →
      PhaseOKG w RAMMacros.none (@sEnc _ _) qcs.A R_base.finishP R_base.tFin snap
        ((kindWire S ℓ Pt).cAOut.encode bOut) Rk.finish (.cons s (.cons bOut .nil)) id
        (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o)) ∧
    Computational.Proofs.WordRAM.Compile.Guard.AnswersIn (implObs ∘ₛ eW.impl) qcs.A ∧
    eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.initP R_wrapBase.tInit
          (RAMSnapshot.empty R_wrapBase.r) (BitCodec.encode ())))
      ((fun (out, s₀) => (out, unproj8 (RAMSnapshot.empty R_wrapBase.r).data.regs s₀)) <$>
        simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.initP R_base.tInit
            (RAMSnapshot.empty numRegs) (BitCodec.encode ()))) ∧
    (∀ m (snap : RAMSnapshot R_wrapBase.r) s (b_out : Bool),
      m ≤ qTot → res.InvN m (proj8 snap) s → res.Reach m s → memOK snap.touched →
      ∃ regs_s : Fin R_wrapBase.r → ℕ,
        eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.finishP R_wrapBase.tFin
              snap (BitCodec.encode b_out)))
          ((fun (out, s') => (out, unproj8 regs_s s')) <$>
            simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.finishP R_base.tFin
                (proj8 snap) (BitCodec.encode b_out)))) ∧
    (∀ m (snap : RAMSnapshot R_wrapBase.r) s (gq : (BhGA S ℓ).Domain),
      m < qTot → res.InvN (m + 1) (proj8 snap) s → res.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → memOK snap.touched →
      gq ≠ .inl (.inl .revealDhSecrets) →
      ∃ regs_s : Fin R_wrapBase.r → ℕ,
        eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.handleP
              (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) gq)
              snap (BitCodec.encode gq)))
          ((fun (out, s') => (out, unproj8 regs_s s')) <$>
            simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.handleP
                (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
                (proj8 snap) (BitCodec.encode gq)))) ∧
    (∀ m (snap : RAMSnapshot R_wrapBase.r) s,
      m < qTot → res.InvN (m + 1) (proj8 snap) s → res.Reach (m + 1) s → memOK snap.touched →
      ∃ snapOf : KeyIndResponse → RAMSnapshot R_wrapBase.r,
        (∀ ans : KeyIndResponse,
          ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b_ki) .revealDhSecrets ans →
          memOK (snapOf ans).touched ∧ res.InvN m (proj8 (snapOf ans)) s ∧ res.Reach m s) ∧
        eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.handleP
              (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) (.inl (.inl .revealDhSecrets)))
              snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))))
          (query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) >>=
            fun (ans : KeyIndResponse) =>
            pure (BitCodec.encode (α := KeyIndResponse) ans, snapOf ans))) := by
  intro n_h nIO qDR qInst qTot cnt _c_min MP b_ki _Re res R_wrap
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
  obtain ⟨hChalLeIO, hmMaxLtHB, hDeltaLeIO⟩ := hndlKindStepSlack_bounds S ℓ qep b qStart n w hw64
  have hLawW : LawfulBitCodec W_chal.Domain :=
    lawfulBitCodec_sum (Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful.lawful_mPrimG_domain (ℓ := ℓ) (Pt := Pt) hLaw)
      (lawful_keyIndQuery S)
  have hInvNEq := hndlKindRes17_InvN S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl
  have hReachEq := hndlKindRes17_Reach S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl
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
  -- Build `PhaseOK` / `PhaseOKG` on `R_base` (via generic `phaseOK_from_sim_gen`, NEVER unfolding `Rk`)
  have hOps := haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hW
  have hU := haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst
  obtain ⟨hRinit, hRstep⟩ := res.reach_ok
  obtain ⟨hInitOK, hStepOK_canon, hFinOK⟩ :=
    phaseOK_from_sim_gen S ℓ MP w nIO qTot hw0 hw64 hw192 Rk hOps hU extraTbl
      (extraTblOfTwoOps_ok twoOps) qcs.qc qcs.A qcs.qc_ok res.rc res.f0 res.f1
      res.InvN res.Reach res.fS res.XS res.xb_step res.phases_sim
  -- `AnswersIn` on classical `implObs = restrictAnsAt (keyIndAnsBudget S) ∘ simMPrimAdv`
  let eW := compKindIso S ℓ Pt MP_args w hw0
  let implObs := restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) ∘ₛ
    simMPrimAdv ℓ Pt MP (keyIndSpec S)
  let implHndl := restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki) ∘ₛ
    simMPrimAdv ℓ Pt MP (keyIndSpec S)
  have hHonestA := qcs.honest_to_A_sessionIO hWin hPt hP hSpqr
  have hAnsObs : Computational.Proofs.WordRAM.Compile.Guard.AnswersIn (implObs ∘ₛ eW.impl) qcs.A := by
    intro g z y hy
    rw [QueryImpl.apply_compose] at hy
    simp [WireIso.impl] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact hHonestA g z a ha
  have hSuppLiftProb : ∀ {α : Type} (pc : ProbComp α) (a : α),
      a ∈ support (liftM pc : OracleComp (unifSpec + keyIndSpec S) α) → a ∈ support pc := by
    intro α pc
    induction pc using OracleComp.inductionOn with
    | pure x => intro a ha; simpa using ha
    | query_bind u mx ih =>
        intro a ha
        change a ∈ support ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) : OracleComp _ _) >>=
          fun v => (liftM (mx v) : OracleComp (unifSpec + keyIndSpec S) α)) at ha
        simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and] at ha ⊢
        rcases ha with ⟨v, hv⟩
        exact ⟨v, ih v a hv⟩
  have hShortMPrim : ∀ (mq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mq),
      a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) →
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a := by
    intro mq a ha
    have hFitM := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
    rcases mq with p | p
    · exact hFitM (.inl p) a (hSuppLiftProb _ a (by simpa [simMPrimAdv] using ha))
    · exact hFitM (.inr p) a (hSuppLiftProb _ a (by simpa [simMPrimAdv] using ha))
  have hKiLe20 : ∀ kq : KeyIndQuery S, keyIndAnsBudget S kq ≤ 2 ^ 20 := fun kq => by
    unfold keyIndAnsBudget; omega
  have hKiEqHndl : ∀ kq : KeyIndQuery S, kq ≠ .revealDhSecrets →
      keyIndAnsBudget S kq = hndlKeyIndAnsBudget S b_ki kq := fun kq hne =>
    (hndlKeyIndAnsBudget_eq_classic_of_ne S b_ki hne).symm
  -- Phase-level `eqOnAnsAt (hndlKeyIndAnsBudget S b_ki)` helpers for `R_wrapBase` vs `R_base`
  have hEvalInitWrap :
      eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.initP R_wrapBase.tInit
            (RAMSnapshot.empty R_wrapBase.r) (BitCodec.encode ())))
        ((fun (out, s₀) => (out, unproj8 (RAMSnapshot.empty R_wrapBase.r).data.regs s₀)) <$>
          simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.initP R_base.tInit
              (RAMSnapshot.empty numRegs) (BitCodec.encode ()))) := by
    obtain ⟨c₁, hL1, hH1⟩ := hInitChal.1
    have hProjEmpty : proj8 (RAMSnapshot.empty R_wrapBase.r) = RAMSnapshot.empty R_base.r := rfl
    obtain ⟨c₀, hL0, hRel0⟩ := hLoadProj (RAMSnapshot.empty R_wrapBase.r) (BitCodec.encode ()) c₁
      (by rwa [hProjEmpty])
    have hc0regs : c₀.data.regs = (RAMSnapshot.empty R_wrapBase.r).data.regs := by
      unfold ramLoad at hL0; dsimp only at hL0; split_ifs at hL0; injection hL0 with h; rw [← h]
    have hEqH := evalRAMPhase_shiftLift8_restrictHonest (hSliceLift R_base.initP) le_rfl
      (P := ShortAnsAt W_chal (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b_ki)))
      (fun q a ha => by
        rcases q with mq | kq
        · exact ha
        · exact (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S b_ki) kq a).mpr
              (le_trans ((Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
                (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b_ki) kq a).mp ha)
                (Nat.add_le_add_left (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki kq) _)))
      hL0 (by rwa [hProjEmpty]) (PureExec.refl c₀) hRel0 hH1
    rw [hProjEmpty, hc0regs, ← simulateQ_map] at hEqH
    have hEq := eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki S ℓ hPt MP hP hSpqr (hndlKeyIndAnsBudget S b_ki) hEqH
    rw [simulateQ_map] at hEq
    refine hEq.trans ?_
    congr 2
  have hEvalFinWrap : ∀ m (snap : RAMSnapshot R_wrapBase.r) s (b_out : Bool),
      m ≤ qTot → res.InvN m (proj8 snap) s → res.Reach m s → memOK snap.touched →
      eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.finishP R_wrapBase.tFin
            snap (BitCodec.encode b_out)))
        ((fun (out, s₀) => (out, unproj8 snap.data.regs s₀)) <$>
          simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.finishP R_base.tFin
              (proj8 snap) (BitCodec.encode b_out))) := by
    intro m snap s b_out hm hI hR hM
    obtain ⟨c₁, hL1, hH1⟩ := (hFinChal m (proj8 snap) s b_out hm hI hR hM).1
    obtain ⟨c₀, hL0, hRel0⟩ := hLoadProj snap (BitCodec.encode b_out) c₁ hL1
    have hc0regs : c₀.data.regs = snap.data.regs := by
      unfold ramLoad at hL0; dsimp only at hL0; split_ifs at hL0; injection hL0 with h; rw [← h]
    have hEqH := evalRAMPhase_shiftLift8_restrictHonest (hSliceLift R_base.finishP) le_rfl
      (P := ShortAnsAt W_chal (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b_ki)))
      (fun q a ha => by
        rcases q with mq | kq
        · exact ha
        · exact (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S b_ki) kq a).mpr
              (le_trans ((Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
                (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b_ki) kq a).mp ha)
                (Nat.add_le_add_left (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki kq) _)))
      hL0 hL1 (PureExec.refl c₀) hRel0 hH1
    rw [hc0regs, ← simulateQ_map] at hEqH
    have hEq := eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki S ℓ hPt MP hP hSpqr (hndlKeyIndAnsBudget S b_ki) hEqH
    rw [simulateQ_map] at hEq
    refine hEq.trans ?_
    congr 2
  have hEvalHandleNoRevWrap : ∀ m (snap : RAMSnapshot R_wrapBase.r) s (gq : (BhGA S ℓ).Domain),
      m < qTot → res.InvN (m + 1) (proj8 snap) s → res.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → memOK snap.touched →
      gq ≠ .inl (.inl .revealDhSecrets) →
      ∃ regs_s : Fin (R_base.r + 8) → ℕ,
        eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.handleP
              (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) gq)
              snap (BitCodec.encode gq)))
          ((fun (out, s₀) => (out, unproj8 regs_s s₀)) <$>
            simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.handleP
                (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
                (proj8 snap) (BitCodec.encode gq))) := by
    intro m snap s gq hm hI hR hgq hM hRev
    let tH_base := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq
    let tH := stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) gq
    have htHEq : tH = tH_base + Δ_step := stepFuel_hndlWrap_eq w R_base Δ_step gq
    have hDeltaGe52 : 52 ≤ Δ_step := by dsimp only [Δ_step, hndlKindStepSlack]; omega
    obtain ⟨c₁, hL1, hH1⟩ := (hStepNoRevChal m (proj8 snap) s gq hm hI hR hgq hM hRev).1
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
    have hCard0 : c₀.touched.card ≤ S_R := (Finset.card_le_card hTch0Sub).trans (by simp)
    have hMem0 : memOK c₀.touched := fun a ha => Finset.mem_range.mp (hTch0Sub ha)
    have h10LeTH : 10 ≤ tH := by clear * - htHEq hDeltaGe52; omega
    obtain ⟨steps, cP, hStepsLe, hPE, hRelP⟩ :=
      (hndlKindPrologue_dispatch hw64 R_base.handleP memOK snap gq hL0 hL1 h10LeTH hCard0 hMem0).2 hRev
    have hEqH := evalRAMPhase_shiftLift8_restrictHonest hSliceHandle
      (by clear * - htHEq hDeltaGe52 hStepsLe; omega : tH_base + steps ≤ tH)
      (P := ShortAnsAt W_chal (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b_ki)))
      (fun q a ha => by
        rcases q with mq | kq
        · exact ha
        · exact (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S b_ki) kq a).mpr
              (le_trans ((Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
                (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b_ki) kq a).mp ha)
                (Nat.add_le_add_left (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki kq) _)))
      hL0 hL1 hPE hRelP hH1
    rw [← simulateQ_map] at hEqH
    refine ⟨cP.data.regs, ?_⟩
    have hEq := eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki S ℓ hPt MP hP hSpqr (hndlKeyIndAnsBudget S b_ki) hEqH
    rw [simulateQ_map] at hEq
    refine hEq.trans ?_
    congr 2
  -- `.revealDhSecrets` evaluation equivalence helper on `R_wrapBase.handleP`
  have hEvalHandleRevWrap : ∀ m (snap : RAMSnapshot R_wrapBase.r) s,
      m < qTot → res.InvN (m + 1) (proj8 snap) s → res.Reach (m + 1) s → memOK snap.touched →
      ∃ snapOf : KeyIndResponse → RAMSnapshot R_wrapBase.r,
        (∀ ans, ShortAnsAt (keyIndSpec S) (hndlKeyIndAnsBudget S b_ki) .revealDhSecrets ans →
          memOK (snapOf ans).touched ∧ res.InvN m (proj8 (snapOf ans)) s ∧ res.Reach m s) ∧
        eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.handleP
              (stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) (.inl (.inl .revealDhSecrets)))
              snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))))
          (query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) >>=
            fun (ans : KeyIndResponse) =>
            pure (BitCodec.encode (α := KeyIndResponse) ans, snapOf ans)) := by
    intro m snap s hm hI hR hM
    let gq : (BhGA S ℓ).Domain := .inl (.inl .revealDhSecrets)
    let tH_base := stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq
    let tH := stepFuel w R_wrapBase.tStep R_wrapBase.tStepK (bhGame S ℓ) gq
    have htHEq : tH = tH_base + Δ_step := stepFuel_hndlWrap_eq w R_base Δ_step gq
    have hDeltaGe52 : 52 ≤ Δ_step := by dsimp only [Δ_step, hndlKindStepSlack]; omega
    have hDeltaEq : Δ_step = 22 * mMax + 30 := rfl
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
    have hPack1 : (packBits w (BitCodec.encode gq)).length = 1 := by
      rw [packBits_length hw0]
      change wordsFor w encInRevDhBits.length = 1
      rw [encInRevDhBits_len]; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
      rw [show 12 + w - 1 = 11 + 1 * w by omega, Nat.add_mul_div_right _ _ hw0,
        Nat.div_eq_of_lt (by omega)]
    have hFit12 : Fits w (BitCodec.encode gq).length := by
      change Fits w encInRevDhBits.length; rw [encInRevDhBits_len]
      exact lt_of_lt_of_le (by decide) hPow64
    have hFitPack2 : Fits w ((packBits w (BitCodec.encode gq)).length + 1) := by
      rw [hPack1]; exact lt_of_lt_of_le (by decide) hPow64
    have hL0 : ramLoad w snap (BitCodec.encode gq) =
        some ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0
          ((BitCodec.encode gq).length :: packBits w (BitCodec.encode gq))⟩,
          0, 0, snap.touched ∪ Finset.range ((packBits w (BitCodec.encode gq)).length + 1)⟩ := by
      unfold ramLoad; simp only [hFit12, hFitPack2, and_self, ↓reduceIte]
    obtain ⟨c₁, hL1, _⟩ := hLoadUnproj snap _ _ hL0
    set c₀ := RAMCfg.mk 0 ⟨snap.data.regs, writeWords snap.data.mem 0
      ((BitCodec.encode gq).length :: packBits w (BitCodec.encode gq))⟩
      0 0 (snap.touched ∪ Finset.range ((packBits w (BitCodec.encode gq)).length + 1))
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
      (hndlKindPrologue_dispatch hw64 R_base.handleP memOK snap gq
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
    let ansB : W_chal.Domain → ℕ :=
      ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt))
        (hndlKeyIndAnsBudget S b_ki)
    have hExec := revDhHandlerCode_exec (W := W_chal) (w := w) (qConst := 443) (qLen := 11)
      (basePC := 10) (T := tH) (Q := tH) (S := S_R) (fuel := tH - 8)
      (memOK := memOK) (fun _ _ hSub hm' a ha => hm' a (hSub ha))
      (ansW := ansB) (qBufOK := fun _ _ => True)
      (post := fun _ snap' => memOK snap'.touched ∧ res.InvN m (proj8 snap') s ∧ res.Reach m s)
      R_wrapBase.handleP hSliceRev (by decide) (by omega) (.inr .revealDhSecrets)
      (by rw [hQ0Enc]; exact encOutRevDhKiBits_len) (by rw [hQ0Enc]; exact encOutRevDhKiBits_nat)
      hQ0Dec trivial hPairEnc cP hpcP mMax
      (max_le_max_left 1 (wordsFor_mono w (Nat.add_le_add_left (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki .revealDhSecrets) 11)))
      (Finset.range S_R)
      hBaseCard hBaseMem hRangeSub (by rw [htchP]; exact hTch0Sub)
      (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by omega) hPow64)
      (lt_of_le_of_lt (by
        change 11 + hndlKeyIndAnsBudget S b_ki .revealDhSecrets + w - 1 ≤ nIO + 2 ^ 20 + w
        have hBL := hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki .revealDhSecrets
        dsimp only [b_ki, nIO, n_h] at hChalLeIO hBL ⊢
        clear * - hChalLeIO hBL; omega) hNioFits)
      (lt_of_le_of_lt (by
        have h1 : mMax ≤ nIO + 1 := by
          have hD : 22 * mMax + 30 ≤ nIO + 1 := hDeltaLeIO
          clear * - hD; omega
        clear * - h1; omega) hNioFits)
      (by clear * - htHEq hDeltaGe52 hqP; omega)
      (by clear * - htHEq htP hDeltaEq; omega)
      (by clear * - htHEq hDeltaEq; omega)
      (fun (ans : KeyIndResponse) c' _ hMemHi hRegsC hTchC _ => by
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
        exact ⟨fun a ha => Finset.mem_range.mp (hTchC ha), hI', hR'⟩)
    obtain ⟨snapOf, hSnapPost, hEqRev⟩ := hExec.2.2
    refine ⟨snapOf, fun ans hans => hSnapPost ans
      ((Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
        (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b_ki)
        .revealDhSecrets ans).mpr hans), ?_⟩
    have hfEq : 8 + (tH - 8) = tH := Nat.add_sub_cancel' (by clear * - htHEq hDeltaGe52; omega)
    have hEqH := eqOnAnsAt_to_restrictHonest (fun _ _ h => h) hEqRev
    have hEvalEq : evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.handleP tH snap (BitCodec.encode gq) =
        (fun o => match o with | some p => p | none => ([], RAMSnapshot.empty R_wrapBase.r)) <$>
          ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot R_wrapBase.r))) <$>
            ramRunWithin (spec := W_chal) w RAMMacros.none R_wrapBase.handleP tH (tH - 8) cP) := by
      unfold evalRAMPhase ramRunPhase
      rw [hL0]; dsimp only
      have hR : ramRunWithin (spec := W_chal) w RAMMacros.none R_wrapBase.handleP tH tH c₀ =
          ramRunWithin (spec := W_chal) w RAMMacros.none R_wrapBase.handleP tH (tH - 8) cP := by
        have hP := hPE.ramRunWithin (W := W_chal) (fuel := tH - 8)
        rw [hfEq] at hP
        exact hP
      rw [hR, Functor.map_map, map_eq_bind_pure_comp]
      congr 1; funext o; cases o <;> rfl
    have hLHS_H : simulateQ (restrictHonest (ShortAnsAt W_chal ansB))
        (evalRAMPhase (spec := W_chal) w RAMMacros.none R_wrapBase.handleP tH snap (BitCodec.encode gq)) =
        simulateQ (restrictHonest (ShortAnsAt W_chal ansB))
          ((fun o => match o with | some p => p | none => ([], RAMSnapshot.empty R_wrapBase.r)) <$>
            (do let ans ← (query (spec := unifSpec + W_chal) (.inr (.inr .revealDhSecrets)) :
                    OracleComp (unifSpec + W_chal) (W_chal.Range (.inr .revealDhSecrets)))
                pure (some (BitCodec.encode (α := KeyIndResponse) ans, snapOf ans)))) := by
      rw [hEvalEq]
      conv_lhs => rw [simulateQ_map]
      conv_rhs => rw [simulateQ_map]
      exact congrArg _ hEqH
    have hEqSim := eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki S ℓ hPt MP hP hSpqr
      (hndlKeyIndAnsBudget S b_ki) hLHS_H
    have hRHS_eq : simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        ((fun o => match o with | some p => p | none => ([], RAMSnapshot.empty R_wrapBase.r)) <$>
          (do let ans ← (query (spec := unifSpec + W_chal) (.inr (.inr .revealDhSecrets)) :
                  OracleComp (unifSpec + W_chal) (W_chal.Range (.inr .revealDhSecrets)))
              pure (some (BitCodec.encode (α := KeyIndResponse) ans, snapOf ans)))) =
        (query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets) >>=
          fun (ans : KeyIndResponse) => pure (BitCodec.encode (α := KeyIndResponse) ans, snapOf ans)) := by
      simp only [map_bind, map_pure, simulateQ_bind, simulateQ_pure]; rfl
    exact hEqSim.trans (congrArg (simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))) hRHS_eq)
  -- Assemble `HndlKindObsChain` on `R_wrap`
  have hObsWrap : HndlKindObsChain S ℓ MP b b_ki qStart w nIO qTot (cnt 0) (cnt 1) R_wrap := by
    rcases Nat.eq_zero_or_pos qTot with hq0 | hqPos
    · dsimp only [HndlKindObsChain]; rw [hq0]; intro _ _; trivial
    · have hWrapEq : R_wrap = R_wrapBase := by
        have hne : qTot ≠ 0 := Nat.ne_of_gt hqPos
        dsimp only [R_wrap, hndlKindWrapTransducer, zeroStepAtZero]
        change (if qTot = 0 then { R_wrapBase with tStep := 0 } else R_wrapBase) = R_wrapBase
        simp only [hne, ↓reduceIte]
      rw [hWrapEq]
      have hObsLoop : ∀ m k0 k1 (snap : RAMSnapshot R_wrapBase.r) (s : Rk.σ.denote),
          m ≤ qTot → memOK snap.touched → res.InvN m (proj8 snap) s → res.Reach m s →
          HndlKindObsLoop S ℓ MP b b_ki qStart w nIO R_wrapBase m k0 k1 snap := by
        intro m
        induction m with
        | zero => intro _ _ _ _ _ _ _ _; trivial
        | succ m ih =>
            intro k0 k1 snap s hle hM hI hR
            dsimp only [HndlKindObsLoop]
            intro gq hlen _ p hp
            by_cases hRev : gq = .inl (.inl .revealDhSecrets)
            · subst hRev
              obtain ⟨snapOf, hPostRev, hEqRev⟩ := hEvalHandleRevWrap m snap s (by omega) hI hR hM
              unfold eqOnAnsAt at hEqRev
              rw [hEqRev] at hp
              simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff,
                support_pure, Set.mem_singleton_iff] at hp
              rcases hp with ⟨ans, hans, rfl⟩
              have hQ : simulateQ (restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki))
                  (query (spec := unifSpec + keyIndSpec S) (.inr .revealDhSecrets)) =
                  restrictAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki) (.inr .revealDhSecrets) := by
                simp [OracleSpec.query]
              rw [hQ] at hans
              simp only [restrictAnsAt, support_map, Set.mem_image] at hans
              rcases hans with ⟨⟨(ans' : KeyIndResponse), hAnsShort⟩, _, rfl⟩
              obtain ⟨hM', hI', hR'⟩ := hPostRev ans' hAnsShort
              have hNonEmpty : BitCodec.encode (α := KeyIndResponse) ans' ≠ [] := by
                intro hNil
                have hL := lawful_keyIndResponse ans' []
                rw [hNil, List.nil_append] at hL
                have hDecNil : BitCodec.decode (α := KeyIndResponse) [] = none := rfl
                rw [hDecNil] at hL; cases hL
              have hDec : (bhGame S ℓ).decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode ans') = ans' := by
                change decodeOrDefault _ (BitCodec.encode ans') = ans'
                unfold decodeOrDefault
                have hL := lawful_keyIndResponse ans' []
                simp only [List.append_nil] at hL; rw [hL]
              have hLenAns : (BitCodec.encode ans').length ≤
                  hndlBhAnsBudget S ℓ b qStart (.inl (.inl .revealDhSecrets)) := by
                unfold ShortAnsAt at hAnsShort
                have hE : (BitCodec.encode (⟨.revealDhSecrets, ans'⟩ : Σ q', (keyIndSpec S).Range q')).length =
                    (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery S)).length +
                      (BitCodec.encode ans').length := List.length_append
                rw [hE] at hAnsShort
                dsimp only [hndlBhAnsBudget, hndlKeyIndAnsBudget, b_ki] at hAnsShort ⊢
                clear * - hAnsShort; omega
              exact ⟨hNonEmpty, ⟨ans', rfl, hDec⟩, hLenAns, trivial,
                ih _ _ (snapOf ans') s (by omega) hM' hI' hR'⟩
            · obtain ⟨regs_s, hEqW⟩ := hEvalHandleNoRevWrap m snap s gq (by omega) hI hR hlen hM hRev
              unfold eqOnAnsAt at hEqW
              rw [hEqW, simulateQ_map, support_map, Set.mem_image] at hp
              rcases hp with ⟨⟨outBits, snapB⟩, hmemB, rfl⟩
              have hNB : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
                  (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                    (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.handleP
                      (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
                      (proj8 snap) (BitCodec.encode gq)))).IsQueryBoundP
                  (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 :=
                evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery hLawW MP hKiLe20 hShortMPrim
                  (fun rawLen bs hbuf => by
                    obtain ⟨q, hbs, hqne⟩ := compKindExactBuf_noRevDh_imp_ne S ℓ w MP_args hw0 hbuf
                    exact ⟨q, hbs, fun kq hk hEq => hqne (by rw [hk, hEq])⟩)
                  (hCanStepNoRev m (proj8 snap) s gq (by omega) hI hR hlen hRev)
              rw [support_restrictAnsAt_eq_of_noBadQuery hKiEqHndl _ hNB] at hmemB
              have hSup := phaseOKG_support_of_answersIn eW w RAMMacros.none (@sEnc _ _) qcs.A
                _ _ _ _ _ _ _ _ (hStepOK_canon m gq (proj8 snap) s (by omega) hlen hI hR)
                implObs hAnsObs (outBits, snapB)
                (by dsimp only [implObs]; rw [QueryImpl.simulateQ_compose]; exact hmemB)
              obtain ⟨v, hv, _, hneOut, hEnc, hDec, hTight, hWF, hI'⟩ := hSup
              have hR' : res.Reach m v.2 := hRstep m s (by omega) hR gq hlen v hv
              have hM' : memOK (unproj8 regs_s snapB).touched := by
                have hHBase := (hHStep m (proj8 snap) s gq (by omega) hI hR hlen hM).1
                have hHBaseM := ramPhaseHaltsStepAt_with_memOK hHBase
                have hSuppSub : (outBits, snapB) ∈ supportWhere
                    (ShortAnsAt W_chal ansClassic)
                    (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.handleP
                      (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
                      (proj8 snap) (BitCodec.encode gq)) :=
                  mem_supportWhere_evalRAMPhase_of_simMPrim
                    hShortMPrim (fun kq => hKiLe20 kq) hmemB
                have hPostM := evalRAMPhase_post_of_haltsStepAt
                  hHBaseM hSuppSub
                exact hPostM.1
              have hI'_unp : res.InvN m (proj8 (unproj8 regs_s snapB)) v.2 :=
                (congrArg (fun x => res.InvN m x v.2) (proj8_unproj8 regs_s snapB)).mpr hI'
              refine ⟨hneOut, ?_, hTight.trans (bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart gq),
                by rw [hDec]; exact hWF,
                ih _ _ (unproj8 regs_s snapB) v.2 (by omega) hM' hI'_unp hR'⟩
              refine ⟨(e2eTargetGameCodecSat S ℓ Pt w).rdec gq v.1, hEnc, hDec⟩
      -- Init phase of `HndlKindObsChain`
      dsimp only [HndlKindObsChain]
      intro p hp
      unfold eqOnAnsAt at hEvalInitWrap
      rw [hEvalInitWrap, simulateQ_map, support_map, Set.mem_image] at hp
      rcases hp with ⟨⟨outBits, snapB⟩, hmemB, rfl⟩
      have hNB : (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
          (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
            (evalRAMPhase (spec := W_chal) w RAMMacros.none R_base.initP R_base.tInit
              (RAMSnapshot.empty numRegs) (BitCodec.encode ())))).IsQueryBoundP
          (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0 :=
        evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery hLawW MP hKiLe20 hShortMPrim
          (fun _ _ hf => False.elim hf) hCanInit0
      rw [support_restrictAnsAt_eq_of_noBadQuery hKiEqHndl _ hNB] at hmemB
      have hSup := phaseOK_support_of_answersIn eW w RAMMacros.none (@sEnc _ _) qcs.A
        _ _ _ _ _ _ _ _ hInitOK implObs hAnsObs (outBits, snapB)
        (by dsimp only [implObs]; rw [QueryImpl.simulateQ_compose]; exact hmemB)
      obtain ⟨v, hv, _, _, hI₀⟩ := hSup
      have hR₀ : res.Reach qTot v.2 := hRinit v hv
      have hM₀ : memOK (unproj8 (RAMSnapshot.empty R_wrapBase.r).data.regs snapB).touched := by
        have hHInitM := ramPhaseHaltsStepAt_with_memOK hHInit.1
        have hSuppSub := mem_supportWhere_evalRAMPhase_of_simMPrim
          hShortMPrim (fun kq => hKiLe20 kq) hmemB
        exact (evalRAMPhase_post_of_haltsStepAt
          hHInitM hSuppSub).1
      have hI₀_unp : res.InvN qTot (proj8 (unproj8 (RAMSnapshot.empty R_wrapBase.r).data.regs snapB)) v.2 :=
        (congrArg (fun x => res.InvN qTot x v.2) (proj8_unproj8 _ snapB)).mpr hI₀
      exact hObsLoop qTot (cnt 0) (cnt 1) _ v.2 le_rfl hM₀ hI₀_unp hR₀
  exact ⟨hObsWrap, hInitOK, hStepOK_canon, hFinOK, hAnsObs, hEvalInitWrap,
    fun m snap s b_out hm hI hR hM => ⟨snap.data.regs, hEvalFinWrap m snap s b_out hm hI hR hM⟩,
    hEvalHandleNoRevWrap, hEvalHandleRevWrap⟩

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapObs
