/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import HndlKindChainWithin, HndlKindObsChain, hndlWrapKindRed appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound, hndlKeyIndAnsBudget appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import HaltedKindRedCodeResidualWide, compTwoOpsInst, haltedKindWideBaseTransducer appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close -- proof-setup: allow-public-import haltedKindResidualWide17_of_obligations appears in public signatures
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
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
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
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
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
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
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
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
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
# HNDL Stage-2 Kind Transducer Wrapper (`hndlKindWrapTransducer`)

Wraps the read-only classical Stage-2 handshake reduction transducer
`R_base := haltedKindWideBaseTransducer ... res` (`HaltedCompPureKit`) with the 44-instruction
`hndlKindPrologue w` (`RamGadgets`) to handle `.inl (.inl .revealDhSecrets)` natively under HNDL:

1. **§1 (`hndlKindWrapTransducer`, Step Slack & Tight Relocation):**
   Lifts `R_base.initP` / `R_base.finishP` via `liftRegs8`, prepends `hndlKindPrologue w` to
   `shiftLift8 44 R_base.handleP`, shifts step fuels by `hndlKindStepSlack S bK w ≤ nIO + 1`, and
   proves `R_wrap.r = 24 ≤ 256`, `relocTransducer1BitsTight R_wrap ≤ 341_000_000`, and phase-length
   sum `≤ 600_300`.
2. **§2 (`WireQDom` No-`.revealDhSecrets` & `RAMPhaseCanonQueriesWhere` on `R_base`):**
   Proves that `R_base.initP` and `R_base.finishP` emit zero queries, and `R_base.handleP` never
   emits `.inr .revealDhSecrets` on any input `gq ≠ .inl (.inl .revealDhSecrets)`, enabling exact
   answer-budget transfer across `hndlKeyIndAnsChal` ↔ `2 ^ 20` and
   `hndlKeyIndAnsBudget` ↔ `keyIndAnsBudget`.
3. **§3 (`hndlKindPrologue` Execution & `HndlKindChainWithin` / `HndlKindObsChain`):**
   Executes `hndlKindPrologue w` on both arms (`gq = .inl (.inl .revealDhSecrets)` via
   `revDhHandlerCode_exec`, preserving `kindInvN` via `Prims.Repr_stable` and `kindReach` via
   `KindReach.step_noop`; `gq ≠ .inl (.inl .revealDhSecrets)` via `PureExec` + `shiftLift8`),
   assembling `HndlKindChainWithin` and `HndlKindObsChain` at `hndlKeyIndAnsBudget S bK` with
   `T_R_wrap = ramTime c_min qTot nIO + qTot * (nIO + 1)` still satisfying the exact same
   `2 * T_R_wrap + 12 * W_R_exec + 128 * c_R_exec ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min`
   slack bound as `haltedKindWideTransducer_bundle`.
4. **§4 (`eqOnAnsAt` Kernel Coupling & `hndlKindWrapTransducer_bundle`):**
   Couples `simulateQ (simMPrimAdv ...) (R_wrap.evalKernel ... (fun _ => B_A) () qTot)` to
   `hndlWrapKindRed (reSampR ... Re.kindRed) B_A` at `hndlKeyIndAnsBudget S bK` via structural
   induction on `B_A`, exporting `hndlKindWrapTransducer_bundle` ready for `HndlKindRam`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMCfg RAMData RAMInstr RAMMacros RAMProgram
  RAMSnapshot RAMStep OracleRAMTransducer TransducerWireSpec AllGameQueriesFit
  Fits RAMWidthOK RAMWordWindow ShortAnsAt RAMPhaseHaltsStepAt
  RAMPhaseCanonQueriesWhere ramRunHaltsAt
  ramCanonQueriesWhere ramLoad ramStep ramStepWithin ramRunWithin ramInstrPreCost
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
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
  (haltedKindResidualWide17_of_obligations haltedKindResidualWide17_of_obligations_rc)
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

private theorem mem_supportAnsAt_pure {ι α : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {a b : α} :
    a ∈ supportAnsAt (spec := W) ansW (pure b) ↔ a = b := by
  simp [supportAnsAt]

private theorem zeroStepAtZero_r (qTot : ℕ) (R : OracleRAMTransducer) :
    (zeroStepAtZero qTot R).r = R.r := by
  unfold zeroStepAtZero; split_ifs <;> rfl

private theorem compQFit_true {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) : ∀ {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ρ : Env Γ), compQFit A (fun _ _ => True) cm ρ
  | _, _, .ret _, _ => trivial
  | _, _, .sample _ _, _ => trivial
  | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, ρ => ⟨compQFit_true A c ρ, fun v _ => compQFit_true A k (.cons v ρ)⟩
  | _, _, .ite _ t e, ρ => by
      dsimp only [compQFit]; split_ifs <;> exact compQFit_true A _ ρ
  | _, _, .caseOpt e n s, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_true A n ρ
      · exact compQFit_true A s (.cons _ ρ)
  | _, _, .caseSum e l r, ρ => by
      dsimp only [compQFit]; cases e.eval ρ
      · exact compQFit_true A l (.cons _ ρ)
      · exact compQFit_true A r (.cons _ ρ)
  | _, _, .iter _ _ b, ρ => fun _ _ a _ => compQFit_true A b (.cons a ρ)
  | _, _, .anyM _ _ p, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .findM _ _ p, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .mapM _ _ f, ρ => fun x _ => compQFit_true A f (.cons x ρ)
  | _, _, .consumeFirstM _ _ p _, ρ => fun x _ => compQFit_true A p (.cons x ρ)
  | _, _, .foldM _ _ _ f, ρ => fun _ _ x _ acc _ => compQFit_true A f (.cons x (.cons acc ρ))

private def unliftValLoc {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftValLoc {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)}
    (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftValLoc y) = y :=
  eq_of_heq ((liftVal_heq (unliftValLoc y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem unliftValLoc_liftVal {ℓ : ℕ} {Pt : Type} {t : Ty (e2eSig ℓ)} (x : t.denote) :
    unliftValLoc (Pt := Pt) (liftVal (Pt := Pt) x) = x :=
  eq_of_heq ((cast_heq (liftTy_denote_eq t) (liftVal x)).trans (liftVal_heq x))

private theorem unliftValLoc_prod_fst {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftValLoc (Pt := Pt) (t := .prod a b) p).1 = unliftValLoc (Pt := Pt) (t := a) p.1 := by
  have h := congrArg Prod.fst (liftVal_unliftValLoc (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h
  have h2 := congrArg (unliftValLoc (Pt := Pt) (t := a)) h
  rwa [unliftValLoc_liftVal] at h2

private theorem unliftValLoc_prod_snd {ℓ : ℕ} {Pt : Type} {a b : Ty (e2eSig ℓ)}
    (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftValLoc (Pt := Pt) (t := .prod a b) p).2 = unliftValLoc (Pt := Pt) (t := b) p.2 := by
  have h := congrArg Prod.snd (liftVal_unliftValLoc (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h
  have h2 := congrArg (unliftValLoc (Pt := Pt) (t := b)) h
  rwa [unliftValLoc_liftVal] at h2

private theorem unliftValLoc_nat {ℓ : ℕ} {Pt : Type} (n : ℕ) :
    @Eq ℕ (unliftValLoc (ℓ := ℓ) (Pt := Pt) (t := (.nat : Ty (e2eSig ℓ))) n) n :=
  unliftValLoc_liftVal (ℓ := ℓ) (Pt := Pt) (t := (.nat : Ty (e2eSig ℓ))) n

private theorem unliftValLoc_drvInsts_length {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    (y : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote) :
    (unliftValLoc y).2.2.2.1.length = y.2.2.2.1.length := by
  have h := congrArg (fun z : (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)).denote => z.2.2.2.1.length)
    (liftVal_unliftValLoc y)
  simpa only [liftVal, List.length_map] using h

private theorem reSampC_bind_ret_eval_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I₀ : Iface S₀ T} (f : SampFn I₀) {Γ : List (Ty S₀)} {a b : Ty S₀}
    (e : Expr O Γ a) (k : Comp O I₀ (a :: Γ) b) (ρ : Env Γ) :
    (reSampC f (.bind (.ret e) k)).eval ρ = (reSampC f k).eval (.cons (e.eval ρ) ρ) :=
  pure_bind (e.eval ρ) (fun x => (reSampC f k).eval (.cons x ρ))

private theorem ite_eq_of_branches_loc {α : Type} {P : Prop} [inst : Decidable P] {a b c : α}
    (h1 : a = c) (h2 : b = c) : (if P then a else b) = c := by
  cases inst with
  | isFalse _ => exact h2
  | isTrue _ => exact h1

private theorem foldr_get_none_of_le_loc {α : Type} (L i : ℕ) (h : L ≤ i) :
    ∀ (ys : List α),
      (ys.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some x else acc.2)) (0, none)).2 =
        none
  | [] => rfl
  | _ :: ys => by
      dsimp only [List.foldr]
      rw [decide_eq_false (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact foldr_get_none_of_le_loc L i h ys

private theorem localListGetOptE_eval_none_of_le_loc {ℓ : ℕ} {O : Ops (e2eSig ℓ)}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (K : ℕ)
    (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (ρ : Env Γ)
    (hle : (lE.eval ρ).length ≤ iE.eval ρ) :
    (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE K lE iE).eval ρ = none := by
  unfold Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
  dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, env_get_zero, env_get_succ]
  exact foldr_get_none_of_le_loc (lE.eval ρ).length (iE.eval ρ) hle ((lE.eval ρ).take K)

private theorem prepLocalSmE2EE_eval_of_ge_loc {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (qStart nCorr nPrins : ℕ) (s0 : (e2eDrvStateTy S ℓ).denote) (ix0 : ℕ)
    (sq0 : CryptoVerification.E2E.Costed.smQT.denote)
    (hle : s0.2.2.2.1.length ≤ ix0) :
    (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      qStart nCorr nPrins).eval (.cons (s0, (ix0, sq0)) .nil) =
      .inl ((none, (none, none)), s0) := by
  set ρ : Env [prepLocalSmInTy S ℓ] := .cons (s0, (ix0, sq0)) .nil
  unfold prepLocalSmE2EE Computational.Proofs.E2E.Dsl.LocalSessionStepAux.emptySmRespE
  dsimp only [Expr.eval]
  refine ite_eq_of_branches_loc rfl ?_
  have hNone :
      (Computational.Proofs.E2E.Dsl.LocalSessionStepAux.listGetOptE
        (O := e2eOps ℓ P C K decT encT) qStart
        (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd .v0))).eval ρ = none :=
    localListGetOptE_eval_none_of_le_loc (O := e2eOps ℓ P C K decT encT) qStart _ _ ρ
      (by dsimp only [ρ, Expr.eval, Expr.v0, env_get_zero]; exact hle)
  rw [hNone]
  rfl

theorem reSampC_haltedStepLocalSmGenC_eval_of_ge_loc {S : SignalPqxdh.Setup} {ℓ : ℕ}
    {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (f : SampFn I₀) (b : SignalPqxdh.QueryBudget) (qSt qI qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (atomicE2EOps ℓ P C K decT encT) Γ
      (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (atomicE2EOps ℓ P C K decT encT) Γ .nat)
    (sqE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (atomicSmQT ℓ Pt))
    (ρ : Env Γ) (hle : (σHE.eval ρ).1.2.2.2.1.length ≤ idxE.eval ρ) :
    (reSampC f (haltedStepLocalSmGenC ops I₀ hsmp b qSt qI qep σHE idxE sqE)).eval ρ =
      pure ((none, (none, none)), σHE.eval ρ) := by
  unfold haltedStepLocalSmGenC
  dsimp only
  rw [reSampC_bind_ret_eval_loc, reSampC_bind_ret_eval_loc]
  let sH := σHE.eval ρ
  let i := idxE.eval ρ
  let sq := sqE.eval ρ
  let τIn : Ty (atomicSig ℓ Pt) :=
    .prod (.prod (liftTy (Pt := Pt) (e2eDrvStateTy S ℓ)) (.list (sessHTy ℓ Pt)))
      (.prod .nat (atomicSmQT ℓ Pt))
  let ρIn : Env (τIn :: Γ) := .cons (t := τIn) (sH, (i, sq)) ρ
  let xIn := unliftValLoc (Pt := Pt) (t := prepLocalSmInTy S ℓ) (sH.1, (i, sq))
  have harg : (sH.1, (i, sq)) = liftVal (Pt := Pt) (t := prepLocalSmInTy S ℓ) xIn :=
    (liftVal_unliftValLoc (t := prepLocalSmInTy S ℓ) _).symm
  have hxLen : xIn.1.2.2.2.1.length = sH.1.2.2.2.1.length := by
    dsimp only [xIn, prepLocalSmInTy]
    rw [unliftValLoc_prod_fst, unliftValLoc_drvInsts_length]
  have hxi : xIn.2.1 = i := by
    dsimp only [xIn, prepLocalSmInTy]
    rw [unliftValLoc_prod_snd, unliftValLoc_prod_fst, unliftValLoc_nat (ℓ := ℓ) (Pt := Pt)]
  let prepAppE : Expr (atomicE2EOps ℓ P C K decT encT) (τIn :: Γ)
      (liftTy (Pt := Pt) (Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmOutTy S ℓ)) :=
    ops.appLiftE
      (prepLocalSmE2EE (S := S) (min qSt (min b.q_total S.N_send_tot)) b.q_total b.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0))
  have happ : prepAppE.eval ρIn =
      liftVal (Pt := Pt)
        ((prepLocalSmE2EE (S := S) (min qSt (min b.q_total S.N_send_tot)) b.q_total
          b.q_total).eval (.cons xIn .nil)) :=
    ops.appLiftE_eval
      (prepLocalSmE2EE (S := S) (min qSt (min b.q_total S.N_send_tot)) b.q_total b.q_total)
      (.pair (.fst (.fst .v0)) (.snd .v0))
      ρIn xIn harg
  have hprep := prepLocalSmE2EE_eval_of_ge_loc (Pt := Pt) (P := P) (C := C) (K := K)
    (decT := decT) (encT := encT)
    (min qSt (min b.q_total S.N_send_tot)) b.q_total b.q_total
    xIn.1 xIn.2.1 xIn.2.2
    (by rw [hxLen, hxi]; exact hle)
  have hEta : (xIn.1, (xIn.2.1, xIn.2.2)) = xIn := Prod.ext rfl (Prod.eta xIn.2)
  rw [hEta] at hprep
  rw [hprep] at happ
  change (reSampC f (.caseSum .v0 _ _)).eval (.cons (prepAppE.eval ρIn) ρIn) = _
  rw [happ, show liftVal (Pt := Pt) (t :=
      Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch.prepLocalSmOutTy S ℓ)
      (Sum.inl ((none, (none, none)), xIn.1)) =
      Sum.inl ((none, (none, none)), liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1) from rfl]
  dsimp only [reSampC, Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get]
  have hx1 : liftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) xIn.1 = sH.1 := by
    dsimp only [xIn, prepLocalSmInTy]
    rw [unliftValLoc_prod_fst, liftVal_unliftValLoc]
  rw [hx1]
  exact congrArg (fun p => pure ((none, (none, none)), p)) (Prod.eta sH)

theorem reSampC_kindHandleHalted_eval_sm_loc {S : SignalPqxdh.Setup} {Pt : Type} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {SessH : Type}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (subs : HaltedKindSubprograms S (Pt := Pt) ℓ P C K decT encT SessH)
    (b : SignalPqxdh.QueryBudget) (qStart qDR qep : ℕ)
    (s : (drvKindHaltedTy subs).denote) (i : ℕ) (sq : (SessG ℓ).Domain) :
    (reSampC f (kindHandleHalted subs b qStart qDR qep)).eval
        (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).qenc (.inr (i, sq))) .nil)) =
      ((reSampC f (subs.haltedStepLocalSmC b qStart qDR qep
          (Γ := [Ty.prod .nat (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt)),
            drvKindHaltedTy subs, (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).Q])
          .v1 (.fst .v0) (.snd .v0))).eval
        (.cons (i, smQenc sq) (.cons s (.cons (Sum.inr (i, smQenc sq)) .nil))) >>=
        fun v => pure ((.inr v.1 : (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt).R.denote), v.2)) := rfl

/-! ## §1. `hndlKindWrapTransducer` Definition, Step-Slack & Tight Relocation Bounds -/

section TransducerDef

/-- Exact per-step time slack added to `R_base.tStep` / `R_base.tStepK` for `hndlKindPrologue w`:
covers the 9-step prologue + `revDhHandlerCode` (`22 * mMax + 20`) on `.revealDhSecrets`, and
covers the `≤ 10`-step jump to PC `44` on all non-`.revealDhSecrets` queries. -/
@[expose] def hndlKindStepSlack (S : Setup) (bK : QueryBudget) (w : ℕ) : ℕ :=
  22 * max 1 (wordsFor w (11 + hndlKeyIndAnsChal S bK .revealDhSecrets)) + 30

/-- Base HNDL-wrapped Stage-2 transducer (before `zeroStepAtZero qTot`):
wraps `R_base := haltedKindWideBaseTransducer ... res` with 8 scratch registers and
`hndlKindPrologue w`. -/
@[expose] def hndlKindWrapBaseTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    OracleRAMTransducer :=
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
  let bK := keyIndReductionBudget S qStart b
  let Δ := hndlKindStepSlack S bK w
  { r := R_base.r + 8
    initP := liftRegs8 R_base.initP
    handleP := hndlKindPrologue w ++ shiftLift8 44 R_base.handleP
    finishP := liftRegs8 R_base.finishP
    tInit := R_base.tInit
    tStep := R_base.tStep + Δ
    tFin := R_base.tFin
    tStepK := R_base.tStepK.map (· + Δ) }

/-- Concrete HNDL-wrapped Stage-2 transducer with `zeroStepAtZero qTot`. -/
@[expose] def hndlKindWrapTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    OracleRAMTransducer :=
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  zeroStepAtZero qTot (hndlKindWrapBaseTransducer S ℓ MP qep w n hWin b qStart qs hLaw hPtW res)

private theorem wordsFor_le_div64_loc (w x : ℕ) (hw64 : 64 ≤ w) (hx : 1 ≤ x) :
    wordsFor w x ≤ (x + 63) / 64 := by
  have hw0 : 0 < w := by omega
  have h2 : wordsFor w x ≤ wordsFor 64 x := by
    unfold wordsFor
    simp only [Nat.ne_of_gt hw0, (by decide : (64 : ℕ) ≠ 0), ↓reduceIte]
    have hsub : x + w - 1 = (x - 1) + w := by omega
    have hsub64 : x + 64 - 1 = (x - 1) + 64 := by omega
    rw [hsub, hsub64, Nat.add_div_right _ hw0, Nat.add_div_right _ (by decide)]
    exact Nat.add_le_add_right (Nat.div_le_div_left hw64 (by decide)) 1
  have h64 : wordsFor 64 x = (x + 63) / 64 := by
    unfold wordsFor; simp
  rwa [← h64]

private theorem hndlKindStepSlack_arith_loc (nIO mMax : ℕ)
    (hIO : 1000 ≤ nIO) (hm : mMax ≤ (11 + nIO + 63) / 64 + 1) :
    mMax < compNatHB nIO ∧ 22 * mMax + 30 ≤ nIO + 1 := by
  constructor
  · unfold compNatHB; omega
  · omega

/-- Arithmetic bounds for `hndlKindStepSlack`: under `w ≥ 64` and `n_h = hndlCliWireBound`,
`hndlKeyIndAnsChal S bK .revealDhSecrets ≤ nIO`, `mMax < compNatHB nIO`, and
`hndlKindStepSlack S bK w ≤ nIO + 1`. -/
theorem hndlKindStepSlack_bounds (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart n w : ℕ)
    (hw64 : 64 ≤ w) :
    let bK := keyIndReductionBudget S qStart b
    let n_h := hndlCliWireBound S b qStart n
    let nIO := sessionIOBound ℓ qep n_h
    let mMax := max 1 (wordsFor w (11 + hndlKeyIndAnsChal S bK .revealDhSecrets))
    hndlKeyIndAnsChal S bK .revealDhSecrets ≤ nIO ∧
    mMax < compNatHB nIO ∧
    hndlKindStepSlack S bK w ≤ nIO + 1 := by
  intro bK n_h nIO mMax
  have hPow17_28 : (2 : ℕ) ^ 17 ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) (by decide)
  have h1000_28 : 1000 ≤ (2 : ℕ) ^ 28 :=
    Nat.le_trans (by decide : 1000 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by decide) (by decide))
  have hIO_ge : n_h + 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]
    unfold sessionIOBound sessionGameAnsBound sessionAnsSlack
    omega
  have hChalLe : hndlKeyIndAnsChal S bK .revealDhSecrets ≤ nIO := by
    have hnh : 290 * min (min bK.q_on bK.q_total) S.N_dh ≤ n_h := by
      dsimp only [n_h, hndlCliWireBound, bK]; exact Nat.le_add_left _ _
    dsimp only [hndlKeyIndAnsChal, hndlKeyIndAnsBudget]
    exact Nat.le_trans (Nat.add_le_add hnh hPow17_28) hIO_ge
  have hWordsLe : wordsFor w (11 + hndlKeyIndAnsChal S bK .revealDhSecrets) ≤
      (11 + nIO + 63) / 64 :=
    (wordsFor_mono w (Nat.add_le_add_left hChalLe 11)).trans
      (wordsFor_le_div64_loc w (11 + nIO) hw64 (by omega))
  have hmMaxLe : mMax ≤ (11 + nIO + 63) / 64 + 1 :=
    Nat.max_le.mpr ⟨Nat.le_add_left 1 _, hWordsLe.trans (Nat.le_succ _)⟩
  have hIO_1000 : 1000 ≤ nIO :=
    h1000_28.trans ((Nat.le_add_left _ _).trans hIO_ge)
  obtain ⟨hLt, hSlack⟩ := hndlKindStepSlack_arith_loc nIO mMax hIO_1000 hmMaxLe
  exact ⟨hChalLe, hLt, hSlack⟩

private theorem hndlKindPrologue_instrBits_le {r w : ℕ} (hr : r ≤ 248) (hw192 : w ≤ 192) :
    ((hndlKindPrologue (r := r) w).map ramInstrBits).sum ≤ 4000 := by
  have hStep : ∀ ins : RAMInstr (r + 8),
      (match ins with
       | .const _ v => v ≤ 2 ^ 11 ∧ r + 8 ≤ 256
       | .copy _ _ => r + 8 ≤ 256
       | .bin _ _ _ _ => r + 8 ≤ 256
       | .load _ _ => r + 8 ≤ 256
       | .store _ _ => r + 8 ≤ 256
       | .jump t => t ≤ 64
       | .branch _ t => t ≤ 64 ∧ r + 8 ≤ 256
       | .rand _ _ => r + 8 ≤ 256
       | .query _ _ _ _ => r + 8 ≤ 256
       | .halt _ _ => r + 8 ≤ 256
       | .«macro» _ _ _ _ _ => False) →
      ramInstrBits ins ≤ 80 := by
    intro ins h
    have hReg : ∀ (x : Fin (r + 8)), _root_.MainSecurity.natFieldBits x.val ≤ 18 := fun x => by
      have hx : x.val < 2 ^ 8 := lt_of_lt_of_le x.isLt (by omega)
      have h1 := Computational.Proofs.WordRAM.Link.NativeRelocCap.natFieldBits_le_of_lt_pow hx
      omega
    have hTgt : ∀ t ≤ 64, _root_.MainSecurity.natFieldBits t ≤ 16 := fun t ht => by
      have h1 := Computational.Proofs.WordRAM.Link.NativeRelocCap.natFieldBits_le_of_lt_pow
        (k := 7) (by omega : t < 2 ^ 7)
      omega
    have hVal : ∀ v ≤ 2 ^ 11, _root_.MainSecurity.natFieldBits v ≤ 26 := fun v hv => by
      have h1 := Computational.Proofs.WordRAM.Link.NativeRelocCap.natFieldBits_le_of_lt_pow
        (k := 12) (by omega : v < 2 ^ 12)
      omega
    cases ins with
    | const d v =>
        dsimp only [ramInstrBits]; have := hReg d; have := hVal v h.1; omega
    | copy d s =>
        dsimp only [ramInstrBits]; have := hReg d; have := hReg s; omega
    | bin op d a b =>
        dsimp only [ramInstrBits]; have := hReg d; have := hReg a; have := hReg b; omega
    | load d a =>
        dsimp only [ramInstrBits]; have := hReg d; have := hReg a; omega
    | store a v =>
        dsimp only [ramInstrBits]; have := hReg a; have := hReg v; omega
    | jump t =>
        dsimp only [ramInstrBits]; have := hTgt t h; omega
    | branch c t =>
        cases c with
        | eq a b | lt a b =>
            dsimp only [ramInstrBits]; have := hReg a; have := hReg b; have := hTgt t h.1; omega
    | rand d s =>
        dsimp only [ramInstrBits]; have := hReg d; have := hReg s; omega
    | query a b c d =>
        dsimp only [ramInstrBits]
        have := hReg a; have := hReg b; have := hReg c; have := hReg d; omega
    | halt a b =>
        dsimp only [ramInstrBits]; have := hReg a; have := hReg b; omega
    | «macro» _ _ _ _ _ => exact h.elim
  have hAll : ∀ ins ∈ hndlKindPrologue (r := r) w, ramInstrBits ins ≤ 80 := by
    intro ins hins
    unfold hndlKindPrologue revDhHandlerCode
      Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.shiftPrefixCode at hins
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hins
    rcases hins with h | h
    · repeat' rcases h with rfl | h
      all_goals exact hStep _ (by omega)
    · rcases h with (h | h) | h
      · repeat' rcases h with rfl | h
        all_goals exact hStep _ (by omega)
      · repeat' rcases h with rfl | h
        all_goals exact hStep _ (by omega)
      · subst h
        exact hStep _ (by omega)
  have hSumLe : ∀ (l : List (RAMInstr (r + 8))),
      (∀ x ∈ l, ramInstrBits x ≤ 80) → (l.map ramInstrBits).sum ≤ 80 * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
        intro hx
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hx x (by simp)
        have h2 := ih (fun y hy => hx y (by simp [hy]))
        omega
  have h1 := hSumLe _ hAll
  rw [hndlKindPrologue_length] at h1
  omega

private theorem zeroStepAtZero_relocBitsTight_loc (q : ℕ) (R : OracleRAMTransducer) :
    relocTransducer1BitsTight (zeroStepAtZero q R) = relocTransducer1BitsTight R := by
  cases q with
  | zero => rfl
  | succ _ => rfl

private theorem zeroStepAtZero_lens_loc (q : ℕ) (R : OracleRAMTransducer) :
    (zeroStepAtZero q R).initP.length = R.initP.length ∧
    (zeroStepAtZero q R).handleP.length = R.handleP.length ∧
    (zeroStepAtZero q R).finishP.length = R.finishP.length ∧
    (zeroStepAtZero q R).r = R.r := by
  cases q with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ _ => exact ⟨rfl, rfl, rfl, rfl⟩

/-- Static register count (`24 ≤ 256`), phase-length sum (`≤ 600,300`), and tight relocation
bit-size (`≤ 341,000,000`) for `hndlKindWrapTransducer`. -/
theorem hndlKindWrapTransducer_relocBitsTight_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hrc : res.rc = kindNatRC S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let R_wrap := hndlKindWrapTransducer S ℓ MP qep w n hWin b qStart qs hLaw hPtW res
    R_wrap.r ≤ 256 ∧
    relocTransducer1BitsTight R_wrap ≤ 341000000 ∧
    R_wrap.initP.length + R_wrap.handleP.length + R_wrap.finishP.length ≤ 600300 := by
  intro R_wrap
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs
    (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res
  let R_wrapBase := hndlKindWrapBaseTransducer S ℓ MP qep w n hWin b qStart qs hLaw hPtW res
  obtain ⟨hRelocBase, hLenBase, _, _, _, _, _, _⟩ :=
    haltedKindWideTransducer_relocBitsTight_le S ℓ MP qep w n hWin hLaw hPtW b qStart qs hW res hrc
  have hRelKindEq :
      relocTransducer1BitsTight (haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs
        (compTwoOpsInst ℓ Pt w hWin)
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res) =
      relocTransducer1BitsTight R_base :=
    zeroStepAtZero_relocBitsTight_loc qTot R_base
  have hLenKindEq := zeroStepAtZero_lens_loc qTot R_base
  have hRelWrapZ : relocTransducer1BitsTight R_wrap = relocTransducer1BitsTight R_wrapBase :=
    zeroStepAtZero_relocBitsTight_loc qTot R_wrapBase
  have hLenWrapZ := zeroStepAtZero_lens_loc qTot R_wrapBase
  have hWrapR : R_wrap.r = R_base.r + 8 := hLenWrapZ.2.2.2
  have hRelWrapEq : relocTransducer1BitsTight R_wrap =
      relocPhaseBitsTight (liftRegs8 R_base.initP) +
      relocPhaseBitsTight (hndlKindPrologue w ++ shiftLift8 44 R_base.handleP) +
      relocPhaseBitsTight (liftRegs8 R_base.finishP) :=
    hRelWrapZ
  have hLenWrap :
      R_wrap.initP.length + R_wrap.handleP.length + R_wrap.finishP.length =
      R_base.initP.length + (44 + R_base.handleP.length) + R_base.finishP.length := by
    have hRwEq : R_wrap = zeroStepAtZero qTot R_wrapBase := rfl
    rw [hRwEq, hLenWrapZ.1, hLenWrapZ.2.1, hLenWrapZ.2.2.1]
    change (liftRegs8 R_base.initP).length +
      (hndlKindPrologue (r := R_base.r) w ++ shiftLift8 44 R_base.handleP).length +
      (liftRegs8 R_base.finishP).length = _
    rw [shiftLift8_length, shiftLift8_length, List.length_append, hndlKindPrologue_length,
      shiftLift8_length]
  have hrBase : R_base.r = numRegs := rfl
  have hrLe248 : R_base.r ≤ 248 := by rw [hrBase]; decide
  have hRelI := liftRegs8_relocPhaseBitsTight_le hrLe248 R_base.initP
  have hRelF := liftRegs8_relocPhaseBitsTight_le hrLe248 R_base.finishP
  have hRelH := prepend_shiftLift8_relocPhaseBitsTight_le hrLe248
    (hndlKindPrologue (r := R_base.r) w) (by rw [hndlKindPrologue_length]; decide) R_base.handleP
  rw [hndlKindPrologue_length, hndlKindPrologue_querySites, hndlKindPrologue_haltSites] at hRelH
  have hProlSum := hndlKindPrologue_instrBits_le (r := R_base.r) hrLe248 hWin.2
  have hLenBase' : R_base.initP.length + R_base.handleP.length + R_base.finishP.length ≤ 600203 := by
    have hEqL :
        (haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res).initP.length +
        (haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res).handleP.length +
        (haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
          (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res).finishP.length =
        R_base.initP.length + R_base.handleP.length + R_base.finishP.length := by
      rw [show haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
        (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res =
        zeroStepAtZero qTot R_base from rfl, hLenKindEq.1, hLenKindEq.2.1, hLenKindEq.2.2.1]
    rw [← hEqL]; exact hLenBase
  refine ⟨by rw [hWrapR, hrBase]; decide, ?_, by omega⟩
  rw [hRelKindEq] at hRelocBase
  unfold relocTransducer1BitsTight at hRelocBase
  rw [hRelWrapEq]
  omega

end TransducerDef

/-! ## §2. `WireQDom` No-`.revealDhSecrets` & `RAMPhaseCanonQueriesWhere` on `R_base` -/

section NoRevDhCanon

/-- Query predicate on `compKindIface` forbidding `.revealDhSecrets` on the `.keyInd` tag. -/
@[expose] def Q_noRevDh (S : Setup) (ℓ w : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) :
    ∀ g : (compKindIface S ℓ Pt MP w hw).Tag,
      ((compKindIface S ℓ Pt MP w hw).dom g).denote → Prop
  | .inl (.inr (.inr .keyInd)), x => keyIndQdec (S := S) (ℓ := ℓ) (Pt := Pt) x ≠ .revealDhSecrets
  | _, _ => True

private def wtKiTag (S : Setup) (ℓ w : ℕ) {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) : (compKindIface S ℓ Pt MP w hw).Tag → ℕ
  | .inl (.inr (.inr .keyInd)) => 1
  | _ => 0

private theorem wireQDom_of_guardedQueriesWithin_zero {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {A : AnsPred I} {wt : I.Tag → ℕ}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (hQ : ∀ g x, wt g = 0 → Q g x) {α : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    (h : GuardedQueriesWithin I A (fun _ _ => True) wt 0 oa) :
    WireQDom I A Q oa := by
  classical
  induction oa using OracleComp.inductionOn with
  | pure _ => exact trivial
  | query_bind t mx ih =>
      unfold GuardedQueriesWithin at h
      rcases t with u | ⟨g, x⟩
      · simp only [WireQDom, construct_query_bind]
        intro v
        rw [Computational.Proofs.WordRAM.Compile.CompileSim.run_simulateQ_ansGuard_inl] at h
        have hv : WireQueriesWithin I (fun _ _ => True) wt
            (simulateQ (ansGuard I A) (mx v)).run 0 := h v
        exact ih v hv
      · simp only [WireQDom, construct_query_bind]
        rw [Computational.Proofs.WordRAM.Compile.CompileSim.run_simulateQ_ansGuard_inr] at h
        simp only [WireQueriesWithin, construct_query_bind] at h
        have hwt0 : wt g = 0 := Nat.eq_zero_of_le_zero h.1
        refine ⟨hQ g x hwt0, fun a ha => ih a ?_⟩
        have h2 := h.2.2 a
        simp only [ha, ↓reduceIte, hwt0, Nat.sub_zero] at h2
        exact h2

private theorem queries_renameM_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Γ' : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Γ' u) (cm : Comp O I Γ t),
      (cm.renameM ξ).queries wt ws = cm.queries wt ws
  | _, _, _, _, .ret _ => rfl
  | _, _, _, ξ, .bind c k => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws ξ c,
        queries_renameM_loc wt ws (liftRen ξ) k]
  | _, _, _, ξ, .ite _ c d => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws ξ c,
        queries_renameM_loc wt ws ξ d]
  | _, _, _, ξ, .caseOpt _ n s => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws ξ n,
        queries_renameM_loc wt ws (liftRen ξ) s]
  | _, _, _, ξ, .caseSum _ l r => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws (liftRen ξ) l,
        queries_renameM_loc wt ws (liftRen ξ) r]
  | _, _, _, _, .sample _ _ => rfl
  | _, _, _, _, .query _ _ => rfl
  | _, _, _, ξ, .iter _ _ b => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws (liftRen ξ) b]
  | _, _, _, ξ, .findM _ _ p => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws (liftRen ξ) p]
  | _, _, _, ξ, .anyM _ _ p => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws (liftRen ξ) p]
  | _, _, _, ξ, .mapM _ _ f => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws (liftRen ξ) f]
  | _, _, _, ξ, .consumeFirstM _ _ p _ => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws (liftRen ξ) p]
  | _, _, _, ξ, .foldM _ _ _ f => by
      simp only [Comp.renameM, Comp.queries, queries_renameM_loc wt ws (liftRen (liftRen ξ)) f]

private theorem queries_guardQ_zero {S₀ : Sig} {O : Ops S₀} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'} {I' : Iface S₀ T₀}
    (tbl : OpQTbl O T')
    (wt : I'.Tag → ℕ) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (c : Comp O I' Γ t)
    (hc : c.queries wt (fun _ => 0) = 0) :
    (guardQ tbl e c).queries wt (fun _ => 0) = 0 := by
  unfold guardQ; split_ifs <;> [rfl; exact hc]

private theorem queries_liftE_zero_of_inl_zero {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T)
    (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (wt : (withOpQ I E tbl stbl).Tag → ℕ) (hInl : ∀ o, wt (.inl o) = 0) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t),
      (liftE I E tbl stbl e).queries wt (fun _ => 0) = 0
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries, Comp.wk1, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl b])
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a])
  | _, _, .ite c a b =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries, Comp.wk1, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl c,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl b]; rfl)
  | _, _, .caseOpt e n s =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries, Comp.wk1, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl n,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl s]; rfl)
  | _, _, .caseSum e l r =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl r]; rfl)
  | _, _, .letE e b =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl b])
  | _, _, .op o a => by
      dsimp only [liftE]
      split_ifs with h
      · simp only [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a,
          hInl ⟨o, h⟩]
      · exact queries_guardQ_zero tbl wt _ _ (by
          simp only [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl a])
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl p, Nat.mul_zero])
  | _, _, .foldrB _ l z f =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries, Comp.wk2, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl z,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl f, Nat.mul_zero])
  | _, _, .tset m i v =>
      queries_guardQ_zero tbl wt _ _ (by
        simp only [Comp.queries, Comp.wk1, Comp.wk2, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl m,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl i,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl v])

private theorem queries_liftC_zero_of_zero {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S₀ T)
    (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (wt : (withOpQ I E tbl stbl).Tag → ℕ)
    (hInl : ∀ o, wt (.inl o) = 0)
    (hStbl : ∀ s, wt (.inr (.inl s)) = 0) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t),
      cm.queries (fun _ => 1) (fun _ => 0) = 0 →
      (liftC I E tbl stbl cm).queries wt (fun _ => 0) = 0
  | _, _, .ret e, _ => queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e
  | _, _, .bind c k, hq => by
      simp only [Comp.queries] at hq
      simp only [liftC, Comp.queries,
        queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl c (by omega),
        queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl k (by omega)]
  | _, _, .ite b c d, hq => by
      simp only [Comp.queries] at hq
      have hc : c.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
      have hd : d.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
      dsimp only [liftC]; split_ifs
      · simp only [Comp.queries,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl c hc,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl d hd]; rfl
      · simp only [Comp.queries, Comp.wk1, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl b,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl c hc,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl d hd]; rfl
  | _, _, .caseOpt e n s, hq => by
      simp only [Comp.queries] at hq
      have hn : n.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
      have hs : s.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
      dsimp only [liftC]; split_ifs
      · simp only [Comp.queries,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl n hn,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl s hs]; rfl
      · simp only [Comp.queries, Comp.wk1, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl n hn,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl s hs]; rfl
  | _, _, .caseSum e l r, hq => by
      simp only [Comp.queries] at hq
      have hl : l.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
      have hr : r.queries (fun _ => 1) (fun _ => 0) = 0 := by omega
      dsimp only [liftC]; split_ifs
      · simp only [Comp.queries,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl l hl,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl r hr]; rfl
      · simp only [Comp.queries, queries_renameM_loc,
          queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl l hl,
          queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl r hr]; rfl
  | _, _, .sample s e, _ => by
      dsimp only [liftC]
      by_cases h1 : (stbl s).isSome = true
      · simp only [h1, ↓reduceDIte]
        cases h2 : qFree tbl e <;>
          simp [Comp.queries, hStbl, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e]
      · simp only [h1]
        cases h2 : qFree tbl e <;>
          simp [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e]
  | _, _, .query _ _, hq => by simp [Comp.queries] at hq
  | _, _, .iter n e b, hq => by
      simp only [Comp.queries] at hq
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · dsimp only [liftC]; split_ifs
        · simp [Comp.queries]
        · simp [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e]
      · have hb : b.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (Nat.mul_eq_zero.mp hq).resolve_left (Nat.ne_of_gt hn)
        dsimp only [liftC]; split_ifs
        · simp [Comp.queries, queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl b hb]
        · simp [Comp.queries,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl e,
            queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl b hb]
  | _, _, .findM K l p, hq | _, _, .anyM K l p, hq | _, _, .mapM K l p, hq => by
      simp only [Comp.queries] at hq
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · dsimp only [liftC]; split_ifs
        · simp [Comp.queries]
        · simp [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l]
      · have hp : p.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (Nat.mul_eq_zero.mp hq).resolve_left (Nat.ne_of_gt hK)
        dsimp only [liftC]; split_ifs
        · simp [Comp.queries, queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl p hp]
        · simp [Comp.queries,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
            queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl p hp]
  | _, _, .consumeFirstM K l p mk, hq => by
      simp only [Comp.queries] at hq
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · dsimp only [liftC]; split_ifs
        · simp [Comp.queries]
        · simp [Comp.queries, queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l]
      · have hp : p.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (Nat.mul_eq_zero.mp hq).resolve_left (Nat.ne_of_gt hK)
        dsimp only [liftC]; split_ifs
        · simp [Comp.queries, queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl p hp]
        · simp [Comp.queries,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl mk,
            queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl p hp]
  | _, _, .foldM K l z f, hq => by
      simp only [Comp.queries] at hq
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · dsimp only [liftC]; split_ifs
        · simp [Comp.queries]
        · simp [Comp.queries, Comp.wk1,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl z]
      · have hf : f.queries (fun _ => 1) (fun _ => 0) = 0 :=
          (Nat.mul_eq_zero.mp hq).resolve_left (Nat.ne_of_gt hK)
        dsimp only [liftC]; split_ifs
        · simp [Comp.queries, queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl f hf]
        · simp [Comp.queries, Comp.wk1,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl l,
            queries_liftE_zero_of_inl_zero I E tbl stbl wt hInl z,
            queries_liftC_zero_of_zero I E tbl stbl wt hInl hStbl f hf]

private theorem wireQDom_lowerKindE_noRevDh {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t) (ρ : Env Γ) :
    WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindE S ℓ MP w hw e) ρ) := by
  have hq0 : (lowerKindE S ℓ MP w hw e).queries (wtKiTag S ℓ w MP hw) (fun _ => 0) = 0 := by
    unfold lowerKindE pureifyComp
    rw [compUnInl_queries, compUnInl_queries]
    exact (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_queries
      (wtKiTag S ℓ w MP hw) (fun _ => 0) _).trans
      (queries_liftE_zero_of_inl_zero _ _ _ _ _ (fun _ => rfl) e)
  have hg := wireEval_queriesWithin A (fun _ _ => True) (wtKiTag S ℓ w MP hw) (fun _ => 0)
    (lowerKindE S ℓ MP w hw e) ρ (compQFit_true A _ ρ)
  rw [hq0] at hg
  exact wireQDom_of_guardedQueriesWithin_zero (fun g x hwt => by
    rcases g with (o | (s | ⟨⟩)) | r
    · trivial
    · trivial
    · cases hwt
    · trivial) hg

private theorem wireQDom_lowerKindC_of_zero_queries {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t)
    (hq : c.queries (fun _ => 1) (fun _ => 0) = 0) (ρ : Env Γ) :
    WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw c) ρ) := by
  have hq0 : (lowerKindC S ℓ MP w hw c).queries (wtKiTag S ℓ w MP hw) (fun _ => 0) = 0 := by
    unfold lowerKindC pureifyComp
    rw [compUnInl_queries, compUnInl_queries]
    refine (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_queries
      (wtKiTag S ℓ w MP hw) (fun _ => 0) _).trans ?_
    refine queries_liftC_zero_of_zero _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) _ ?_
    exact (queries_reSampC (f := atomicSampFn ℓ Pt w hw) (fun _ => 1) (fun _ => 0) c).trans hq
  have hg := wireEval_queriesWithin A (fun _ _ => True) (wtKiTag S ℓ w MP hw) (fun _ => 0)
    (lowerKindC S ℓ MP w hw c) ρ (compQFit_true A _ ρ)
  rw [hq0] at hg
  exact wireQDom_of_guardedQueriesWithin_zero (fun g x hwt => by
    rcases g with (o | (s | ⟨⟩)) | r
    · trivial
    · trivial
    · cases hwt
    · trivial) hg

private theorem kindRedHalted_clamped_init_eq_loc {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (C : CryptoGames.LibsignalSession.Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (qep : ℕ) (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    {TrackInv : ℕ →
      Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack C.F
        CryptoVerification.E2E.Bytes → Prop}
    (smStep : Computational.Proofs.E2E.Dsl.KindRedHaltedInst.HaltedLocalSmKindStepInst
      S ℓ Pt P C K decT encT TrackInv)
    (b_on : QueryBudget) (qStart qInst : ℕ) :
    (Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted
      (Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped smStep b_on)
      b_on qStart qInst qep).init =
      .bind (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC
        (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT))
        (.ret (.pair .unit (.pair (.var .zero) .nil))) := rfl

private theorem kindRedHalted_clamped_finish_eq_loc {Pt : Type}
    (S : Setup) (ℓ : ℕ) (P : SignalPqxdh.Primitives)
    (C : CryptoGames.LibsignalSession.Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (qep : ℕ) (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt)
    (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    {TrackInv : ℕ →
      Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.KemFailSessionTrack C.F
        CryptoVerification.E2E.Bytes → Prop}
    (smStep : Computational.Proofs.E2E.Dsl.KindRedHaltedInst.HaltedLocalSmKindStepInst
      S ℓ Pt P C K decT encT TrackInv)
    (b_on : QueryBudget) (qStart qInst : ℕ) :
    (Computational.Proofs.E2E.Dsl.KindRedHalted.kindRedHalted
      (Computational.Proofs.E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped smStep b_on)
      b_on qStart qInst qep).finish =
      .ret (finishKindClampedE (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) b_on qStart
        (Γ := [.prod (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt)
          (.list (sessHTy ℓ Pt)), .bool]) (.fst .v0) .v1) := rfl

/-- Inductive wrapper around `CompOps` so `elabAppArgs` never calls `whnf` on `CompOps P Rk.finish`. -/
private structure CompOpsW {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (P : O.Op → Prop) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) : Prop where
  run : CompOps P cm

private theorem compOpsW_of_and3 {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {P : O.Op → Prop} {A B : Prop} {Γ : List (Ty S₀)} {t : Ty S₀}
    {cm : Comp O I Γ t} (h : A ∧ B ∧ CompOps P cm) : CompOpsW P cm :=
  ⟨h.2.2⟩

/-- Inductive wrapper around `QueriesIn (fun _ => False)` so `elabAppArgs` never calls `whnf`
on `Rk.finish` / `Rk.init`. -/
private structure NoQueriesW {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) : Prop where
  run : QueriesIn (fun _ => False) cm

/-- Inductive wrapper around `WireQDom` so `elabAppArgs` never calls `whnf` on `wireEval Rk.handle`. -/
private structure WireQDomW {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    (I : Iface S₀ T) (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S₀)} {t : Ty S₀} (cm : Comp O I Γ t) (ρ : Env Γ) : Prop where
  run : WireQDom I A Q (wireEval cm ρ)

private theorem noQueriesW_of_lowerKindC_ret_noOps_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (_root_.ReductionDsl.atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) Γ t}
    {c₀ : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t}
    (hc : c = lowerKindC S ℓ MP w hw c₀)
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t}
    (horig : c₀ = .ret e) (h0 : ExprOps (fun _ => False) e) :
    NoQueriesW c := by
  have hpure : ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsPureE2EOp e :=
    Computational.Proofs.WordRAM.Compile.CompCompileOpsOn.ExprOps.mono (fun _ hf => hf.elim) e h0
  have heq : c = .ret (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr
      e hpure) := by
    rw [hc, horig, lowerKindC_ret, lowerKindE_pure S ℓ MP w hw e hpure]
  exact ⟨heq ▸ trivial⟩

private theorem queriesIn_lowerKindC_init_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {c : Comp (_root_.ReductionDsl.atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) [.unit]
      (.prod .unit (.prod (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt)
        (.list (sessHTy ℓ Pt))))}
    {c₀ : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) [.unit]
      (.prod .unit (.prod (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt)
        (.list (sessHTy ℓ Pt))))}
    (hc : c = lowerKindC S ℓ MP w hw c₀)
    (horig : c₀ = .bind (Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC
      (S := S) (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT))
      (.ret (.pair .unit (.pair (.var .zero) .nil)))) :
    NoQueriesW c := by
  refine ⟨?_⟩
  rw [hc, horig, lowerKindC_bind, lowerKindC_ret,
    Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.initKindC, lowerKindC_bind,
    lowerKindC_sample_pure S ℓ MP w hw _ .unit (by simp [ExprOps]), lowerKindC_ret,
    lowerKindE_pure S ℓ MP w hw _ (by simp [ExprOps,
      Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.emptyDrvStateAtomicE]),
    lowerKindE_pure S ℓ MP w hw _ (by simp [ExprOps])]
  exact ⟨⟨trivial, trivial⟩, trivial⟩

private theorem rk_init_noQueriesW_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    NoQueriesW (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).init :=
  queriesIn_lowerKindC_init_loc S ℓ MP w (hwPos hWin)
    (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).1
    (by
      dsimp only [redsHalted]
      exact kindRedHalted_clamped_init_eq_loc S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT _
        (onlineClampedBudget b) qStart qInst)

private theorem rk_finish_noQueriesW_loc {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    NoQueriesW (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).finish :=
  noQueriesW_of_lowerKindC_ret_noOps_loc S ℓ MP w (hwPos hWin)
    (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).2.2
    (by
      dsimp only [redsHalted]
      exact kindRedHalted_clamped_finish_eq_loc S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT _
        (onlineClampedBudget b) qStart qInst)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi.finishKindClampedE_noOps
      (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) S (onlineClampedBudget b) qStart)

private theorem env_get_zero_loc {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

private theorem env_get_succ_loc {S₀ : Sig} {Γ : List (Ty S₀)} {a t : Ty S₀}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem expr_eval_v0_loc {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (x : t.denote) (ρ : Env Γ) :
    (Expr.var Var.zero : Expr O (t :: Γ) t).eval (Env.cons x ρ) = x := rfl

private theorem wireEval_bind_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀} (c : Comp O I Γ a)
    (k : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.bind c k) ρ = wireEval c ρ >>= fun x => wireEval k (.cons x ρ) := rfl

private theorem wireEval_caseOpt_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b : Ty S₀} (e : Expr O Γ (.opt a))
    (n : Comp O I Γ b) (s : Comp O I (a :: Γ) b) (ρ : Env Γ) :
    wireEval (.caseOpt e n s) ρ =
      match e.eval ρ with
      | none => wireEval n ρ
      | some x => wireEval s (.cons x ρ) := rfl

private theorem exprOps_isPureE2EOp_of_qFree {ℓ : ℕ} {Pt : Type} {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t),
      qFree (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt W MP) e = true →
      ExprOps Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.IsPureE2EOp e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; exact True.intro
  | op o a iha =>
      intro h
      rcases o with (opPure | (_ | _)) | ((⟨⟩ | ⟨⟩) | o | (o | o))
      · dsimp only [qFree, Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl,
          Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRawTbl, Option.isSome,
          Bool.not_false, Bool.true_and] at h
        exact ⟨trivial, iha h⟩
      all_goals
        dsimp only [qFree, Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl,
          Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eRawTbl, Option.isSome,
          Bool.not_true, Bool.false_and] at h
        exact nomatch h
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha =>
      intro h; exact iha h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | and _ _ iha ihb | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro h; dsimp only [qFree] at h; rw [Bool.and_eq_true] at h
      exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h; dsimp only [qFree] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact ⟨iha h.1.1, ihb h.1.2, ihc h.2⟩

private theorem wireEval_wk1_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀} (c : Comp O I Γ t)
    (x : a.denote) (ρ : Env Γ) :
    wireEval (Comp.wk1 c) (.cons x ρ) = wireEval c ρ :=
  wireEval_renameM_eq (fun ⦃_⦄ v => .succ v) c (fun _ _ => rfl)

private theorem wireEval_lift1_wk1_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀} (c : Comp O I (a :: Γ) t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons x (.cons y ρ)) =
      wireEval c (.cons x ρ) :=
  wireEval_renameM_eq (liftRen (fun ⦃_⦄ v => .succ v)) c (fun _ v => by cases v <;> rfl)

private theorem wireEval_ite_loc {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {b : Ty S₀} (e : Expr O Γ .bool)
    (t f : Comp O I Γ b) (ρ : Env Γ) :
    wireEval (.ite e t f) ρ = if e.eval ρ then wireEval t ρ else wireEval f ρ := rfl

private theorem mkAtomicTestSessionE_pure {ℓ : ℕ} {Pt : Type} {S : Setup}
    {O : Ops (atomicSig ℓ Pt)} {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    {sidE : Expr O Γ (_root_.ReductionDsl.sidT (ℓ := ℓ) (Pt := Pt) S)}
    (h : ExprOps P sidE) : ExprOps P (mkAtomicTestSessionE sidE) := h

private theorem mkAtomicRevealSpkSkE_pure {ℓ : ℕ} {Pt : Type} {S : Setup}
    {O : Ops (atomicSig ℓ Pt)} {P : O.Op → Prop} {Γ : List (Ty (atomicSig ℓ Pt))}
    {ujE : Expr O Γ (.prod (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_id)
      (_root_.ReductionDsl.FinT (ℓ := ℓ) (Pt := Pt) S.N_recv))}
    (h : ExprOps P ujE) : ExprOps P (mkAtomicRevealSpkSkE ujE) := h

private theorem wireQDom_lowerKindC_ite {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (t f : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ b)
    (ρ : Env Γ)
    (ht : WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw t) ρ))
    (hf : WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw f) ρ)) :
    WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw (.ite e t f)) ρ) := by
  cases hqf : qFree (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
      (keyIndSpec S) MP) e
  · rw [lowerKindC_ite_nq S ℓ MP w hw _ _ _ hqf, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨wireQDom_lowerKindE_noRevDh S ℓ MP w hw A _ _, fun bVal _ => ?_⟩
    rw [wireEval_ite_loc, expr_eval_v0_loc]
    cases bVal with
    | true => simp only [↓reduceIte]; rw [wireEval_wk1_loc]; exact ht
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [wireEval_wk1_loc]; exact hf
  · have hPure := exprOps_isPureE2EOp_of_qFree (keyIndSpec S) MP e hqf
    rw [lowerKindC_ite_pure S ℓ MP w hw _ _ _ hPure, wireEval_ite_loc]
    split_ifs
    · exact ht
    · exact hf

private theorem wireQDom_lowerKindC_caseOpt {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (A : AnsPred (compKindIface S ℓ Pt MP w hw))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt a))
    (n : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ b)
    (s : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (a :: Γ) b)
    (ρ : Env Γ)
    (hn : WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw n) ρ))
    (hs : ∀ x, WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw s) (.cons x ρ))) :
    WireQDom (compKindIface S ℓ Pt MP w hw) A (Q_noRevDh S ℓ w MP hw)
      (wireEval (lowerKindC S ℓ MP w hw (.caseOpt e n s)) ρ) := by
  cases hqf : qFree (Computational.Proofs.ReductionDsl.OpQueryE2EBij.modelRawTbl ℓ Pt
      (keyIndSpec S) MP) e
  · rw [lowerKindC_caseOpt_nq S ℓ MP w hw _ _ _ hqf, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨wireQDom_lowerKindE_noRevDh S ℓ MP w hw A _ _, fun optVal _ => ?_⟩
    rw [wireEval_caseOpt_loc, expr_eval_v0_loc]
    cases optVal with
    | none => dsimp only; rw [wireEval_wk1_loc]; exact hn
    | some x => dsimp only; rw [wireEval_lift1_wk1_loc]; exact hs x
  · have hPure := exprOps_isPureE2EOp_of_qFree (keyIndSpec S) MP e hqf
    rw [lowerKindC_caseOpt_pure S ℓ MP w hw _ _ _ hPure, wireEval_caseOpt_loc]
    cases (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr
        e hPure).eval ρ with
    | none => exact hn
    | some x => exact hs x

private theorem wireQDom_rk_handle_noRevDh {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ)
    (A : AnsPred (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (s : (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).σ.denote)
    (gq : (BhG S ℓ).Domain) (hne : gq ≠ .inl (.inl .revealDhSecrets)) :
    WireQDomW (compKindIface S ℓ Pt MP w (hwPos hWin)) A (Q_noRevDh S ℓ w MP (hwPos hWin))
      (haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst).handle
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)) := by
  refine ⟨?_⟩
  let J := compKindIface S ℓ Pt MP w (hwPos hWin)
  let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let hw0 := hwPos hWin
  let b0 := onlineClampedBudget b
  have hH := (haltedPureKindRedSat_phases_eq_lowerKindC S ℓ MP qep w hWin b qStart qDR qInst).2.1
  have hH' : ∃ (SessH : Type) (subs : HaltedKindSubprograms S (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K
      MP.sp.decT MP.sp.encT SessH),
      (drvKindHaltedTy subs = Rk.σ) ∧
      ∀ (s' : (drvKindHaltedTy subs).denote),
        HEq s' s →
        WireQDom J A (Q_noRevDh S ℓ w MP hw0)
          (wireEval (lowerKindC S ℓ MP w hw0 (kindHandleHalted subs b0 qStart qInst qep))
            (.cons s' (.cons (Cd.qenc gq) .nil))) →
        WireQDom J A (Q_noRevDh S ℓ w MP hw0)
          (wireEval Rk.handle (.cons s (.cons (Cd.qenc gq) .nil))) := by
    refine ⟨_, _, rfl, fun s' hs hW' => ?_⟩
    cases eq_of_heq hs
    rw [hH]
    exact hW'
  obtain ⟨SessH, subs, hTyEq, hClose⟩ := hH'
  refine hClose (cast (congrArg Ty.denote hTyEq.symm) s) (cast_heq _ _) ?_
  set s0 := cast (congrArg Ty.denote hTyEq.symm) s
  dsimp only [kindHandleHalted]
  rw [lowerKindC_caseSum_pure S ℓ MP w hw0 .v1 _ _ (by dsimp only [Expr.v1]; exact True.intro)]
  dsimp only [wireEval]
  rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr_eval]
  dsimp only [Expr.eval, Expr.v1, Cd, e2eTargetGameCodecSat,
    Computational.Proofs.E2E.Dsl.M4ReductionsIface.e2eTargetGameCodec]
  rw [env_get_succ_loc, env_get_zero_loc]
  rcases gq with (kq | cq) | ⟨i, sq⟩
  · have hkqNe : kq ≠ .revealDhSecrets := fun h => hne (by subst h; rfl)
    dsimp only
    rw [lowerKindC_caseSum_pure S ℓ MP w hw0 .v0 _ _ (by dsimp only [Expr.v0]; exact True.intro)]
    dsimp only [wireEval]
    rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr_eval]
    dsimp only [Expr.eval, Expr.v0]
    rw [env_get_zero_loc]
    dsimp only
    refine wireQDom_lowerKindC_ite S ℓ MP w hw0 A _ _ _ _ ?_ ?_
    · rw [lowerKindC_bind, lowerKindC_ret, wireEval_bind_loc, wireQDom_bind_iff]
      refine ⟨?_, fun _ _ => wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _⟩
      rw [lowerKindC_query_pure S ℓ MP w hw0 _ (.var .zero) (by trivial)]
      refine ⟨?_, fun _ _ => trivial⟩
      change keyIndQdec ((Expr.var Var.zero).eval _) ≠ .revealDhSecrets
      rw [expr_eval_v0_loc, keyIndQdec_keyIndQenc]
      exact hkqNe
    · rw [lowerKindC_ret]; exact wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _
  · rcases cq with ⟨sid⟩
    dsimp only
    rw [lowerKindC_caseSum_pure S ℓ MP w hw0 .v0 _ _ (by dsimp only [Expr.v0]; exact True.intro)]
    dsimp only [wireEval]
    rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr_eval]
    dsimp only [Expr.eval, Expr.v0]
    rw [env_get_zero_loc]
    dsimp only
    rw [lowerKindC_bind, lowerKindC_ret, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨?_, fun _ _ => wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _⟩
    dsimp only [kindStartStepHaltedC]
    rw [lowerKindC_bind, lowerKindC_ret, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _, fun ps _ => ?_⟩
    refine wireQDom_lowerKindC_caseOpt S ℓ MP w hw0 A _ _ _ _ ?_ fun uj => ?_
    · rw [lowerKindC_ret]; exact wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _
    · rw [lowerKindC_bind, wireEval_bind_loc, wireQDom_bind_iff]
      refine ⟨?_, fun r1 _ => ?_⟩
      · rw [lowerKindC_query_pure S ℓ MP w hw0 _ _ (mkAtomicTestSessionE_pure (by trivial))]
        refine ⟨?_, fun _ _ => trivial⟩
        change keyIndQdec ((Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr
            (mkAtomicTestSessionE (.snd .v1)) _).eval _) ≠ .revealDhSecrets
        rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr_eval,
          eval_mkAtomicTestSessionE, keyIndQdec_keyIndQenc]
        intro h; cases h
      · refine wireQDom_lowerKindC_ite S ℓ MP w hw0 A _ _ _ _ ?_ ?_
        · rw [lowerKindC_bind, wireEval_bind_loc, wireQDom_bind_iff]
          refine ⟨?_, fun r2 _ => ?_⟩
          · rw [lowerKindC_query_pure S ℓ MP w hw0 _ _ (mkAtomicRevealSpkSkE_pure (by trivial))]
            refine ⟨?_, fun _ _ => trivial⟩
            change keyIndQdec ((Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr
                (mkAtomicRevealSpkSkE .v1) _).eval _) ≠ .revealDhSecrets
            rw [Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase.pureifyExpr_eval,
              eval_mkAtomicRevealSpkSkE, keyIndQdec_keyIndQenc]
            intro h; cases h
          · rw [lowerKindC_bind, wireEval_bind_loc, wireQDom_bind_iff]
            refine ⟨wireQDom_lowerKindC_of_zero_queries S ℓ MP w hw0 A _ rfl _,
              fun bv _ => wireQDom_lowerKindC_of_zero_queries S ℓ MP w hw0 A _
                (subs.finishStartSpkHaltedC_queries b0 qStart _ _ _ _ _ _ (fun _ => 1)) _⟩
        · rw [lowerKindC_ret]; exact wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _
  · dsimp only
    rw [lowerKindC_bind, lowerKindC_ret, wireEval_bind_loc, wireQDom_bind_iff]
    refine ⟨?_, fun _ _ => wireQDom_lowerKindE_noRevDh S ℓ MP w hw0 A _ _⟩
    exact wireQDom_lowerKindC_of_zero_queries S ℓ MP w hw0 A _
      (subs.haltedStepLocalSmC_queries b0 qStart qInst qep _ _ _ (fun _ => 1)) _

theorem compKindExactBuf_noRevDh_imp_ne {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    {rawLen : ℕ} {bs : List Bool}
    (h : compKindExactBuf S MP hw (Q_noRevDh S ℓ w MP hw) rawLen bs) :
    ∃ q : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
      bs = BitCodec.encode q ∧ q ≠ .inr .revealDhSecrets := by
  obtain ⟨g, x, hAct, hQ, -, hbs⟩ := h
  refine ⟨(compKindBij S ℓ Pt MP w hw).toQ g x, hbs, ?_⟩
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | r
  · dsimp only [compKindBij, Computational.Proofs.ReductionDsl.OpQueryE2EBij.e2eWireBij,
      Computational.Proofs.ReductionDsl.OpQuery.WireBij.lift]
    intro hEq; cases hEq
  · exact hAct.elim
  · dsimp only [Q_noRevDh] at hQ
    intro hEq
    change (Sum.inr (keyIndQdec x) : (MPrimGA ℓ Pt + keyIndSpec S).Domain) =
      Sum.inr .revealDhSecrets at hEq
    exact hQ (Sum.inr.inj hEq)
  · exact hAct.elim

theorem compKindExactBuf_noRevDh_imp_kindQBufOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    {rawLen : ℕ} {bs : List Bool}
    (h : compKindExactBuf S MP hw (Q_noRevDh S ℓ w MP hw) rawLen bs) :
    match bs with
    | false :: _ => True
    | _ => ∃ kq : KeyIndQuery S, bs = true :: BitCodec.encode kq := by
  have hki := Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon.compKindExactBuf_imp_keyInd h
  cases bs with
  | nil => obtain ⟨kq, _, hk⟩ := hki; exact ⟨kq, hk⟩
  | cons b0 tail =>
    cases b0 with
    | false => trivial
    | true => obtain ⟨kq, _, hk⟩ := hki; exact ⟨kq, hk⟩

private theorem rBase_noRevDh_canon_init_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    (sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hE_ok : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun o => (_root_.ReductionDsl.atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E)
    (hsc_ok : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := _root_.ReductionDsl.atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 sc)
    (ansClassic : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (hCanonQ : Computational.Proofs.WordRAM.Compile.CanonQueries.QueryCodeCanonOn
      (O := _root_.ReductionDsl.atomicPureOps ℓ Pt)
      (ShortAnsAt (wireSpec (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
        (ansClassic ∘ (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ))
      (fun _ _ => False)
      (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin) (fun _ _ => False))
      w (@sEnc _ _) A 35 e2eActiveTag qc)
    (Rk : CostedReduction (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (pcInit : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode)
    (XI : Env [.unit] → ℕ)
    (hXB : Computational.Proofs.WordRAM.Compile.CompCompile.CompXB A E
      (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) Rk.init XI)
    (hXLe : XI (.cons () .nil) ≤ pcInit.xMax)
    (hOps : CompOps (fun o => (_root_.ReductionDsl.atomicPureOps ℓ Pt).opSize o ≤
      Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap) Rk.init)
    (hU : QueriesIn e2eActiveTag Rk.init)
    (hQFalse : NoQueriesW Rk.init)
    (reqI : compReq E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) Rk.init ≤
      pcInit.room)
    (tFuel : ℕ) (bs : List Bool)
    (hFits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW w (@sEnc _ _) A Rk.init (.cons () .nil))
    {β : Type} {m : (Ty.prod .unit Rk.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : Computational.Proofs.WordRAM.Compile.CompileRed.DesSerOK
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) w RAMMacros.none (@sEnc _ _) pcInit
      (compilePhase w E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) pcInit Rk.init)
      (compLen E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) Rk.init)
      (35 * Rk.init.cost + pcInit.xMax) (RAMSnapshot.empty numRegs) bs (.prod .unit Rk.σ)
      (.cons () .nil : Env [.unit]) m Rel) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (fun _ _ => False)
      (compilePhase w E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) pcInit Rk.init)
      tFuel ansClassic (RAMSnapshot.empty numRegs) bs := by
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hGenI := concreteCompileComp_canonAtL_on
    (P := ShortAnsAt _ (ansClassic ∘ (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ))
    (Q := fun _ _ => False)
    (qBufOK := compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin) (fun _ _ => False))
    E sc qc hE_ok hsc_ok hCanonQ (by decide) hwB hXB hOps hU
  have hCanI := ramPhaseCanonQueriesWhere_of_desSerOK_wireIso
    (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) ansClassic w (@sEnc _ _)
    A (fun _ _ => False)
    (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin) (fun _ _ => False))
    pcInit Rk.init hGenI reqI (35 * Rk.init.cost + pcInit.xMax) tFuel
    (RAMSnapshot.empty numRegs) bs (.cons () .nil : Env [.unit])
    (Nat.add_le_add (Nat.mul_le_mul_left 35
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.compCostAtL_le_cost Rk.init _)) hXLe)
    m Rel hFits
    (wireQDom_of_queriesIn (A := A) (U := fun _ => False)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.init (.cons () .nil) hQFalse.run)
    hds
  exact Computational.Proofs.WordRAM.Compile.CanonQueries.ramPhaseCanonQueriesWhere_mono
    (MPrimGA ℓ Pt + keyIndSpec S)
    (fun _ _ hbuf => by obtain ⟨_, _, _, hf, _, _⟩ := hbuf; exact hf) hCanI

private theorem rBase_noRevDh_canon_handle_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    (sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hE_ok : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun o => (_root_.ReductionDsl.atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E)
    (hsc_ok : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := _root_.ReductionDsl.atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 sc)
    (ansClassic : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (hCanonQ : Computational.Proofs.WordRAM.Compile.CanonQueries.QueryCodeCanonOn
      (O := _root_.ReductionDsl.atomicPureOps ℓ Pt)
      (ShortAnsAt (wireSpec (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
        (ansClassic ∘ (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ))
      (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin))
      (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin)
        (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin)))
      w (@sEnc _ _) A 35 e2eActiveTag qc)
    (Rk : CostedReduction (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (pcStep : Computational.Proofs.WordRAM.Compile.CompileRed.PhaseCode)
    (XS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] → ℕ)
    (hXB : Computational.Proofs.WordRAM.Compile.CompCompile.CompXB A E
      (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) Rk.handle XS)
    (hOps : CompOps (fun o => (_root_.ReductionDsl.atomicPureOps ℓ Pt).opSize o ≤
      Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap) Rk.handle)
    (hU : QueriesIn e2eActiveTag Rk.handle)
    (reqS : compReq E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) Rk.handle ≤
      pcStep.room)
    (tFuel : ℕ) (snap : RAMSnapshot numRegs) (bs : List Bool)
    (ρS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q])
    (hFits : Computational.Proofs.WordRAM.Compile.Spec.compFitsW w (@sEnc _ _) A Rk.handle ρS)
    (hQDom : WireQDomW (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) A
      (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin)) Rk.handle ρS)
    {β : Type} {m : (Ty.prod (e2eTargetGameCodecSat S ℓ Pt w).R Rk.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : Computational.Proofs.WordRAM.Compile.CompileSim.DesSerOKG
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) w RAMMacros.none (@sEnc _ _) A pcStep
      (compilePhase w E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) pcStep Rk.handle)
      (compLen E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) Rk.handle)
      (35 * Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.compCostAtL Rk.handle ρS + XS ρS)
      snap bs Rk.handle ρS m Rel) :
    RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w
      (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin)
        (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin)))
      (compilePhase w E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) pcStep Rk.handle)
      tFuel ansClassic snap bs := by
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hGenS := concreteCompileComp_canonAtL_on
    (P := ShortAnsAt _ (ansClassic ∘ (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ))
    (Q := Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin))
    (qBufOK := compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin)
      (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin)))
    E sc qc hE_ok hsc_ok hCanonQ (by decide) hwB hXB hOps hU
  exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
    (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) ansClassic w (@sEnc _ _)
    A (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin))
    (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin)
      (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin)))
    pcStep Rk.handle hGenS reqS
    (35 * Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.compCostAtL Rk.handle ρS + XS ρS)
    tFuel snap bs ρS le_rfl m Rel hFits hQDom.run hds

private theorem rBase_noRevDh_canon_fin_gen {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w)
    (qTot : ℕ)
    (E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode (_root_.ReductionDsl.atomicPureOps ℓ Pt))
    (sc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCode
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (A : AnsPred (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
    (hE_ok : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun o => (_root_.ReductionDsl.atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E)
    (hsc_ok : Computational.Proofs.WordRAM.Compile.ExtAssembleC.SampCodeOK
      (O := _root_.ReductionDsl.atomicPureOps ℓ Pt) w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) A 35 sc)
    (ansClassic : (MPrimGA ℓ Pt + keyIndSpec S).Domain → ℕ)
    (Rk : CostedReduction (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w) .unit .unit .bool .bool)
    (rc : Computational.Proofs.WordRAM.Compile.CompileRed.RedCode)
    (f0 f1 : ℕ)
    (InvN : ℕ → RAMSnapshot numRegs → Rk.σ.denote → Prop)
    (Reach : ℕ → Rk.σ.denote → Prop)
    (hOps : CompOpsW (fun o => (_root_.ReductionDsl.atomicPureOps ℓ Pt).opSize o ≤
      Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap) Rk.finish)
    (hQFalse : NoQueriesW Rk.finish)
    {P1 P3a P3b P4a P4b P5 P6 P7 : Prop}
    (hSim :
      let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)
      let EC := Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc
      let ws := kindWire S ℓ Pt
      P1 ∧
      (∃ XF0, Computational.Proofs.WordRAM.Compile.CompCompile.CompXB A E EC Rk.finish XF0 ∧
        ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
          XF0 (.cons s (.cons bOut .nil)) ≤ rc.fin.xMax) ∧
      (P3a ∧ P3b ∧ compReq E EC Rk.finish ≤ rc.fin.room) ∧
      (P4a ∧ P4b ∧
        ∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
          Computational.Proofs.WordRAM.Compile.Spec.compFitsW w (@sEnc (atomicSig ℓ Pt) _) A Rk.finish
            (.cons s (.cons bOut .nil))) ∧
      P5 ∧ P6 ∧ P7 ∧
      (∀ m snap s bOut, m ≤ qTot → InvN m snap s → Reach m s →
        Computational.Proofs.WordRAM.Compile.CompileSim.DesSerOKG J w RAMMacros.none
          (@sEnc (atomicSig ℓ Pt) _) A rc.fin
          (compilePhase w E EC rc.fin Rk.finish) (compLen E EC Rk.finish)
          (35 * Rk.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode bOut) Rk.finish
          (.cons s (.cons bOut .nil)) id (fun p o => ws.cOut.decodeOut p.1 = o))) :
    let R_base := Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels
      (compileRedB 35 w E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc qc) Rk rc) [f0, f1]
    ∀ m snap s (b_out : Bool),
      m ≤ qTot → InvN m snap s → Reach m s →
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (fun _ _ => False)
        R_base.finishP R_base.tFin ansClassic snap (BitCodec.encode b_out) := by
  intro R_base m snap s b_out hm hI hR
  obtain ⟨_, ⟨XF0, hXB, bXF0⟩, ⟨_, _, reqF⟩, ⟨_, _, fitsF⟩, _, _, _, dsFin⟩ := hSim
  have hwB : 23 * w + 30 ≤ 128 * 35 := by have := hWin.2; omega
  have hGenF := concreteCompileComp_canonAtL_on
    (P := ShortAnsAt _ (ansClassic ∘ (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).toQ))
    (Q := fun _ _ => False)
    (qBufOK := fun _ _ => False)
    E sc qc hE_ok hsc_ok (fun _ h => h.elim) (by decide) hwB hXB hOps.run hQFalse.run
  let ρF : Env [Rk.σ, .bool] := .cons s (.cons b_out .nil)
  exact ramPhaseCanonQueriesWhere_of_desSerOKG_wireIso
    (compKindIso S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) ansClassic w (@sEnc (atomicSig ℓ Pt) _)
    A (fun _ _ => False) (fun _ _ => False)
    rc.fin Rk.finish hGenF reqF (35 * Rk.finish.cost + rc.fin.xMax) _ snap
    ((kindWire S ℓ Pt).cAOut.encode b_out) ρF
    (Nat.add_le_add (Nat.mul_le_mul_left 35
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.compCostAtL_le_cost Rk.finish ρF))
      (bXF0 m snap s b_out hm hI hR))
    id (fun p o => (kindWire S ℓ Pt).cOut.decodeOut p.1 = o)
    (fitsF m snap s b_out hm hI hR)
    (wireQDom_of_queriesIn (A := A) (U := fun _ => False)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.finish ρF hQFalse.run)
    (dsFin m snap s b_out hm hI hR)

set_option maxHeartbeats 400000 in
private theorem rBase_noRevDh_canon_init {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansClassic : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)
    RAMPhaseCanonQueriesWhere W_chal w (fun _ _ => False) R_base.initP R_base.tInit ansClassic
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) := by
  intro twoOps qcs R_base W_chal ansClassic
  let nIO := sessionIOBound ℓ qep n
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let MP_args := mpArgsOfBundle MP
  let hw0 := hwPos hWin
  let J := compKindIface S ℓ Pt MP_args w hw0
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let sc := compKindSampCode S ℓ Pt MP_args w hw0
  have hE_ok : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun o => (_root_.ReductionDsl.atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E :=
    compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none (extraTblOfTwoOps twoOps)
      (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2
  have hsc_ok := Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR_ok35'
    (O := _root_.ReductionDsl.atomicPureOps ℓ Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs.A hWin.1 rfl
  have hOps := haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hW
  have hU := haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst
  obtain ⟨⟨XI, hXI, bXI⟩, _, ⟨reqI, _, _⟩, ⟨fitsI, _, _⟩, _, dsInit, _, _⟩ := res.phases_sim
  let eW := compKindIso S ℓ Pt MP_args w hw0
  have hPtEq : ∀ p : Pt, (BitCodec.encode p).length =
      Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.ptWidth Pt :=
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst.ptWidth_eq_and_le hPtW).1
  have hCanonQ : Computational.Proofs.WordRAM.Compile.CanonQueries.QueryCodeCanonOn
      (O := _root_.ReductionDsl.atomicPureOps ℓ Pt)
      (ShortAnsAt (wireSpec J) (ansClassic ∘ eW.toQ))
      (fun _ _ => False) (compKindExactBuf S MP_args hw0 (fun _ _ => False))
      w (@sEnc _ _) qcs.A 35 e2eActiveTag qcs.qc := by
    rw [sEnc_eq_aEnc ℓ Pt]
    exact compKindQueryCode17_canonOn_exact _ (fun _ _ => False) hLaw hPtEq (hwFour hWin)
  exact rBase_noRevDh_canon_init_gen S ℓ MP w hWin E sc qcs.qc qcs.A
    hE_ok hsc_ok ansClassic hCanonQ Rk res.rc.init XI
    hXI bXI hOps.1 hU.init (rk_init_noQueriesW_loc S ℓ MP_args qep w hWin b qStart qDR qInst)
    reqI R_base.tInit (BitCodec.encode ()) fitsI dsInit

set_option maxHeartbeats 800000 in
private theorem rBase_noRevDh_canon_handle {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansClassic : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)
    ∀ m snap s (gq : (BhGA S ℓ).Domain),
      m < qTot → res.InvN (m + 1) snap s → res.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → gq ≠ .inl (.inl .revealDhSecrets) →
      RAMPhaseCanonQueriesWhere W_chal w
        (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin)
          (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin)))
        R_base.handleP (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq) ansClassic
        snap (BitCodec.encode gq) := by
  intro nIO qDR qTot twoOps qcs R_base W_chal ansClassic m snap s gq hm hI hR hgq hne
  let qInst := Finset.sup (Finset.range qStart) qs
  let MP_args := mpArgsOfBundle MP
  let hw0 := hwPos hWin
  let J := compKindIface S ℓ Pt MP_args w hw0
  let Rk := haltedPureKindRedSat S ℓ MP_args qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let sc := compKindSampCode S ℓ Pt MP_args w hw0
  have hE_ok : Computational.Proofs.WordRAM.Compile.ExprCompileOn.ExtOKOn
      (fun o => (_root_.ReductionDsl.atomicPureOps ℓ Pt).opSize o ≤
        Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compOpSizeCap)
      w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) 35 E :=
    compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none (extraTblOfTwoOps twoOps)
      (extraTblOfTwoOps_ok twoOps).1 (extraTblOfTwoOps_ok twoOps).2
  have hsc_ok := Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR_ok35'
    (O := _root_.ReductionDsl.atomicPureOps ℓ Pt) (I := J)
    (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none) qcs.A hWin.1 rfl
  have hOps := haltedPureKindRedSat_opSize_le_cap S ℓ MP_args qep w nIO hWin b qStart qs hW
  have hU := haltedPureKindRedSat_queriesIn_active S ℓ MP_args qep w hWin b qStart qDR qInst
  obtain ⟨_, _, ⟨_, reqS, _⟩, ⟨_, fitsS, _⟩, _, _, dsStep, _⟩ := res.phases_sim
  let eW := compKindIso S ℓ Pt MP_args w hw0
  have hPtEq : ∀ p : Pt, (BitCodec.encode p).length =
      Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer.ptWidth Pt :=
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst.ptWidth_eq_and_le hPtW).1
  have hCanonQ : Computational.Proofs.WordRAM.Compile.CanonQueries.QueryCodeCanonOn
      (O := _root_.ReductionDsl.atomicPureOps ℓ Pt)
      (ShortAnsAt (wireSpec J) (ansClassic ∘ eW.toQ))
      (Q_noRevDh S ℓ w MP_args hw0)
      (compKindExactBuf S MP_args hw0 (Q_noRevDh S ℓ w MP_args hw0))
      w (@sEnc _ _) qcs.A 35 e2eActiveTag qcs.qc := by
    rw [sEnc_eq_aEnc ℓ Pt]
    exact compKindQueryCode17_canonOn_exact _ (Q_noRevDh S ℓ w MP_args hw0) hLaw hPtEq (hwFour hWin)
  let ρS : Env [Rk.σ, (e2eTargetGameCodecSat S ℓ Pt w).Q] :=
    .cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc gq) .nil)
  obtain ⟨_, hds⟩ := dsStep m gq snap s hgq hm hI hR
  exact rBase_noRevDh_canon_handle_gen S ℓ MP w hWin E sc qcs.qc qcs.A
    hE_ok hsc_ok ansClassic hCanonQ Rk res.rc.step res.XS
    res.xb_step hOps.2.1 hU.handle reqS
    (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq)
    snap (BitCodec.encode gq) ρS
    (fitsS m gq snap s hgq hm hI hR)
    (wireQDom_rk_handle_noRevDh S ℓ MP_args qep w hWin b qStart qDR qInst qcs.A s gq hne) hds

private theorem rBase_noRevDh_canon_finish {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansClassic : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)
    ∀ m snap s (b_out : Bool),
      m ≤ qTot → res.InvN m snap s → res.Reach m s →
      RAMPhaseCanonQueriesWhere W_chal w (fun _ _ => False) R_base.finishP R_base.tFin ansClassic
        snap (BitCodec.encode b_out) :=
  rBase_noRevDh_canon_fin_gen S ℓ MP w hWin (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).qc
    (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).A
    (compFullEMF_extOKOn_cap ℓ Pt w 35 hWin.1 (by decide) RAMMacros.none
      (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))
      (extraTblOfTwoOps_ok (compTwoOpsInst ℓ Pt w hWin)).1
      (extraTblOfTwoOps_ok (compTwoOpsInst ℓ Pt w hWin)).2)
    (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicSampCodeR_ok35'
      (O := _root_.ReductionDsl.atomicPureOps ℓ Pt)
      (I := compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (qc := inferInstance) (ac := inferInstance) (M := RAMMacros.none)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW).A hWin.1 rfl)
    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20))
    (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    res.rc res.f0 res.f1 res.InvN res.Reach
    (compOpsW_of_and3 (haltedPureKindRedSat_opSize_le_cap S ℓ (mpArgsOfBundle MP) qep w
      (sessionIOBound ℓ qep n) hWin b qStart qs hW))
    (rk_finish_noQueriesW_loc S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs))
    res.phases_sim

theorem rBase_noRevDh_canon {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let twoOps := compTwoOpsInst ℓ Pt w hWin
    let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
    let R_base := haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
    let W_chal := MPrimGA ℓ Pt + keyIndSpec S
    let ansClassic : W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget ℓ) (fun _ => 2 ^ 20)
    RAMPhaseCanonQueriesWhere W_chal w (fun _ _ => False) R_base.initP R_base.tInit ansClassic
      (RAMSnapshot.empty numRegs) (BitCodec.encode ()) ∧
    (∀ m snap s (gq : (BhGA S ℓ).Domain),
      m < qTot → res.InvN (m + 1) snap s → res.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ nIO → gq ≠ .inl (.inl .revealDhSecrets) →
      RAMPhaseCanonQueriesWhere W_chal w
        (compKindExactBuf S (mpArgsOfBundle MP) (hwPos hWin)
          (Q_noRevDh S ℓ w (mpArgsOfBundle MP) (hwPos hWin)))
        R_base.handleP (stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq) ansClassic
        snap (BitCodec.encode gq)) ∧
    (∀ m snap s (b_out : Bool),
      m ≤ qTot → res.InvN m snap s → res.Reach m s →
      RAMPhaseCanonQueriesWhere W_chal w (fun _ _ => False) R_base.finishP R_base.tFin ansClassic
        snap (BitCodec.encode b_out)) :=
  ⟨rBase_noRevDh_canon_init S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW res,
   rBase_noRevDh_canon_handle S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW res,
   rBase_noRevDh_canon_finish S ℓ MP qep w n hWin b qStart qs hLaw hPtW hW res⟩

end NoRevDhCanon

/-! ## §3. `hndlKindPrologue` Execution & `HndlKindChainWithin` / `HndlKindObsChain` -/

section PrologueAndChain

theorem kindInvN_preserved_of_lowMem {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    {m : ℕ} {snap snap' : RAMSnapshot numRegs}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (hI : kindInvN S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) (m + 1) snap s)
    (hR : kindReach S ℓ MP qep w n hWin b qStart qs (m + 1) s)
    (hRegs : snap'.data.regs = snap.data.regs)
    (hMemHi : ∀ a ≥ compNatHB (sessionIOBound ℓ qep n), snap'.data.mem a = snap.data.mem a) :
    kindInvN S ℓ MP qep w n hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) m snap' s ∧
    kindReach S ℓ MP qep w n hWin b qStart qs m s := by
  refine ⟨?_, ⟨KindReach.step_noop hR.1 (Nat.le_succ m), hR.2⟩⟩
  unfold kindInvN Computational.Proofs.WordRAM.Compile.Phase.InvN at hI ⊢
  obtain ⟨hLo, hHi, hRep⟩ := hI
  rw [hRegs]
  refine ⟨hLo, le_trans hHi (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _), ?_⟩
  exact Repr_stable w (@sEnc _ _) (fun a ha _ => hMemHi a ha) _ _ _ hRep

/-- Deterministic pure execution of the 10-instruction dispatch prefix of `hndlKindPrologue w`:
* if `gq = .inl (.inl .revealDhSecrets)`: lands at PC `10` in 8 steps, preserving `mem` and
  `emb8` registers and keeping `touched = c₀.touched`;
* if `gq ≠ .inl (.inl .revealDhSecrets)`: lands at PC `44` in `steps ∈ {5, 9}` steps with
  `CfgLiftRel 44 steps cP c₁` against `ramLoad w (proj8 snap) (BitCodec.encode gq) = some c₁`. -/
theorem hndlKindPrologue_dispatch {r w T S_mem : ℕ}
    {S : Setup} {ℓ : ℕ}
    (hw64 : 64 ≤ w) (p₀ : RAMProgram r)
    (memOK : Finset ℕ → Prop)
    (snap : RAMSnapshot (r + 8)) (gq : (BhGA S ℓ).Domain)
    {c₀ : RAMCfg (r + 8)} {c₁ : RAMCfg r}
    (hLoad : ramLoad w snap (BitCodec.encode gq) = some c₀)
    (hLoad₁ : ramLoad w (proj8 snap) (BitCodec.encode gq) = some c₁)
    (hT : 10 ≤ T)
    (hS : c₀.touched.card ≤ S_mem)
    (hMem : memOK c₀.touched) :
    let p := hndlKindPrologue (r := r) w ++ shiftLift8 44 p₀
    (gq = .inl (.inl .revealDhSecrets) →
      ∃ cP : RAMCfg (r + 8),
        PureExec w T S_mem memOK p 8 c₀ cP ∧
        cP.pc = 10 ∧ cP.time = 8 ∧ cP.queries = 0 ∧
        cP.data.mem = c₀.data.mem ∧
        (∀ j : Fin r, cP.data.regs (emb8 j) = c₀.data.regs (emb8 j)) ∧
        cP.touched = c₀.touched) ∧
    (gq ≠ .inl (.inl .revealDhSecrets) →
      ∃ (steps : ℕ) (cP : RAMCfg (r + 8)),
        steps ≤ 9 ∧
        PureExec w T S_mem memOK p steps c₀ cP ∧
        CfgLiftRel 44 steps cP c₁) := by
  intro p
  have hw0 : 0 < w := by omega
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hFit0 : Fits w 0 := Nat.two_pow_pos w
  have hFit1 : Fits w 1 := lt_of_lt_of_le (by decide) hPow64
  have hFit12 : Fits w 12 := lt_of_lt_of_le (by decide) hPow64
  have hFit884 : Fits w 884 := lt_of_lt_of_le (by decide) hPow64
  have hAt : ∀ j < 10, p[j]? = (hndlKindPrologue (r := r) w)[j]? := fun j hj => by
    dsimp only [p]; rw [List.getElem?_append_left (by rw [hndlKindPrologue_length]; omega)]
  unfold ramLoad at hLoad hLoad₁
  dsimp only at hLoad hLoad₁
  split_ifs at hLoad hLoad₁ with hFitLen
  injection hLoad with hc0; subst hc0
  injection hLoad₁ with hc1; subst hc1
  have hLenPos : 0 < (BitCodec.encode gq).length := by
    rcases gq with (kq | cq) | sm
    · change 0 < (false :: false :: BitCodec.encode kq).length; simp
    · change 0 < (false :: true :: BitCodec.encode cq).length; simp
    · change 0 < (true :: BitCodec.encode sm).length; simp
  have hPackPos : 0 < (packBits w (BitCodec.encode gq)).length := by
    rw [packBits_length hw0]; unfold wordsFor
    simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    exact Nat.div_pos (by omega) hw0
  let t0 : Finset ℕ := snap.touched ∪ Finset.range ((packBits w (BitCodec.encode gq)).length + 1)
  have h0In : (0 : ℕ) ∈ t0 :=
    Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have h1In : (1 : ℕ) ∈ t0 :=
    Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hIns0 : insert 0 t0 = t0 := Finset.insert_eq_of_mem h0In
  have hIns1 : insert 1 t0 = t0 := Finset.insert_eq_of_mem h1In
  let d0 : RAMData (r + 8) :=
    { regs := snap.data.regs
      mem := writeWords snap.data.mem 0 ((BitCodec.encode gq).length :: packBits w (BitCodec.encode gq)) }
  have hMem0 : d0.mem 0 = (BitCodec.encode gq).length := by simp [d0, writeWords]
  have hMem1 : d0.mem 1 = (packBits w (BitCodec.encode gq)).getD 0 0 := by
    dsimp only [d0]
    cases hp : packBits w (BitCodec.encode gq) with
    | nil => rw [hp] at hPackPos; simp at hPackPos
    | cons w0 ws => simp [writeWords]
  have hFitWord0 : Fits w ((packBits w (BitCodec.encode gq)).getD 0 0) := by
    rw [packBits_getD hw0, Nat.zero_mul, List.drop_zero]
    have hlt := Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.bitsToNat_lt_two_pow
      ((BitCodec.encode gq).take w)
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (List.length_take_le w (BitCodec.encode gq)))
  let c_0 : RAMCfg (r + 8) := ⟨0, d0, 0, 0, t0⟩
  let d1 : RAMData (r + 8) := d0.set s0 0
  let c_1 : RAMCfg (r + 8) := ⟨1, d1, 1, 0, t0⟩
  let d2 : RAMData (r + 8) := d1.set s1 (BitCodec.encode gq).length
  let c_2 : RAMCfg (r + 8) := ⟨2, d2, 2, 0, t0⟩
  let d3 : RAMData (r + 8) := d2.set s2 12
  let c_3 : RAMCfg (r + 8) := ⟨3, d3, 3, 0, t0⟩
  have hS0 : t0.card ≤ S_mem := hS
  have hMem0OK : memOK t0 := hMem
  have hStep0 : PureExec w T S_mem memOK p 1 c_0 c_1 := by
    have hp := hAt 0 (by decide)
    have hInstr : p[0]? = some (.const s0 0) := hp
    refine PureExec.step (c₁ := c_1) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
      (by dsimp only [c_0]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl c_1)
    intro ι W _ _
    simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, hFit0, ↓reduceIte, pure_bind, c_0, c_1, d1]
    have ht : (1 : ℕ) ≤ T := by omega
    simp [ht]
  have hStep1 : PureExec w T S_mem memOK p 1 c_1 c_2 := by
    have hp := hAt 1 (by decide)
    have hInstr : p[1]? = some (.load s1 s0) := hp
    refine PureExec.step (c₁ := c_2) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
      (by dsimp only [c_1]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl c_2)
    intro ι W _ _
    simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, c_1, d1, RAMData.set,
      Function.update_self, hMem0, pure_bind, hIns0]
    have ht : (2 : ℕ) ≤ T := by omega
    simp [c_2, d2, d1, RAMData.set, ht]
  have hStep2 : PureExec w T S_mem memOK p 1 c_2 c_3 := by
    have hp := hAt 2 (by decide)
    have hInstr : p[2]? = some (.const s2 12) := hp
    refine PureExec.step (c₁ := c_3) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
      (by dsimp only [c_2]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl c_3)
    intro ι W _ _
    simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, hFit12, ↓reduceIte, pure_bind, c_2, c_3, d3]
    have ht : (3 : ℕ) ≤ T := by omega
    simp [ht]
  have hP03 : PureExec w T S_mem memOK p 3 c_0 c_3 := hStep0.trans (hStep1.trans hStep2)
  have hd3_s1 : d3.regs s1 = (BitCodec.encode gq).length := by
    dsimp only [d3, d2, RAMData.set]
    rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [s1, s2]; omega)), Function.update_self]
  have hd3_s2 : d3.regs s2 = 12 := by simp [d3, RAMData.set]
  have hd3_mem : d3.mem = d0.mem := rfl
  have hd3_emb : ∀ j : Fin r, d3.regs (emb8 j) = d0.regs (emb8 j) := fun j => by
    dsimp only [d3, d2, d1, RAMData.set]
    rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [emb8, s2] at this; omega),
      Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [emb8, s1] at this; omega),
      Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [emb8, s0] at this; omega)]
  have hIff := revDh_iff_len_word (w := w) (by omega) gq
  -- Helper for PC 5..8 given `len = 12`
  have hMid : (BitCodec.encode gq).length = 12 →
      ∃ c_8 : RAMCfg (r + 8),
        PureExec w T S_mem memOK p 7 c_0 c_8 ∧
        c_8.pc = 8 ∧ c_8.time = 7 ∧ c_8.queries = 0 ∧ c_8.touched = t0 ∧
        c_8.data.mem = d0.mem ∧
        c_8.data.regs s3 = (packBits w (BitCodec.encode gq)).getD 0 0 ∧
        c_8.data.regs s2 = 884 ∧
        (∀ j : Fin r, c_8.data.regs (emb8 j) = d0.regs (emb8 j)) := by
    intro hlen12
    let c_4 : RAMCfg (r + 8) := ⟨5, d3, 4, 0, t0⟩
    let d5 : RAMData (r + 8) := d3.set s0 1
    let c_5 : RAMCfg (r + 8) := ⟨6, d5, 5, 0, t0⟩
    let d6 : RAMData (r + 8) := d5.set s3 ((packBits w (BitCodec.encode gq)).getD 0 0)
    let c_6 : RAMCfg (r + 8) := ⟨7, d6, 6, 0, t0⟩
    let d7 : RAMData (r + 8) := d6.set s2 884
    let c_7 : RAMCfg (r + 8) := ⟨8, d7, 7, 0, t0⟩
    have hS3 : PureExec w T S_mem memOK p 1 c_3 c_4 := by
      have hp := hAt 3 (by decide)
      have hInstr : p[3]? = some (.branch (.eq s1 s2) 5) := hp
      refine PureExec.step (c₁ := c_4) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
        (by dsimp only [c_3]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl c_4)
      intro ι W _ _
      simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, c_3, hd3_s1, hd3_s2, hlen12,
        pure_bind, c_4]
      have ht : (4 : ℕ) ≤ T := by omega
      simp [ht]
    have hS4 : PureExec w T S_mem memOK p 1 c_4 c_5 := by
      have hp := hAt 5 (by decide)
      have hInstr : p[5]? = some (.const s0 1) := hp
      refine PureExec.step (c₁ := c_5) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
        (by dsimp only [c_4]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl c_5)
      intro ι W _ _
      simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, hFit1, ↓reduceIte, pure_bind, c_4, c_5, d5]
      have ht : (5 : ℕ) ≤ T := by omega
      simp [ht]
    have hS5 : PureExec w T S_mem memOK p 1 c_5 c_6 := by
      have hp := hAt 6 (by decide)
      have hInstr : p[6]? = some (.load s3 s0) := hp
      refine PureExec.step (c₁ := c_6) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
        (by dsimp only [c_5]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl c_6)
      intro ι W _ _
      simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, c_5, d5, RAMData.set,
        Function.update_self, hd3_mem, hMem1, pure_bind, hIns1]
      have ht : (6 : ℕ) ≤ T := by omega
      simp [c_6, d6, d5, RAMData.set, ht, hd3_mem]
    have hS6 : PureExec w T S_mem memOK p 1 c_6 c_7 := by
      have hp := hAt 7 (by decide)
      have hInstr : p[7]? = some (.const s2 884) := hp
      refine PureExec.step (c₁ := c_7) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
        (by dsimp only [c_6]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl c_7)
      intro ι W _ _
      simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, hFit884, ↓reduceIte, pure_bind, c_6, c_7, d7]
      have ht : (7 : ℕ) ≤ T := by omega
      simp [ht]
    have hP07 : PureExec w T S_mem memOK p 7 c_0 c_7 :=
      hP03.trans (hS3.trans (hS4.trans (hS5.trans hS6)))
    refine ⟨c_7, hP07, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only [c_7, d7, d6, RAMData.set]
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp [s3, s2]; omega)), Function.update_self]
    · simp [c_7, d7, RAMData.set]
    · intro j
      dsimp only [c_7, d7, d6, d5, RAMData.set]
      rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [emb8, s2] at this; omega),
        Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [emb8, s3] at this; omega),
        Function.update_of_ne (by intro h; have := congrArg Fin.val h; dsimp [emb8, s0] at this; omega)]
      exact hd3_emb j
  constructor
  · intro hRev
    obtain ⟨hlen12, hword884⟩ := hIff.mpr hRev
    obtain ⟨c_8, hP07, hpc8, ht8, hq8, htch8, hmem8, hs3, hs2, hemb8⟩ := hMid hlen12
    let cP : RAMCfg (r + 8) := ⟨10, c_8.data, 8, 0, t0⟩
    have hS7 : PureExec w T S_mem memOK p 1 c_8 cP := by
      have hp := hAt 8 (by decide)
      have hInstr : p[8]? = some (.branch (.eq s3 s2) 10) := hp
      refine PureExec.step (c₁ := cP) (fun _ _ _ _ h => by rw [hpc8, hInstr] at h; cases h)
        (by rw [ht8]; omega) (by rw [htch8]; exact hS0) (by rw [htch8]; exact hMem0OK)
        (by rw [hq8]) ?_ (PureExec.refl cP)
      intro ι W _ _
      simp only [ramStepWithin, ramStep, ramInstrPreCost, hpc8, hInstr, hs3, hs2, hword884,
        pure_bind, ht8, hq8, htch8, cP]
      have ht : (8 : ℕ) ≤ T := by omega
      simp [ht]
    exact ⟨cP, hP07.trans hS7, rfl, rfl, rfl, hmem8, hemb8, rfl⟩
  · intro hNe
    have hNotBoth : ¬ ((BitCodec.encode gq).length = 12 ∧
        (packBits w (BitCodec.encode gq)).getD 0 0 = 884) := fun h => hNe (hIff.mp h)
    by_cases hlen12 : (BitCodec.encode gq).length = 12
    · have hwordNe : (packBits w (BitCodec.encode gq)).getD 0 0 ≠ 884 :=
        fun hw => hNotBoth ⟨hlen12, hw⟩
      obtain ⟨c_8, hP07, hpc8, ht8, hq8, htch8, hmem8, hs3, hs2, hemb8⟩ := hMid hlen12
      let c_9 : RAMCfg (r + 8) := ⟨9, c_8.data, 8, 0, t0⟩
      let cP : RAMCfg (r + 8) := ⟨44, c_8.data, 9, 0, t0⟩
      have hS7 : PureExec w T S_mem memOK p 1 c_8 c_9 := by
        have hp := hAt 8 (by decide)
        have hInstr : p[8]? = some (.branch (.eq s3 s2) 10) := hp
        refine PureExec.step (c₁ := c_9) (fun _ _ _ _ h => by rw [hpc8, hInstr] at h; cases h)
          (by rw [ht8]; omega) (by rw [htch8]; exact hS0) (by rw [htch8]; exact hMem0OK)
          (by rw [hq8]) ?_ (PureExec.refl c_9)
        intro ι W _ _
        simp only [ramStepWithin, ramStep, ramInstrPreCost, hpc8, hInstr, hs3, hs2, hwordNe,
          pure_bind, ht8, hq8, htch8, c_9]
        have ht : (8 : ℕ) ≤ T := by omega
        simp [ht]
      have hS8 : PureExec w T S_mem memOK p 1 c_9 cP := by
        have hp := hAt 9 (by decide)
        have hInstr : p[9]? = some (.jump 44) := hp
        refine PureExec.step (c₁ := cP) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
          (by dsimp only [c_9]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl cP)
        intro ι W _ _
        simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, pure_bind, c_9, cP]
        have ht : (9 : ℕ) ≤ T := by omega
        simp [ht]
      refine ⟨9, cP, le_rfl, hP07.trans (hS7.trans hS8), ?_⟩
      refine ⟨rfl, ?_, rfl, rfl, rfl⟩
      dsimp only [Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.proj8Data, cP, proj8, d0]
      exact congrArg₂ RAMData.mk (funext hemb8) hmem8
    · let c_4 : RAMCfg (r + 8) := ⟨4, d3, 4, 0, t0⟩
      let cP : RAMCfg (r + 8) := ⟨44, d3, 5, 0, t0⟩
      have hS3 : PureExec w T S_mem memOK p 1 c_3 c_4 := by
        have hp := hAt 3 (by decide)
        have hInstr : p[3]? = some (.branch (.eq s1 s2) 5) := hp
        refine PureExec.step (c₁ := c_4) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
          (by dsimp only [c_3]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl c_4)
        intro ι W _ _
        simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, c_3, hd3_s1, hd3_s2, hlen12,
          pure_bind, c_4]
        have ht : (4 : ℕ) ≤ T := by omega
        simp [ht]
      have hS4 : PureExec w T S_mem memOK p 1 c_4 cP := by
        have hp := hAt 4 (by decide)
        have hInstr : p[4]? = some (.jump 44) := hp
        refine PureExec.step (c₁ := cP) (fun _ _ _ _ h => by rw [hInstr] at h; cases h)
          (by dsimp only [c_4]; omega) hS0 hMem0OK rfl ?_ (PureExec.refl cP)
        intro ι W _ _
        simp only [ramStepWithin, ramStep, ramInstrPreCost, hInstr, pure_bind, c_4, cP]
        have ht : (5 : ℕ) ≤ T := by omega
        simp [ht]
      refine ⟨5, cP, by decide, hP03.trans (hS3.trans hS4), ?_⟩
      refine ⟨rfl, ?_, rfl, rfl, rfl⟩
      dsimp only [Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.proj8Data, cP, proj8, d0]
      exact congrArg₂ RAMData.mk (funext hd3_emb) hd3_mem

theorem stepFuel_hndlWrap_eq {S : Setup} {ℓ : ℕ} (w : ℕ) (R_base : OracleRAMTransducer)
    (Δ : ℕ) (gq : (BhGA S ℓ).Domain) :
    let R_w : OracleRAMTransducer :=
      { r := R_base.r + 8
        initP := liftRegs8 R_base.initP
        handleP := hndlKindPrologue w ++ shiftLift8 44 R_base.handleP
        finishP := liftRegs8 R_base.finishP
        tInit := R_base.tInit
        tStep := R_base.tStep + Δ
        tFin := R_base.tFin
        tStepK := R_base.tStepK.map (· + Δ) }
    stepFuel w R_w.tStep R_w.tStepK (bhGame S ℓ) gq =
      stepFuel w R_base.tStep R_base.tStepK (bhGame S ℓ) gq + Δ := by
  intro R_w
  unfold stepFuel
  dsimp only [R_w]
  cases hL : R_base.tStepK with
  | nil => rfl
  | cons a tl =>
      change min (R_base.tStep + Δ)
        (((a :: tl).map (· + Δ))[(bhGame S ℓ).kind gq]?.getD (R_base.tStep + Δ) +
          _root_.MainSecurity.runnerIOK * (((bhGame S ℓ).encQ gq).length / w + 1)) =
        min R_base.tStep
          ((a :: tl)[(bhGame S ℓ).kind gq]?.getD R_base.tStep +
            _root_.MainSecurity.runnerIOK * (((bhGame S ℓ).encQ gq).length / w + 1)) + Δ
      rw [List.getElem?_map]
      cases hk : (a :: tl)[(bhGame S ℓ).kind gq]? with
      | none => simp only [Option.map_none, Option.getD_none]; omega
      | some fk => simp only [Option.map_some, Option.getD_some]; omega

theorem support_restrictAnsAt_eq_of_noBadQuery {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ans₁ ans₂ : W.Domain → ℕ} {Bad : W.Domain → Prop} [DecidablePred Bad]
    (hEq : ∀ q, ¬ Bad q → ans₁ q = ans₂ q)
    {α : Type} (oa : OracleComp (unifSpec + W) α)
    (hNB : (simulateQ (restrictAnsAt (spec := W) ans₁) oa).IsQueryBoundP
      (HndlKindBase.badSumPred Bad) 0) :
    support (simulateQ (restrictAnsAt (spec := W) ans₂) oa) =
      support (simulateQ (restrictAnsAt (spec := W) ans₁) oa) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t mx ih =>
      rcases t with u | q
      · have hL : ∀ ans : W.Domain → ℕ,
            simulateQ (restrictAnsAt (spec := W) ans)
              (liftM ((unifSpec + W).query (.inl u)) >>= mx) =
            (liftM ((unifSpec + _root_.MainSecurity.specAnsAt W ans).query (.inl u)) :
                OracleComp _ _) >>=
              fun v => simulateQ (restrictAnsAt (spec := W) ans) (mx v) := fun ans => by
          rw [simulateQ_query_bind]; rfl
        rw [hL ans₂, hL ans₁]
        rw [hL ans₁] at hNB
        ext y
        simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
        refine exists_congr fun v => ?_
        have hNB' : (simulateQ (restrictAnsAt (spec := W) ans₁) (mx v)).IsQueryBoundP
            (HndlKindBase.badSumPred Bad) 0 := by
          have hq := (isQueryBoundP_query_bind_iff _ _ _ _).mp hNB
          simpa [HndlKindBase.badSumPred] using hq.2 v
        rw [ih v hNB']
      · have hR : ∀ ans : W.Domain → ℕ,
            simulateQ (restrictAnsAt (spec := W) ans)
              (liftM ((unifSpec + W).query (.inr q)) >>= mx) =
            (liftM ((unifSpec + _root_.MainSecurity.specAnsAt W ans).query (.inr q)) :
                OracleComp _ _) >>=
              fun a => simulateQ (restrictAnsAt (spec := W) ans) (mx a.1) := fun ans => by
          rw [simulateQ_query_bind]; simp [restrictAnsAt, bind_map_left]
        rw [hR ans₂, hR ans₁]
        rw [hR ans₁] at hNB
        have hq1 := (isQueryBoundP_query_bind_iff _ _ _ _).mp hNB
        have hNotBad : ¬ Bad q := by
          rcases hq1.1 with hF | hPos
          · intro hb
            exact hF (by simp [HndlKindBase.badSumPred, hb])
          · omega
        have hAnsEq : ans₁ q = ans₂ q := hEq q hNotBad
        ext y
        simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and]
        constructor
        · rintro ⟨⟨a, ha⟩, hy⟩
          have ha1 : ShortAnsAt W ans₁ q a := by unfold ShortAnsAt at ha ⊢; rw [hAnsEq]; exact ha
          have hNB' : (simulateQ (restrictAnsAt (spec := W) ans₁) (mx a)).IsQueryBoundP
              (HndlKindBase.badSumPred Bad) 0 := by
            simpa [HndlKindBase.badSumPred, hNotBad] using hq1.2 ⟨a, ha1⟩
          exact ⟨⟨a, ha1⟩, by rwa [← ih a hNB']⟩
        · rintro ⟨⟨a, ha⟩, hy⟩
          have ha2 : ShortAnsAt W ans₂ q a := by unfold ShortAnsAt at ha ⊢; rw [← hAnsEq]; exact ha
          have hNB' : (simulateQ (restrictAnsAt (spec := W) ans₁) (mx a)).IsQueryBoundP
              (HndlKindBase.badSumPred Bad) 0 := by
            simpa [HndlKindBase.badSumPred, hNotBad] using hq1.2 ⟨a, ha⟩
          exact ⟨⟨a, ha2⟩, by rwa [ih a hNB']⟩

theorem simulateQ_restrictAnsAt_liftM_probComp_ki {S : Setup} {α : Type}
    (ansK : KeyIndQuery S → ℕ) (c : ProbComp α) :
    simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (liftM c : OracleComp (unifSpec + keyIndSpec S) α) =
      (liftM c : OracleComp (unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ansK) α) := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind u mx ih =>
      simp only [liftM_bind, simulateQ_bind]
      change (query (spec := unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl u) >>=
          fun r => simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (liftM (mx r))) =
        (query (spec := unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ansK) (.inl u) >>=
          fun r => liftM (mx r))
      exact bind_congr fun r => ih r

/-- Transport `simulateQ (restrictHonest (ShortAnsAt W_chal ansChal))` equality on
`MPrimGA ℓ Pt + keyIndSpec S` directly to `eqOnAnsAt (hndlKeyIndAnsBudget S bK)` after
`simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))`. -/
theorem eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) (ansK : KeyIndQuery S → ℕ)
    {α : Type} {Y₁ Y₂ : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α}
    (hEqH :
      simulateQ (restrictHonest (ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansK))) Y₁ =
      simulateQ (restrictHonest (ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansK))) Y₂) :
    eqOnAnsAt (spec := keyIndSpec S) ansK
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y₁)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y₂) := by
  let W_chal := MPrimGA ℓ Pt + keyIndSpec S
  let ansB : W_chal.Domain → ℕ :=
    ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansK
  let honestW := ShortAnsAt W_chal ansB
  have hFit := mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr
  let TgtSpec := unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ansK
  let evalHonestMPrim :
      QueryImpl (unifSpec + Computational.Proofs.WordRAM.Link.TransducerLink1.specHonest W_chal honestW)
        (OracleComp TgtSpec)
    | .inl u => (query (spec := TgtSpec) (.inl u) : OracleComp TgtSpec (unifSpec.Range u))
    | .inr (.inl (.inl p)) =>
        (fun x : { a // MonadAttach.CanReturn (_root_.SignalPqxdh.primImpl MP.P p) a } =>
          (⟨x.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inl_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK (.inl p) x.1).mpr
              (hFit (.inl p) x.1 x.2)⟩ : { a // honestW (.inl (.inl p)) a })) <$>
        (liftM (MonadAttach.attach (_root_.SignalPqxdh.primImpl MP.P p)) : OracleComp TgtSpec _)
    | .inr (.inl (.inr p)) =>
        (fun x : { a // MonadAttach.CanReturn
            (SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh
              MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p) a } =>
          (⟨x.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inl_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK (.inr p) x.1).mpr
              (hFit (.inr p) x.1 x.2)⟩ : { a // honestW (.inl (.inr p)) a })) <$>
        (liftM (MonadAttach.attach
          (SessionPrim.sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh
            MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam p)) : OracleComp TgtSpec _)
    | .inr (.inr kq) =>
        (fun x : { a // ShortAnsAt (keyIndSpec S) ansK kq a } =>
          (⟨x.1, (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansK kq x.1).mpr x.2⟩ :
            { a // honestW (.inr kq) a })) <$>
        (query (spec := TgtSpec) (.inr kq) : OracleComp TgtSpec { a // ShortAnsAt (keyIndSpec S) ansK kq a })
  have hFactor : ∀ (Y : OracleComp (unifSpec + W_chal) α),
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) Y) =
      simulateQ evalHonestMPrim (simulateQ (restrictHonest honestW) Y) := by
    intro Y
    rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
    congr 1; funext q
    rcases q with u | ((p | p) | kq)
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsAt, restrictHonest, evalHonestMPrim]
    · simp only [QueryImpl.compose, simMPrimAdv, restrictHonest, simulateQ_map,
        simulateQ_spec_query, evalHonestMPrim, Functor.map_map]
      rw [simulateQ_restrictAnsAt_liftM_probComp_ki, ← liftM_map]
      change liftM _ = liftM (Subtype.val <$> MonadAttach.attach _)
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp only [QueryImpl.compose, simMPrimAdv, restrictHonest, simulateQ_map,
        simulateQ_spec_query, evalHonestMPrim, Functor.map_map]
      rw [simulateQ_restrictAnsAt_liftM_probComp_ki, ← liftM_map]
      change liftM _ = liftM (Subtype.val <$> MonadAttach.attach _)
      rw [WeaklyLawfulMonadAttach.map_attach]
    · simp [QueryImpl.compose, simMPrimAdv, restrictAnsAt, restrictHonest, evalHonestMPrim,
        Functor.map_map]
  unfold eqOnAnsAt
  rw [hFactor Y₁, hFactor Y₂, hEqH]

theorem eval_lowerKindC_sim {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t) (ρ : Env Γ) :
    simulateQ (MP.sim (keyIndSpec S))
        ((lowerKindC S ℓ MP w hw c).eval ρ) =
      (reSampC (atomicSampFn ℓ Pt w hw) c).eval ρ := by
  unfold lowerKindC pureifyComp
  rw [Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compUnInl_eval,
    Computational.Proofs.WordRAM.Form1.Composition.PureifyOps.compUnInl_eval,
    Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR_eval]
  exact Computational.Proofs.ReductionDsl.OpQuery.simulateQ_liftC_eval
    (Computational.Proofs.ReductionDsl.OpQueryE2EBij.sim_ansOK_raw (keyIndSpec S) MP _)
    (reSampC (atomicSampFn ℓ Pt w hw) c) ρ

theorem wireEval_compKindIso_eq_eval {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw) Γ t) (ρ : Env Γ) :
    simulateQ ((simMPrimAdv ℓ Pt MP (keyIndSpec S)) ∘ₛ
        (compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw).impl) (wireEval cm ρ) =
      simulateQ ((mpArgsOfBundle MP).sim (keyIndSpec S)) (cm.eval ρ) := by
  let J := compKindIface S ℓ Pt (mpArgsOfBundle MP) w hw
  let B := compKindBij S ℓ Pt (mpArgsOfBundle MP) w hw
  have h1 : (simMPrimAdv ℓ Pt MP (keyIndSpec S)) ∘ₛ
      (compKindIso S ℓ Pt (mpArgsOfBundle MP) w hw).impl =
      (mpArgsOfBundle MP).sim (keyIndSpec S) ∘ₛ wireBridge J := by
    funext q
    rcases q with u | ⟨g, x⟩
    · simp [QueryImpl.compose, WireIso.impl, wireBridge, J,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst.simMPrimAdv_eq_sim MP (keyIndSpec S)]
      rfl
    · simp only [QueryImpl.compose, WireIso.impl, compKindIso, wireBridge,
        Computational.Proofs.WordRAM.Form1.Composition.HaltedCompiledInst.simMPrimAdv_eq_sim MP (keyIndSpec S)]
      congr 1
      exact (Computational.Proofs.ReductionDsl.OpQuery.map_liftM_query_heq
        (B.enc_eq g x) (J.dec g x) (B.ansBack g x) (B.dec_heq g x)).symm
  rw [h1, QueryImpl.simulateQ_compose,
    Computational.Proofs.WordRAM.Compile.WireBridge.wireBridge_sound]


theorem ramMPrimCountAt_mono_rem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ} :
    ∀ {fuel c₁ c₂ : ℕ} {c : RAMCfg r},
      c₁ ≤ c₂ →
      ramMPrimCountAt spec w p T ansW fuel c₁ c →
      ramMPrimCountAt spec w p T ansW fuel c₂ c
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, c₁, c₂, c, hle, h => fun st hst => by
      have hs := h st hst
      cases st with
      | fault => trivial
      | halt _ _ => trivial
      | next c' =>
          dsimp only at hs ⊢
          cases hpc : p[c.pc]? with
          | none =>
              rw [hpc] at hs; exact ramMPrimCountAt_mono_rem hle hs
          | some ins =>
              rw [hpc] at hs
              cases ins with
              | query ptr len _ _ =>
                  dsimp only at hs ⊢
                  split_ifs at hs ⊢
                  · exact ⟨by omega, ramMPrimCountAt_mono_rem (by omega) hs.2⟩
                  · exact ramMPrimCountAt_mono_rem hle hs
              | _ => exact ramMPrimCountAt_mono_rem hle hs

theorem ramMPrimWordsAt_mono_rem {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {ansW : spec.Domain → ℕ} :
    ∀ {fuel w₁ w₂ : ℕ} {c : RAMCfg r},
      w₁ ≤ w₂ →
      ramMPrimWordsAt spec w p T ansW fuel w₁ c →
      ramMPrimWordsAt spec w p T ansW fuel w₂ c
  | 0, _, _, _, _, _ => trivial
  | fuel + 1, w₁, w₂, c, hle, h => fun st hst => by
      have hs := h st hst
      cases st with
      | fault => trivial
      | halt _ _ => trivial
      | next c' =>
          dsimp only at hs ⊢
          cases hpc : p[c.pc]? with
          | none =>
              rw [hpc] at hs; exact ramMPrimWordsAt_mono_rem hle hs
          | some ins =>
              rw [hpc] at hs
              cases ins with
              | query ptr len _ _ =>
                  dsimp only at hs ⊢
                  split_ifs at hs ⊢
                  · exact ⟨by omega, ramMPrimWordsAt_mono_rem (by omega) hs.2⟩
                  · exact ramMPrimWordsAt_mono_rem hle hs
              | _ => exact ramMPrimWordsAt_mono_rem hle hs

theorem mem_supportWhere_evalRAMPhase_of_simMPrim {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt}
    {ansK : KeyIndQuery S → ℕ} {ansChal : KeyIndQuery S → ℕ}
    (hMpShort : ∀ (mq : (MPrimGA ℓ Pt).Domain) (a : (MPrimGA ℓ Pt).Range mq),
      a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) →
      ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mq a)
    (hKiLe : ∀ kq, ansK kq ≤ ansChal kq)
    {α : Type} {oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) α} {x : α}
    (hx : x ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) oa))) :
    x ∈ supportWhere
      (ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ) ansChal))
      oa := by
  let P_sh := ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
    (ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ) ansChal)
  change x ∈ supportWhere P_sh oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff,
        Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure] at hx ⊢
      exact hx
  | query_bind t mx ih =>
      rcases t with u | (mq | kq)
      · have hL : simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (liftM ((unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)).query (.inl u)) >>= mx)) =
            (liftM ((unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec S) ansK).query (.inl u)) :
                OracleComp _ _) >>= fun v =>
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v)) := by
          rw [simulateQ_query_bind, simulateQ_bind]; rfl
        rw [hL, mem_support_bind_iff] at hx
        rcases hx with ⟨v, _, hv⟩
        change x ∈ ⋃ v', supportWhere P_sh (mx v')
        exact Set.mem_iUnion.mpr ⟨v, ih v hv⟩
      · have hL : simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (liftM ((unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)).query (.inr (.inl mq))) >>= mx)) =
            simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) >>= fun a =>
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)) := by
          rw [simulateQ_query_bind, simulateQ_bind]; rfl
        rw [hL, mem_support_bind_iff] at hx
        rcases hx with ⟨a, haSim, haRest⟩
        have hLift : ∀ {γ : Type} (p : ProbComp γ) (y : γ),
            y ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
              (liftM p : OracleComp (unifSpec + keyIndSpec S) γ)) → y ∈ support p := by
          intro γ p y hy
          rw [simulateQ_restrictAnsAt_liftM_probComp_ki] at hy
          induction p using OracleComp.inductionOn with
          | pure b => simpa using hy
          | query_bind u' k' ihp =>
              simp only [liftM_bind, mem_support_bind_iff] at hy ⊢
              rcases hy with ⟨v', _, hv'⟩
              exact ⟨v', by simp, ihp v' hv'⟩
        have hLiftIn : ∀ {γ : Type} (c : ProbComp γ) (y : γ),
            y ∈ support c →
            y ∈ support (liftM c : OracleComp (unifSpec + keyIndSpec S) γ) := by
          intro γ c y hy
          induction c using OracleComp.inductionOn with
          | pure b => simpa using hy
          | query_bind u' k' ihc =>
              simp only [mem_support_bind_iff] at hy
              rcases hy with ⟨v', _, hv'⟩
              simp only [liftM_bind, mem_support_bind_iff]
              exact ⟨v', mem_support_query _ _, ihc v' hv'⟩
        have haRaw : a ∈ support (simMPrimAdv ℓ Pt MP (keyIndSpec S) (.inr (.inl mq))) := by
          rcases mq with p | p
          · exact hLiftIn _ a (hLift _ a haSim)
          · exact hLiftIn _ a (hLift _ a haSim)
        have hSh : P_sh (.inl mq) a :=
          (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inl_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansChal mq a).mpr (hMpShort mq a haRaw)
        change x ∈ ⋃ (a' : (MPrimGA ℓ Pt + keyIndSpec S).Range (.inl mq)) (_ : P_sh (.inl mq) a'),
          supportWhere P_sh (mx a')
        exact Set.mem_iUnion₂.mpr ⟨a, hSh, ih a haRest⟩
      · have hL : simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (liftM ((unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)).query (.inr (.inr kq))) >>= mx)) =
            restrictAnsAt (spec := keyIndSpec S) ansK (.inr kq) >>= fun a =>
              simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
                (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)) := by
          rw [simulateQ_query_bind, simulateQ_bind]; rfl
        rw [hL, mem_support_bind_iff] at hx
        rcases hx with ⟨a, ha, haRest⟩
        have hShK : ShortAnsAt (keyIndSpec S) ansK kq a := by
          simp only [restrictAnsAt, support_map, Set.mem_image] at ha
          rcases ha with ⟨⟨a', ha'⟩, _, rfl⟩; exact ha'
        have hSh : P_sh (.inr kq) a :=
          (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
            (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansChal kq a).mpr
            (le_trans hShK (Nat.add_le_add_left (hKiLe kq) _))
        change x ∈ ⋃ (a' : (MPrimGA ℓ Pt + keyIndSpec S).Range (.inr kq)) (_ : P_sh (.inr kq) a'),
          supportWhere P_sh (mx a')
        exact Set.mem_iUnion₂.mpr ⟨a, hSh, ih a haRest⟩

private theorem ramRunWithin_post_of_haltsAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r} {o : Option (List Bool × RAMCfg r)},
      ramRunHaltsAt W w p T Q S ansW memOK post fuel c →
      o ∈ supportWhere (ShortAnsAt W ansW) (ramRunWithin (spec := W) w RAMMacros.none p T fuel c) →
      ∃ out c', o = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩
  | 0, _, _, hH, _ => False.elim hH
  | fuel + 1, c, o, hH, ho => by
      simp only [ramRunWithin] at ho
      rw [Computational.Proofs.WordRAM.Form1.RestrictSupport.mem_supportWhere_bind] at ho
      rcases ho with ⟨st, hst, hRest⟩
      have hstA : st ∈ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T p c) := by
        rw [Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge.supportAnsAt_eq_supportWhere]
        exact hst
      cases st with
      | fault => exact False.elim (hH.2.2.2.2.2 .fault hstA)
      | halt out c' =>
          simp only [Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure,
            Set.mem_singleton_iff] at hRest
          subst hRest
          exact ⟨out, c', rfl, (hH.2.2.2.2.2 (.halt out c') hstA).2.2.2.2⟩
      | next c' =>
          exact ramRunWithin_post_of_haltsAt (hH.2.2.2.2.2 (.next c') hstA) hRest

theorem evalRAMPhase_post_of_haltsStepAt {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} {res : List Bool × RAMSnapshot r}
    (hH : RAMPhaseHaltsStepAt W w p T Q S ansW memOK post snap bs)
    (hMem : res ∈ supportWhere (ShortAnsAt W ansW)
      (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs)) :
    post res.1 res.2 := by
  obtain ⟨c₀, hLoad, hRun⟩ := hH
  unfold evalRAMPhase ramRunPhase at hMem
  rw [hLoad] at hMem
  rw [Computational.Proofs.WordRAM.Form1.RestrictSupport.mem_supportWhere_bind] at hMem
  rcases hMem with ⟨o, ho, hRes⟩
  obtain ⟨out, c', rfl, hP⟩ := ramRunWithin_post_of_haltsAt hRun ho
  simp only [Computational.Proofs.WordRAM.Form1.RestrictSupport.supportWhere_pure,
    Set.mem_singleton_iff] at hRes
  subst hRes; exact hP

theorem stepFuel_bhGame_two_le_loc {S : Setup} {ℓ : ℕ} (w tStep f0 f1 nIO : ℕ)
    (gq : (BhGA S ℓ).Domain) (hlen : (BitCodec.encode gq).length ≤ nIO) :
    stepFuel w tStep [f0, f1] (bhGame S ℓ) gq ≤
      (if bhQueryKind gq = 1 then f1 else f0) + ramKindIO w nIO := by
  unfold stepFuel
  refine (min_le_right _ _).trans ?_
  have hio : _root_.MainSecurity.runnerIOK * (((bhGame S ℓ).encQ gq).length / w + 1) ≤ ramKindIO w nIO := by
    unfold ramKindIO
    exact Nat.mul_le_mul_left _root_.MainSecurity.runnerIOK
      (Nat.add_le_add_right (Nat.div_le_div_right hlen) 1)
  have hk : (bhGame S ℓ).kind gq = (bhQueryKind gq).val := rfl
  rw [hk]
  rcases hq : bhQueryKind gq with ⟨k, hklt⟩
  rcases k with _ | ⟨_ | _⟩
  · have hne : (⟨0, hklt⟩ : Fin 2) ≠ 1 := by intro h; injection h with h'; omega
    simp only [hne, ↓reduceIte]
    exact Nat.add_le_add_left hio f0
  · have heq : (⟨1, hklt⟩ : Fin 2) = 1 := rfl
    simp only [heq, ↓reduceIte]
    exact Nat.add_le_add_left hio f1
  · omega

theorem mem_gsupp_of_answersIn_loc {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (impl : QueryImpl (unifSpec + wireSpec I) (OracleComp T'))
    (A : AnsPred I) (hA : Computational.Proofs.WordRAM.Compile.Guard.AnswersIn impl A)
    {α : Type} (oa : OracleComp (unifSpec + wireSpec I) α) (v : α)
    (hv : v ∈ support (simulateQ impl oa)) :
    v ∈ gsupp I A oa := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
      subst hv; simp [gsupp]
  | query_bind q mx ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        mem_support_bind_iff] at hv
      rcases hv with ⟨a, ha, hmx⟩
      have hG := ih a hmx
      simp only [gsupp, Set.mem_ofPred_eq] at hG
      rcases q with u | ⟨g, x⟩
      · simp only [gsupp, Set.mem_ofPred_eq,
          Computational.Proofs.WordRAM.Compile.CompileSim.run_simulateQ_ansGuard_inl,
          mem_support_bind_iff]
        exact ⟨a, mem_support_query _ _, hG⟩
      · have hAg : A g x a := hA g x a ha
        simp only [gsupp, Set.mem_ofPred_eq,
          Computational.Proofs.WordRAM.Compile.CompileSim.run_simulateQ_ansGuard_inr,
          mem_support_bind_iff]
        exact ⟨a, mem_support_query _ _, by simpa [hAg] using hG⟩

theorem isRight_bound_of_bhTargetAdvPerInstanceBounded_loc {S : Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hBh : Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.HaltedTargetAdvPerInstanceBounded
      B_A b qStart qs) :
    B_A.IsQueryBoundP (fun q => q.isRight = true)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) := by
  have hSum : ∀ {P₁ P₂ : (unifSpec + BhG S ℓ).Domain → Prop} [DecidablePred P₁] [DecidablePred P₂]
      {n₁ n₂ : ℕ} (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
      oa.IsQueryBoundP P₁ n₁ → oa.IsQueryBoundP P₂ n₂ →
      oa.IsQueryBoundP (fun q => P₁ q ∨ P₂ q) (n₁ + n₂) := by
    intro P₁ P₂ _ _ n₁ n₂ oa h1 h2
    induction oa using OracleComp.inductionOn generalizing n₁ n₂ with
    | pure _ => simp
    | query_bind q mx ih =>
        rw [isQueryBoundP_query_bind_iff] at h1 h2 ⊢
        by_cases hp1 : P₁ q
        · have hn1 : 0 < n₁ := h1.1.resolve_left (not_not.mpr hp1)
          by_cases hp2 : P₂ q
          · have hn2 : 0 < n₂ := h2.1.resolve_left (not_not.mpr hp2)
            refine ⟨Or.inr (by omega), fun v => ?_⟩
            have h1v := h1.2 v; simp only [hp1, ↓reduceIte] at h1v
            have h2v := h2.2 v; simp only [hp2, ↓reduceIte] at h2v
            simp only [Or.inl hp1, ↓reduceIte]
            exact (ih v h1v h2v).mono (by omega)
          · refine ⟨Or.inr (by omega), fun v => ?_⟩
            have h1v := h1.2 v; simp only [hp1, ↓reduceIte] at h1v
            have h2v := h2.2 v; simp only [hp2, ↓reduceIte] at h2v
            simp only [Or.inl hp1, ↓reduceIte]
            exact (ih v h1v h2v).mono (by omega)
        · by_cases hp2 : P₂ q
          · have hn2 : 0 < n₂ := h2.1.resolve_left (not_not.mpr hp2)
            refine ⟨Or.inr (by omega), fun v => ?_⟩
            have h1v := h1.2 v; simp only [hp1, ↓reduceIte] at h1v
            have h2v := h2.2 v; simp only [hp2, ↓reduceIte] at h2v
            simp only [Or.inr hp2, ↓reduceIte]
            exact (ih v h1v h2v).mono (by omega)
          · refine ⟨Or.inl (fun h => h.elim hp1 hp2), fun v => ?_⟩
            have h1v := h1.2 v; simp only [hp1, ↓reduceIte] at h1v
            have h2v := h2.2 v; simp only [hp2, ↓reduceIte] at h2v
            have hnot : ¬ (P₁ q ∨ P₂ q) := fun h => h.elim hp1 hp2
            simp only [hnot, ↓reduceIte]
            exact ih v h1v h2v
  have h12 := hSum B_A hBh.2.2.2.1 hBh.2.2.2.2.2.2.1
  have h123 := hSum B_A h12 hBh.2.2.2.2.2.2.2.1
  have hMono : ∀ {P : (unifSpec + BhG S ℓ).Domain → Prop} [DecidablePred P]
      {n : ℕ} (oa : OracleComp (unifSpec + BhG S ℓ) Bool),
      (∀ q, q.isRight = true → P q) → oa.IsQueryBoundP P n →
      oa.IsQueryBoundP (fun q => q.isRight = true) n := by
    intro P _ n oa hImp h
    induction oa using OracleComp.inductionOn generalizing n with
    | pure _ => simp
    | query_bind q mx ih =>
        rw [isQueryBoundP_query_bind_iff] at h ⊢
        by_cases hr : q.isRight = true
        · have hp : P q := hImp q hr
          refine ⟨Or.inr (h.1.resolve_left (not_not.mpr hp)), fun v => ?_⟩
          have hv := h.2 v; simp only [hp, ↓reduceIte] at hv
          simp only [hr, ↓reduceIte]; exact ih v hv
        · refine ⟨Or.inl hr, fun v => ?_⟩
          have hv := h.2 v
          simp only [hr]
          by_cases hp : P q
          · simp only [hp, ↓reduceIte] at hv; exact (ih v hv).mono (Nat.sub_le _ _)
          · simp only [hp, ↓reduceIte] at hv; exact ih v hv
  refine hMono B_A (fun q hq => ?_) h123
  rcases q with u | ((kq | cq) | sm)
  · simp at hq
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr rfl


end PrologueAndChain

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase
