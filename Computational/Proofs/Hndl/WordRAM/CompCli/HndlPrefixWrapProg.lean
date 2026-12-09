/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlBhAnsBudget appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile -- proof-setup: allow-public-import HndlPrefixCompiledPack and hndlPrefixTransducer appear in public defs/theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard -- proof-setup: allow-public-import wrapSessFsGuardProg, hndlPrefixPrePrologue, RAMDataFits appear in public defs/theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec -- proof-setup: allow-public-import trackCorrFlag, SmFsGuardedShort, isSessDomain, isNonCorrSessDomain appear in public theorem signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh -- proof-setup: allow-public-import revDhPreProg, revDhPostProg, extractDhSecretsResp appear in public defs/theorems
public import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets -- proof-setup: allow-public-import proj8, shiftLift8, liftRegs8, s7 appear in public defs/theorems
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink -- proof-setup: allow-public-import SessHonestAns appears in public FlatModelNoAbortPred signature
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap -- proof-setup: allow-public-import wrapHaltCap2, liftRegs4, proj4 appear in public defs
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore -- proof-setup: allow-public-import RAMPhaseHaltsFlat appears in public spec_parts signature
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel -- proof-setup: allow-public-import flatModelDispR, flatR2QBufOK appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst -- proof-setup: allow-public-import MPrimSessHonestBoth appears in public honest evalRAMPhase transport
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem -- proof-setup: allow-public-import FlatModelNoAbortPred appears in public theorem signature
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer2BitsTight appears in public static bounds
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSim2
import Computational.Proofs.WordRAM.Compile.Compiled
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Compile.TwoStage
import Computational.Proofs.WordRAM.Compile.WireBridge
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Form1.LiftModelCaps
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.LiftCompileJ
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.WireBijIso
import Computational.Proofs.WordRAM.Session.WireTransport
import Mathlib.Tactic.Ring

/-!
# HNDL Two-Stage Prefix Wrapper Program, `FlatCliSpec` Phase Pack & `FlatModelNoAbortPred` (`HndlPrefixWrapProg`)

Wraps `wrapHaltCap2 ℓ (hndlPrefixTransducer ...)` (`r = 20`) into `hndlPrefixWrapTransducer`
(`r = 28 ≤ 256`) using 8 fresh scratch registers `s0..s7`:

* `initP`, `chDoneP`, `resumeP`, `finishP`: pure register embedding `liftRegs8` (0 extra steps,
  preserving `RAMDataFits w` and persistent FS-latch register `s7`).
* `handlePreP`: prepends the 12-instruction `hndlPrefixPrePrologue` and appends
  `liftRegs4 (revDhPreProg ...)`, dispatching `.inl (.inl .revealDhSecrets)` to `revDhPreProg` and
  all other queries (including `SM.corr` on non-target sessions) to `shiftLift8 12 Rw0.handlePreP`.
* `handlePostP`: `wrapSessFsGuardProg w Rw0.handlePostP (liftRegs4 (revDhPostProg ...))` —
  13-instruction Stage-2 prologue (resets per-call `s6 := 0`, preserves persistent `s7`, dispatches
  `.revealDhSecrets` to `revDhPostProg`) + FS-guarded body with per-query 70-instruction trampolines
  that enforce the real Forward-Secrecy latch (`s7 := 1` iff an `SM.corr` query on the external
  session returns `some _`, synthesizing `none` for any subsequent non-corr `SessGA` query!) and
  the Catch-C ≤1 `SessGA` query guard.

Exports:
1. `hndlPrefixWrap_stepFuel` & `hndlPrefixWrap_static_bounds`: `r ≤ 256`,
   `relocTransducer2BitsTight ≤ 1_600_000_000`, `sumLen ≤ 2_470_000`, `flatModelDispR ≤ 22`, and
   exact `stepFuel` shifts/bounds.
2. `hndlPrefixWrap_spec_parts`: all 6 `RAMPhaseHaltsFlat` + `RAMPhaseCanonQueriesWhere` obligations
   for `FlatCliSpec` at `qPredSess := fun _ => True` and `ansG1 := hndlBhAnsBudget`.
3. `hndlPrefixWrap_honest_phases` & `hndlPrefixWrap_noAbortPred`: `FlatModelNoAbortPred` at
   `ansPred := SessHonestAns ℓ`, plus exact per-phase `MPrimSessHonestBoth ℓ` `evalRAMPhase`
   transport equalities (including `s7`-tracked `trackCorrFlag` transport for `HndlPrefixWrapCoup`).
4. `hndlPrefixWrap_handlePost_smFsGuardedShort`: unconditional `SmFsGuardedShort` on `handlePostP`
   for `MultiSessLift` (`guardPostCorrSm` transplant).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits GameWireCodec LawfulBitCodec OracleRangeCodec RAMBinOp
  RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep RAMWordWindow ShortAnsAt TwoStageRAMTransducer ansBudgetSum
  evalRAMPhase natFieldBits natToBits packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost
  ramLoad ramProgramBits ramQueryPreOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt runnerIOK stepFuel supportAnsAt unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (RAMKindBudget2 RAMWidthOK ramKindIO)
open _root_.ReductionDsl (Comp Env Iface TwoStageCostedReduction Ty atomicE2EOps atomicPureOps
  atomicSig e2eSessionTargetIface)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open CryptoVerification.E2E (bhKindCounts bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessGA mprimAnsBudget
  sessionGameAnsBound sessionIOBound simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs PrefixCtx SessG bhGame modelCls
  prefixWire)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted_queries_le)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (bhAnsBudgetTight_le_hndlBhAnsBudget
  hndlBhAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile (HndlPrefixCompiledPack
  hndlPrefixDelta hndlPrefixInv1 hndlPrefixInv2 hndlPrefixInvP
  hndlPrefixReach1 hndlPrefixReach2 hndlPrefixReachP hndlPrefixTransducer hndlPrefixInv1_step_down
  hndlPrefixInv2_step_down hndlPrefixReach1_step_down hndlPrefixReach2_step_down)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFinishBounds (hndlPrefixRedGuarded
  hndlPrefixRedGuarded_guardedCompile_15_eq hndlPrefixRedGuarded_handlePost_congr)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuard (RAMDataFits fsTrampStride
  hndlPrefixPostPrologue hndlPrefixPrePrologue hndlPrefixPrePrologue_length qCountAux
  qCountAux_eq_advQuerySitesAux ramDataFits_empty ramDataFits_ramLoad ramDataFits_ramStepWithin
  relocPhaseBitsTight_wrapPre_le relocPhaseBitsTight_wrapSessFsGuardProg_le wrapSessFsGuardProg
  wrapSessFsGuardProg_length)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixFsGuardExec (SmFsGuardedShort
  hndlPrefixPostPrologue_dispatch hndlPrefixPrePrologue_dispatch isNonCorrSessDomain isRevDhBh
  isRevDhBh_eq_true_iff isSessDomain smFsGuardedShort_pure
  trackCorrFlag trackCorrFlag_map wrapSessFsGuardProg_getElem?_prol wrapSessFsGuardProg_getElem?_rev
  wrapSessFsGuard_evalRAMPhase_haltsFlat_and_canon wrapSessFsGuard_evalRAMPhase_honest_exact
  wrapSessFsGuard_evalRAMPhase_honest_support wrapSessFsGuard_evalRAMPhase_smFsGuardedShort)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixRevDh (extractDhSecretsResp
  revDhPostProg revDhPostProg_spec revDhPostProg_static revDhPreProg revDhPreProg_spec
  revDhPreProg_static)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (CfgLiftRel advHaltSitesAux_append
  advHaltSitesAux_len_shift advQuerySitesAux_append advQuerySitesAux_len_shift emb8
  liftRegs8 liftRegs8_relocPhaseBitsTight_le natFieldBits_add_le
  prepend_shiftLift8_relocPhaseBitsTight_le proj8 proj8Data proj8Data_set_emb8 proj8Data_set_hi
  proj8_empty s0 s1 s2 s3 s4 s6 s7 shiftLift8 shiftLift8_haltSites_len
  shiftLift8_length shiftLift8_querySites_len shiftLiftInstr8)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR Comp.inlR_eval TEmbed liftC withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (Inv1N Inv2N)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG phaseOKG_coup)
open Computational.Proofs.WordRAM.Compile.Compiled (gsupp_of_simulateQ)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp numRegs regHp wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax InOK InvN LayoutOK regSt)
open Computational.Proofs.WordRAM.Compile.Prims (Repr_stable)
open Computational.Proofs.WordRAM.Compile.ReSamp (queries_reSampC reSampC reSampR2)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight isBhDlOrIj restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompLinearReloc
  (haltedPrefixGuarded_raw_len_and_descBits)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (prefPhaseQuerySum progQueryCount)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (PreRelCanon
  RAMPhaseMPrimCountAt answersIn_restrictHonest_comp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB
  compNat_inOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
  (guardPurePrefixRed2 haltedPurePrefixRed2Guarded qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose (flatPrefixQBufOK2)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos modelTblOK_modelRawTbl)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR fwdU_e2eSessionTargetIfaceR_wQ liftPureRed2 prefixLiftIface prefixWireBij)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink (MPrimSessHonest
  SessHonestAns)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (encode_bhRange_pos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl_eval)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_mPrimG_domain)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap (emb4 evalRAMPhase_liftRegs4
  liftRegs4 liftRegs4_haltSites_len liftRegs4_instrSum liftRegs4_length liftRegs4_querySites_len
  liftRegs4_phaseHaltsFlat_and_canon proj4 proj4Data proj4_empty wrapHaltCap2
  wrapHaltCapByTag_phaseHaltsFlat_and_honest wrapHaltCapByTag_querySites_len
  wrapHaltCapConst_phaseHaltsFlat_and_honest)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueCore (RAMPhaseHaltsFlat
  ramRunHaltsFlat ramRunHaltsFlat_mono)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModel (flatModelDispR
  flatR2QBufOK)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelInst (MPrimSessHonestBoth
  advDispFuel_le_of_len_le bhGA_encode_cons bhGA_encode_sigma_eq
  evalRAMPhase_noInr_support_subset_honest mprimSessHonestBoth_imp_honest
  mprimSessHonestBoth_imp_short post_of_stepAt_evalRAMPhase ramPhaseCanonQueriesWhere_mono
  ramPhaseHaltsStepAt_mono_S_mem ramRunHaltsFlat_mono_Q stepFuel_le_kindMax
  stepFuel_wrapHaltCap2_post stepFuel_wrapHaltCap2_pre support_restrictAnsPred_mono
  support_simMPrimAdv_restrictAnsPred_subset_supportHonest)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatSessionPrologueModelSem (FlatModelNoAbortPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocPhaseBitsTight
  relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.LiftModelCaps (fwdU_withOpQ_isQueryBoundP_zero
  liftC_queries_wOrig wOrig)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (wQ)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_sessG_domain)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt packBits_length)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (natFieldBits_le_of_lt_pow)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest specHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireTransport (evalRAMPhase_transport)

/-! ## §1. Wrapper Program Definitions & Tight Static Relocation / Fuel Bounds -/

section ProgramDefs

/-- Per-query extra amortized time slack `Δp` added by the FS-guard trampoline (`≤ nIO + 120`,
with `16 + Δp = nIO + 136` dominating both Stage-1's `+32` and Stage-2's `+16 + nIO + 83`). -/
@[expose] def hndlPrefixWrapDelta (ℓ qep n : ℕ) : ℕ :=
  sessionIOBound ℓ qep n + 120

/-- Per-phase `stepFuel` padding for `handlePostP` so `10 * stepFuel Rw0.tPost + nIO + 120 ≤ stepFuel Rw.tPost`
holds uniformly for every query `gq` with `(BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n`.
Note that `Rw.tPost` / `Rw.tPostK` do NOT appear in `flatCliTotalTime` (only actual halted `tU` does!). -/
@[expose] def hndlPrefixPostFuelPad (ℓ qep w n : ℕ) : ℕ :=
  10 * runnerIOK * (sessionIOBound ℓ qep n / w + 1) + sessionIOBound ℓ qep n + 120

/-- Wrapped HNDL 2-stage prefix transducer `Rw_hndl` (`r = numRegs + 4 + 8 = 28 ≤ 256`). -/
@[expose] def hndlPrefixWrapTransducer {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) : TwoStageRAMTransducer :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Rw0 := wrapHaltCap2 ℓ R
  let nIO := sessionIOBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let postPad := hndlPrefixPostFuelPad ℓ qep w n
  let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
  let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
  { r := Rw0.r + 8
    initP := liftRegs8 Rw0.initP
    handlePreP :=
      hndlPrefixPrePrologue (12 + Rw0.handlePreP.length) ++
      shiftLift8 12 Rw0.handlePreP ++
      shiftLift8 (12 + Rw0.handlePreP.length) preRev
    chDoneP := liftRegs8 Rw0.chDoneP
    resumeP := liftRegs8 Rw0.resumeP
    handlePostP := wrapSessFsGuardProg w Rw0.handlePostP postRev
    finishP := liftRegs8 Rw0.finishP
    tInit := Rw0.tInit
    tPre := Rw0.tPre + 16
    tPreK := Rw0.tPreK.map (· + 16)
    tCD := Rw0.tCD
    tRes := Rw0.tRes
    tPost := 10 * Rw0.tPost + postPad
    tPostK := Rw0.tPostK.map (fun t => 10 * t + postPad)
    tFin := Rw0.tFin }

/-- Combined snapshot projection from `Rw_hndl.r = r + 4 + 8` to inner `r`. -/
@[expose] def proj12 {r : ℕ} (s : RAMSnapshot (r + 4 + 8)) : RAMSnapshot r :=
  proj4 (proj8 s)

theorem proj12_empty (r : ℕ) : proj12 (RAMSnapshot.empty (r + 4 + 8)) = RAMSnapshot.empty r := rfl

private theorem map_proj12_eq {ι ι' : Type} {W : OracleSpec ι} {W' : OracleSpec ι'} {r : ℕ}
    (impl : QueryImpl (unifSpec + W) (OracleComp (unifSpec + W')))
    (X : OracleComp (unifSpec + W) (List Bool × RAMSnapshot (r + 4 + 8)))
    (Y : OracleComp (unifSpec + W) (List Bool × RAMSnapshot (r + 4)))
    (Z : OracleComp (unifSpec + W) (List Bool × RAMSnapshot r))
    (h8 : simulateQ impl (Prod.map id proj8 <$> X) = simulateQ impl Y)
    (h4 : simulateQ impl (Prod.map id proj4 <$> Y) = simulateQ impl Z) :
    simulateQ impl (Prod.map id proj12 <$> X) = simulateQ impl Z := by
  have hComp : Prod.map id (proj12 (r := r)) <$> X =
      Prod.map id (proj4 (r := r)) <$> (Prod.map id (proj8 (r := r + 4)) <$> X) := by
    rw [Functor.map_map]; rfl
  rw [hComp, simulateQ_map, h8, ← simulateQ_map, h4]

private theorem list_getElem?_append3_mid {α : Type} (a b c : List α) (j : ℕ) (hj : j < b.length) :
    (a ++ b ++ c)[j + a.length]? = b[j]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_right,
    List.getElem?_append_left hj]

private theorem list_getElem?_append3_right {α : Type} (a b c : List α) (j : ℕ) :
    (a ++ b ++ c)[j + (a.length + b.length)]? = c[j]? := by
  rw [List.getElem?_append_right (by simp [List.length_append]),
    List.length_append, Nat.add_sub_cancel_right]

private theorem map_simulateQ_restrictAnsPred_eq_pure {ι : Type} {W : OracleSpec ι}
    {P : (q : W.Domain) → W.Range q → Prop} {α β : Type} (f : α → β)
    (X : OracleComp (unifSpec + W) α) (b : β)
    (h : simulateQ (restrictAnsPred (spec := W) P) (f <$> X) = pure b) :
    ∃ a, X = pure a ∧ f a = b := by
  induction X using OracleComp.inductionOn with
  | pure a =>
      rw [map_pure, simulateQ_pure] at h
      cases h
      exact ⟨a, rfl, rfl⟩
  | query_bind q mx _ =>
      exfalso
      rw [map_bind, simulateQ_bind, simulateQ_query] at h
      rcases q with u | wq <;>
        simp only [restrictAnsPred, map_eq_bind_pure_comp, bind_assoc] at h <;>
        cases h

@[simp] theorem proj12_touched {r : ℕ} (s : RAMSnapshot (r + 4 + 8)) :
    (proj12 s).touched = s.touched := rfl

theorem flatPrefixQBufOK2_imp_r2 {Pt : Type} [BitCodec Pt] (ℓ nIO : ℕ)
    {rl : ℕ} {bs : List Bool} (h : flatPrefixQBufOK2 Pt ℓ nIO rl bs) :
    flatR2QBufOK Pt ℓ nIO (fun _ => True) true rl bs := by
  rcases h with h1 | ⟨sq, hLen, hRl, hBs⟩
  · exact Or.inl h1
  · exact Or.inr ⟨rfl, sq, trivial, hLen, hRl, hBs⟩

theorem flatPrefixQBufOK1_imp_r2 {Pt : Type} [BitCodec Pt] (ℓ nIO : ℕ)
    (allowSess : Bool) {rl : ℕ} {bs : List Bool}
    (h : Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose.flatPrefixQBufOK1 Pt ℓ rl bs) :
    flatR2QBufOK Pt ℓ nIO (fun _ => True) allowSess rl bs :=
  Or.inl h

/-! ### Static Relocation, Query-Site Count, Dispatch & Fuel-Shift Bounds -/

/-- Exact `stepFuel` shift for `handlePreP` and 10×+padding ceiling for `handlePostP`
(zero extra hypotheses!). -/
theorem hndlPrefixWrap_stepFuel {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (game : GameWireCodec (BhGA S ℓ)) (gq : (BhGA S ℓ).Domain) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let Rw0 := wrapHaltCap2 ℓ R
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let nIO := sessionIOBound ℓ qep n
    stepFuel w Rw.tPre Rw.tPreK game gq = stepFuel w R.tPre R.tPreK game gq + 32 ∧
    stepFuel w R.tPost R.tPostK game gq + 16 ≤ stepFuel w Rw.tPost Rw.tPostK game gq ∧
    ((game.encQ gq).length ≤ nIO →
      10 * stepFuel w Rw0.tPost Rw0.tPostK game gq + nIO + 120 ≤ stepFuel w Rw.tPost Rw.tPostK game gq) := by
  intro R Rw0 Rw nIO
  have hGetDMap : ∀ (f : ℕ → ℕ) (l : List ℕ) (i df : ℕ),
      (l.map f).getD i (f df) = f (l.getD i df) := by
    intro f l
    induction l with
    | nil => intro _ _; simp
    | cons x xs ih =>
        intro i df
        cases i with
        | zero => simp
        | succ i' => simp only [List.map_cons, List.getD_cons_succ]; exact ih i' df
  have hPreEq : stepFuel w Rw.tPre Rw.tPreK game gq = stepFuel w R.tPre R.tPreK game gq + 32 := by
    have h1 : stepFuel w (Rw0.tPre + 16) (Rw0.tPreK.map (· + 16)) game gq =
        stepFuel w Rw0.tPre Rw0.tPreK game gq + 16 := by
      unfold stepFuel
      cases hK : Rw0.tPreK with
      | nil => rfl
      | cons hd tl =>
          have hG := hGetDMap (· + 16) (hd :: tl) (game.kind gq) Rw0.tPre
          simp only [List.map_cons] at hG ⊢
          rw [hG]; omega
    have h2 := stepFuel_wrapHaltCap2_pre ℓ w R game gq
    change stepFuel w (Rw0.tPre + 16) (Rw0.tPreK.map (· + 16)) game gq = _
    rw [h1, h2]
  have hPostLe : ∀ (L : ℕ), (game.encQ gq).length ≤ L →
      let postPad := hndlPrefixPostFuelPad ℓ qep w n
      let io := runnerIOK * ((game.encQ gq).length / w + 1)
      (L ≤ nIO → 10 * stepFuel w Rw0.tPost Rw0.tPostK game gq + nIO + 120 ≤
        stepFuel w Rw.tPost Rw.tPostK game gq) := by
    intro L hLE postPad io hLnIO
    have hDiv : (game.encQ gq).length / w ≤ nIO / w := Nat.div_le_div_right (hLE.trans hLnIO)
    have hIO : io ≤ runnerIOK * (nIO / w + 1) :=
      Nat.mul_le_mul_left runnerIOK (Nat.add_le_add_right hDiv 1)
    have hPadGe : 10 * io + nIO + 120 ≤ postPad := by
      have h10 : 10 * io ≤ 10 * (runnerIOK * (nIO / w + 1)) := Nat.mul_le_mul_left 10 hIO
      have hAssoc : 10 * (runnerIOK * (nIO / w + 1)) = 10 * runnerIOK * (nIO / w + 1) := by ring
      change 10 * io + nIO + 120 ≤ 10 * runnerIOK * (nIO / w + 1) + nIO + 120
      omega
    change _ ≤ stepFuel w (10 * Rw0.tPost + postPad) (Rw0.tPostK.map (fun t => 10 * t + postPad)) game gq
    unfold stepFuel
    cases hK : Rw0.tPostK with
    | nil =>
        simp only [List.map_nil]
        generalize Rw0.tPost = a
        clear * - hPadGe; omega
    | cons hd tl =>
        have hG := hGetDMap (fun t => 10 * t + postPad) (hd :: tl) (game.kind gq) Rw0.tPost
        simp only [List.map_cons] at hG ⊢
        rw [hG]
        change 10 * min Rw0.tPost ((hd :: tl).getD (game.kind gq) Rw0.tPost + io) + nIO + 120 ≤
          min (10 * Rw0.tPost + postPad) (10 * (hd :: tl).getD (game.kind gq) Rw0.tPost + postPad + io)
        generalize Rw0.tPost = a
        generalize (hd :: tl).getD (game.kind gq) a = b
        clear * - hPadGe; omega
  have hPostRevLe : stepFuel w R.tPost R.tPostK game gq + 16 ≤ stepFuel w Rw.tPost Rw.tPostK game gq := by
    have h2 := stepFuel_wrapHaltCap2_post ℓ w R game gq
    rw [← h2]
    let postPad := hndlPrefixPostFuelPad ℓ qep w n
    change stepFuel w Rw0.tPost Rw0.tPostK game gq ≤
      stepFuel w (10 * Rw0.tPost + postPad) (Rw0.tPostK.map (fun t => 10 * t + postPad)) game gq
    unfold stepFuel
    cases hK : Rw0.tPostK with
    | nil => simp only [List.map_nil]; generalize Rw0.tPost = a; omega
    | cons hd tl =>
        have hG := hGetDMap (fun t => 10 * t + postPad) (hd :: tl) (game.kind gq) Rw0.tPost
        simp only [List.map_cons] at hG ⊢
        rw [hG]
        generalize Rw0.tPost = a
        generalize (hd :: tl).getD (game.kind gq) a = b
        omega
  exact ⟨hPreEq, hPostRevLe, fun hL => hPostLe nIO hL le_rfl⟩

/-- Bound `qCountAux (wrapHaltCap2 ℓ (hndlPrefixTransducer ...)).handlePostP ≤ 2012` without
modifying `HndlPrefixFinishBounds` or `HndlPrefixDslCompile`. -/
private theorem hndlPrefixWrap0_handlePost_qCount_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (hLam : MP.sp.lam = 0)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (CryptoVerification.E2E.RAM.modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        CryptoVerification.E2E.RAM.modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    qCountAux (wrapHaltCap2 ℓ R).handlePostP ≤ 2012 := by
  rcases MP with ⟨P, ⟨C, K, Dh, encPt, encT, decT, lam⟩⟩
  dsimp only at hLam; subst hLam
  let MP : ModelPrimArgs ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
  intro R
  have hQS : ∀ {r : ℕ} (pc : ℕ) (xs : List (RAMInstr r)),
      (advQuerySitesAux pc xs).length = progQueryCount xs := by
    intro r pc xs
    induction xs generalizing pc with
    | nil => rfl
    | cons i tl ih =>
        cases i <;> simp [progQueryCount, advQuerySitesAux, List.countP_cons,
          Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isQueryInstr, ih]
  rw [qCountAux_eq_advQuerySitesAux 0]
  change (advQuerySitesAux 0 (Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixWrap.wrapHaltCapByTag
      (2 ^ 17) (18 * ℓ + 2 ^ 26) R.handlePostP)).length ≤ 2012
  rw [wrapHaltCapByTag_querySites_len, hQS]
  let twoOps := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.compTwoOpsInst ℓ Pt w hWin
  let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let xPO := Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile.hndlPrefixXPO S ℓ MP qep n b qStart qs k
  let xF := Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile.hndlPrefixXF S ℓ qep b qStart qs
  let nIO := sessionIOBound ℓ qep n
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
  let rc := Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile.hndlPrefixRC2
    S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let a₁ := Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 rc.pre Rp'.handlePre
  let a₂ := Computational.Proofs.WordRAM.Compile.CompileRed.phaseFuel 35 rc.post Rp'.handlePost
  let b₁ := rc.pre.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.pre.tSuf + 1
  let b₂ := rc.post.tPre + (35 * (122 * 1690) + (98 * nIO + 10 * w + 1600000)) + rc.post.tSuf + 1
  have hCls := haltedPrefixGuarded_raw_len_and_descBits S ℓ P C K qep
    decT encT Dh encPt hLaw hPtW hP hSpqr b qStart qs w n hWin hW
    k hk xPO xPO xF a₁ b₁ a₂ b₂
  obtain ⟨_, _, _, _, ⟨_, _, _, hQSumC, _, _⟩⟩ := hCls
  obtain ⟨_, _, _, _, hP5Eq⟩ :=
    hndlPrefixRedGuarded_guardedCompile_15_eq S ℓ MP qep w n hWin b qStart qDR qInst k
      twoOps qcs xPO xPO xF
  unfold prefPhaseQuerySum at hQSumC
  dsimp only [Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels2,
    Computational.Proofs.WordRAM.Compile.CompileSim2.compileRed2B,
    Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage] at hQSumC
  dsimp only [R, hndlPrefixTransducer, Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixDslCompile.hndlPrefixRC2,
    Computational.Proofs.WordRAM.Form1.KindFuel.withKindFuels2,
    Computational.Proofs.WordRAM.Compile.CompileSim2.compileRed2B,
    Computational.Proofs.WordRAM.Compile.TwoStage.mkTwoStage]
  rw [hP5Eq]
  dsimp only [MP, twoOps, qcs, qDR, qInst, xPO, xF] at hQSumC ⊢
  omega

/-- Static relocation, register-count, code-length, and dispatch-depth bounds for
`hndlPrefixWrapTransducer`. -/
theorem hndlPrefixWrap_static_bounds {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (hLam : MP.sp.lam = 0)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (CryptoVerification.E2E.RAM.modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        CryptoVerification.E2E.RAM.modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    {k : ℕ} (hk : k < qStart)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    Rw.r ≤ 256 ∧
    relocTransducer2BitsTight Rw ≤ 1600000000 ∧
    Rw.initP.length + Rw.handlePreP.length + Rw.chDoneP.length +
      Rw.resumeP.length + Rw.handlePostP.length + Rw.finishP.length ≤ 2470000 ∧
    flatModelDispR Rw ≤ 22 := by
  intro Rw
  obtain ⟨_, _, _, hReloc0, hLen0⟩ := pack.hStatic
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Rw0 := wrapHaltCap2 ℓ R
  let nIO := sessionIOBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  change relocTransducer2BitsTight Rw0 ≤ 1400000000 at hReloc0
  change Rw0.initP.length + Rw0.handlePreP.length + Rw0.chDoneP.length +
    Rw0.resumeP.length + Rw0.handlePostP.length + Rw0.finishP.length ≤ 2320000 at hLen0
  have hw192 : w ≤ 192 := hWin.2
  have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
  have hSR_192 : pack.S_R < 2 ^ 192 := lt_of_lt_of_le pack.hFitsSR hPow192
  have hFB_193 : compNatFB nIO < 2 ^ 193 := by
    have h1 := pack.hHB_le
    change nIO + 8 < 2 ^ 193
    change nIO + 756000016 ≤ pack.S_R at h1
    omega
  have hnDh_193 : nDh < 2 ^ 193 := by
    have h1 := pack.hHB_le
    change nIO + 756000016 ≤ pack.S_R at h1
    have h2 : nDh ≤ nIO := by dsimp [nDh, nIO]; omega
    omega
  have hPreRevSt := revDhPreProg_static S ℓ w Pt (compNatFB nIO) nDh hw192 hFB_193 hnDh_193
  have hPostRevSt := revDhPostProg_static S ℓ w Pt (compNatFB nIO) nDh hw192 hFB_193 hnDh_193
  have hRw0r20 : Rw0.r ≤ 248 := by
    have : Rw0.r = numRegs + 4 := rfl
    have : numRegs = 16 := rfl
    omega
  have hRwr : Rw.r ≤ 256 := by
    change Rw0.r + 8 ≤ 256; omega
  let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
  let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
  have hPreRevLen : preRev.length ≤ 2000 :=
    (liftRegs4_length (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)).trans_le hPreRevSt.1
  have hPreRevQ : (advQuerySitesAux 0 preRev).length = 0 :=
    (liftRegs4_querySites_len 0 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)).trans hPreRevSt.2.2.1
  have hPreRevH : (advHaltSitesAux 0 preRev).length = 1 :=
    (liftRegs4_haltSites_len 0 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)).trans hPreRevSt.2.2.2.1
  have hPostRevLen : postRev.length ≤ 2000 :=
    (liftRegs4_length (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)).trans_le hPostRevSt.1
  have hPostRevQ : (advQuerySitesAux 0 postRev).length = 0 :=
    (liftRegs4_querySites_len 0 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)).trans hPostRevSt.2.2.1
  have hPostRevH : (advHaltSitesAux 0 postRev).length = 1 :=
    (liftRegs4_haltSites_len 0 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)).trans hPostRevSt.2.2.2.1
  have hQPostCap : qCountAux Rw0.handlePostP ≤ 2012 :=
    hndlPrefixWrap0_handlePost_qCount_le S ℓ MP hLam qep w n hWin hLaw hPtW hP hSpqr b qStart qs hW hk
  have hSumLen :
      Rw.initP.length + Rw.handlePreP.length + Rw.chDoneP.length +
        Rw.resumeP.length + Rw.handlePostP.length + Rw.finishP.length ≤ 2470000 := by
    have hIL : Rw.initP.length = Rw0.initP.length := shiftLift8_length 0 Rw0.initP
    have hCDL : Rw.chDoneP.length = Rw0.chDoneP.length := shiftLift8_length 0 Rw0.chDoneP
    have hResL : Rw.resumeP.length = Rw0.resumeP.length := shiftLift8_length 0 Rw0.resumeP
    have hFinL : Rw.finishP.length = Rw0.finishP.length := shiftLift8_length 0 Rw0.finishP
    have hPreL : Rw.handlePreP.length = 12 + Rw0.handlePreP.length + preRev.length := by
      change (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length) ++
        shiftLift8 12 Rw0.handlePreP ++ shiftLift8 (12 + Rw0.handlePreP.length) preRev).length = _
      rw [List.length_append, List.length_append, hndlPrefixPrePrologue_length, shiftLift8_length, shiftLift8_length]
    have hPostL : Rw.handlePostP.length =
        15 + Rw0.handlePostP.length + postRev.length + fsTrampStride * qCountAux Rw0.handlePostP :=
      wrapSessFsGuardProg_length w Rw0.handlePostP postRev
    have hStride : fsTrampStride = 70 := rfl
    rw [hStride] at hPostL
    clear * - hIL hCDL hResL hFinL hPreL hPostL hLen0 hPreRevLen hPostRevLen hQPostCap; omega
  have hDisp : flatModelDispR Rw ≤ 22 := by
    have hPow22 : 2470000 < 2 ^ 22 := by decide
    have hk22 : 1 ≤ 22 := by decide
    unfold flatModelDispR
    refine max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
      (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
        (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
          (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
            (max_le (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)
              (advDispFuel_le_of_len_le hk22 _ (by omega) hPow22)))))
  have hReloc : relocTransducer2BitsTight Rw ≤ 1600000000 := by
    have hI := liftRegs8_relocPhaseBitsTight_le hRw0r20 Rw0.initP
    have hC := liftRegs8_relocPhaseBitsTight_le hRw0r20 Rw0.chDoneP
    have hRes := liftRegs8_relocPhaseBitsTight_le hRw0r20 Rw0.resumeP
    have hF := liftRegs8_relocPhaseBitsTight_le hRw0r20 Rw0.finishP
    have hPreBitsLe : (preRev.map ramInstrBits).sum ≤ 1300000 := by
      have h1 : (preRev.map ramInstrBits).sum = ((revDhPreProg S ℓ w Pt (compNatFB nIO) nDh).map ramInstrBits).sum :=
        liftRegs4_instrSum _
      have hB := hPreRevSt.2.2.2.2.1
      unfold ramProgramBits at hB; omega
    have hPostBitsLe : (postRev.map ramInstrBits).sum ≤ 1300000 := by
      have h1 : (postRev.map ramInstrBits).sum = ((revDhPostProg S ℓ w Pt (compNatFB nIO) nDh).map ramInstrBits).sum :=
        liftRegs4_instrSum _
      have hB := hPostRevSt.2.2.2.2.1
      unfold ramProgramBits at hB; omega
    have hPreLen0 : Rw0.handlePreP.length ≤ 2320000 := by clear * - hLen0; omega
    have hPostLen0 : Rw0.handlePostP.length ≤ 2320000 := by clear * - hLen0; omega
    have hP := relocPhaseBitsTight_wrapPre_le hRw0r20
      Rw0.handlePreP preRev hPreLen0 hPreRevLen hPreRevQ hPreRevH hPreBitsLe
    have hO := relocPhaseBitsTight_wrapSessFsGuardProg_le hRw0r20 hw192
      Rw0.handlePostP postRev hPostLen0 hQPostCap hPostRevLen hPostRevQ hPostRevH hPostBitsLe
    unfold relocTransducer2BitsTight at hReloc0 ⊢
    change relocPhaseBitsTight (liftRegs8 Rw0.initP) +
      relocPhaseBitsTight (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length) ++
        shiftLift8 12 Rw0.handlePreP ++ shiftLift8 (12 + Rw0.handlePreP.length) preRev) +
      relocPhaseBitsTight (liftRegs8 Rw0.resumeP) +
      relocPhaseBitsTight (wrapSessFsGuardProg w Rw0.handlePostP postRev) +
      relocPhaseBitsTight (liftRegs8 Rw0.chDoneP) +
      relocPhaseBitsTight (liftRegs8 Rw0.finishP) ≤ 1600000000
    clear * - hI hC hRes hF hP hO hReloc0 hLen0 hQPostCap
    omega
  exact ⟨hRwr, hReloc, hSumLen, hDisp⟩

end ProgramDefs

/-! ## §2. `ramRunHaltsFlat`, `shiftLift8`, `corrPreHandlerCode` & `hndlPrefixPrologue` Execution -/

section ExecHelpers

private theorem mem_supportAnsAt_pure_p {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansW : W.Domain → ℕ} {α : Type} (a x : α) :
    x ∈ supportAnsAt (spec := W) ansW (pure a) ↔ x = a := by
  simp [supportAnsAt]

/-- Prepend a deterministic `PureExec` prefix onto `ramRunHaltsFlat`. -/
theorem pureExec_ramRunHaltsFlat {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {memOK : Finset ℕ → Prop} {p : RAMProgram r}
    {ansW : W.Domain → ℕ} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {k fuel qP qG wP : ℕ} {c₀ c₁ : RAMCfg r}
    (h : PureExec w T S memOK p k c₀ c₁) (hq : c₀.queries ≤ Q)
    (hRest : ramRunHaltsFlat W w p T Q S ansW memOK post fuel qP qG wP c₁) :
    ramRunHaltsFlat W w p T Q S ansW memOK post (k + fuel) qP qG wP c₀ := by
  induction h with
  | refl _ => simpa using hRest
  | @step _ c _ _ hNQ ht hs hm hQ hD _ ih =>
      rw [Nat.succ_add]
      refine ⟨ht, hq, hs, hm, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK
        cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len o ol => exact False.elim (hNQ ptr len o ol hpc)
            | _ => trivial
      · rw [hD, mem_supportAnsAt_pure_p] at hst
        subst hst
        dsimp only
        cases hpc : p[c.pc]? with
        | none => simpa using ih (hQ.symm ▸ hq) hRest
        | some ins =>
            cases ins with
            | query ptr len o ol => exact False.elim (hNQ ptr len o ol hpc)
            | _ => simpa using ih (hQ.symm ▸ hq) hRest

/-- Convert any 0-query `ramRunHaltsAt` (`Q = 0`) into `ramRunHaltsFlat` with `qP = qG = wP = 0`. -/
theorem ramRunHaltsFlat_of_zeroQ {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      c.queries = 0 →
      ramRunHaltsAt W w p T 0 S ansW memOK post fuel c →
      ramRunHaltsFlat W w p T Q S ansW memOK
        (fun out snap tU qP qG wP => tU ≤ T ∧ qP = 0 ∧ qG = 0 ∧ wP = 0 ∧ post out snap)
        fuel 0 0 0 c
  | 0, _, _, h => False.elim h
  | fuel + 1, c, hq0, ⟨ht, _, hs, hm, hPre, hNext⟩ => by
      have hNotQ : ∀ ptr len o ol, p[c.pc]? ≠ some (.query ptr len o ol) := by
        intro ptr len o ol hpc
        unfold ramQueryPreOK at hPre
        rw [hpc] at hPre; omega
      refine ⟨ht, by omega, hs, hm, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK
        cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query ptr len o ol => exact False.elim (hNotQ ptr len o ol hpc)
            | _ => trivial
      · have hN := hNext st hst
        cases st with
        | fault => exact hN
        | halt out c' => exact ⟨hN.1, by omega, hN.2.2.1, hN.2.2.2.1, hN.1, rfl, rfl, rfl, hN.2.2.2.2⟩
        | next c' =>
            dsimp only
            have hq' : c'.queries = 0 := by
              unfold ramStepWithin at hst
              cases hpc : p[c.pc]? with
              | none => rw [hpc] at hst; simp [mem_supportAnsAt_pure_p] at hst
              | some ins =>
                  rw [hpc] at hst; dsimp only at hst
                  split_ifs at hst with hPreT
                  · cases ins with
                    | query ptr len o ol => exact absurd hpc (hNotQ ptr len o ol)
                    | «macro» _ _ _ _ _ => simp [ramStep, hpc, RAMMacros.none, mem_supportAnsAt_pure_p] at hst
                    | rand _ _ =>
                        simp only [ramStep, hpc, bind_assoc, pure_bind, supportAnsAt,
                          simulateQ_bind, mem_support_bind_iff] at hst
                        obtain ⟨v, _, hv⟩ := hst
                        split_ifs at hv <;> simp only [simulateQ_pure, support_pure,
                          Set.mem_singleton_iff] at hv
                        · split_ifs at hv <;> simp only [simulateQ_pure, support_pure,
                            Set.mem_singleton_iff] at hv
                          · cases hv; exact hq0
                          · cases hv
                        · cases hv
                    | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _
                    | halt _ _ =>
                        simp only [ramStep, hpc] at hst
                        (try split_ifs at hst) <;> simp only [pure_bind, mem_supportAnsAt_pure_p] at hst <;>
                          (try split_ifs at hst <;> simp only [mem_supportAnsAt_pure_p] at hst) <;>
                          (try cases hst) <;> exact hq0
                  · simp [mem_supportAnsAt_pure_p] at hst
            cases hpc : p[c.pc]? with
            | none => simpa using ramRunHaltsFlat_of_zeroQ fuel hq' hN
            | some ins =>
                cases ins with
                | query ptr len o ol => exact False.elim (hNotQ ptr len o ol hpc)
                | _ => simpa using ramRunHaltsFlat_of_zeroQ fuel hq' hN

/-- Local single-step support correspondence for `shiftLift8` requiring only `p[c₀.pc + off]? =
some (shiftLiftInstr8 off ins)` (works when `shiftLift8 off p₀` is embedded in the middle of `p`!). -/
private theorem ramStepWithin_shiftLift8_support_mid {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {c : RAMCfg (r + 8)} {c₀ : RAMCfg r} (hRel : CfgLiftRel off Δt c c₀)
    (hLt : c₀.pc < p₀.length) :
    ∀ st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c),
      ∃ st₀ ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀),
        match st, st₀ with
        | .fault, .fault => True
        | _, .fault => T₀ + Δt < T
        | .next c', .next c₀' => CfgLiftRel off Δt c' c₀'
        | .halt out c', .halt out₀ c₀' => out = out₀ ∧ CfgLiftRel off Δt c' c₀'
        | _, _ => False := by
  obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
  have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hpc]; exact hSlice c₀.pc hLt
  intro st hst
  unfold ramStepWithin at hst ⊢
  rw [hpc'] at hst
  cases hIns : p₀[c₀.pc]? with
  | none =>
      rw [hIns] at hst; simp only [Option.map_none, supportAnsAt] at hst ⊢
      exact ⟨.fault, rfl, by subst hst; trivial⟩
  | some ins =>
      rw [hIns] at hst
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by
        rw [← hdata]; rfl
      have hPre : ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs =
          ramInstrPreCost w RAMMacros.none ins c₀.data.regs := by
        cases ins <;> simp [shiftLiftInstr8, ramInstrPreCost, hRegEq]
      by_cases hLe₀ : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀
      · have hLe : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs ≤ T := by
          rw [hPre, htime]; omega
        simp only [hLe, Option.map_some, ↓reduceIte] at hst
        simp only [hLe₀, ↓reduceIte]
        cases ins with
        | const d v =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hf : Fits w v
            · simp only [hf, ↓reduceIte] at hst ⊢
              by_cases hle₀ : c₀.time + 1 ≤ T₀
              · have hle : c.time + 1 ≤ T := by omega
                simp only [hle, hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst ⊢
                subst hst
                exact ⟨_, rfl, by dsimp; omega, by rw [proj8Data_set_emb8, hdata], by dsimp; omega, hq, htch⟩
              · by_cases hle : c.time + 1 ≤ T
                · refine ⟨.fault, by simp [hle₀], ?_⟩
                  simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                  subst hst; omega
                · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                  subst hst; exact ⟨.fault, by simp [hle₀], trivial⟩
            · simp only [hf, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
        | copy d s =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hle₀ : c₀.time + 1 ≤ T₀
            · have hle : c.time + 1 ≤ T := by omega
              simp only [hle, hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              subst hst
              exact ⟨_, rfl, by dsimp; omega, by rw [hRegEq s, proj8Data_set_emb8, hdata],
                by dsimp; omega, hq, htch⟩
            · by_cases hle : c.time + 1 ≤ T
              · refine ⟨.fault, by simp [hle₀], ?_⟩
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                subst hst; omega
              · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                subst hst; exact ⟨.fault, by simp [hle₀], trivial⟩
        | bin f d i j =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            rw [hRegEq i, hRegEq j] at hst
            by_cases hf : Fits w (f.eval (c₀.data.regs i) (c₀.data.regs j))
            · simp only [hf, ↓reduceIte] at hst ⊢
              by_cases hle₀ : c₀.time + 1 ≤ T₀
              · have hle : c.time + 1 ≤ T := by omega
                simp only [hle, hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst ⊢
                subst hst
                exact ⟨_, rfl, by dsimp; omega, by rw [proj8Data_set_emb8, hdata], by dsimp; omega, hq, htch⟩
              · by_cases hle : c.time + 1 ≤ T
                · refine ⟨.fault, by simp [hle₀], ?_⟩
                  simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                  subst hst; omega
                · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                  subst hst; exact ⟨.fault, by simp [hle₀], trivial⟩
            · simp only [hf, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
        | load d a =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hle₀ : c₀.time + 1 ≤ T₀
            · have hle : c.time + 1 ≤ T := by omega
              simp only [hle, hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              subst hst
              exact ⟨_, rfl, by dsimp; omega, by rw [hRegEq a, hMemEq, proj8Data_set_emb8, hdata],
                by dsimp; omega, hq, by rw [hRegEq a, htch]⟩
            · by_cases hle : c.time + 1 ≤ T
              · refine ⟨.fault, by simp [hle₀], ?_⟩
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                subst hst; omega
              · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                subst hst; exact ⟨.fault, by simp [hle₀], trivial⟩
        | store a s =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hle₀ : c₀.time + 1 ≤ T₀
            · have hle : c.time + 1 ≤ T := by omega
              simp only [hle, hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              subst hst
              refine ⟨_, rfl, by dsimp; omega, ?_, by dsimp; omega, hq, by rw [hRegEq a, htch]⟩
              cases hd : c.data with
              | mk regs mem =>
                  rw [hd] at hdata; simp only [proj8Data] at hdata ⊢; rw [← hdata]
            · by_cases hle : c.time + 1 ≤ T
              · refine ⟨.fault, by simp [hle₀], ?_⟩
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                subst hst; omega
              · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                subst hst; exact ⟨.fault, by simp [hle₀], trivial⟩
        | jump t =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            by_cases hle₀ : c₀.time + 1 ≤ T₀
            · have hle : c.time + 1 ≤ T := by omega
              simp only [hle, hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              subst hst; exact ⟨_, rfl, rfl, hdata, by dsimp; omega, hq, htch⟩
            · by_cases hle : c.time + 1 ≤ T
              · refine ⟨.fault, by simp [hle₀], ?_⟩
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                subst hst; omega
              · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                subst hst; exact ⟨.fault, by simp [hle₀], trivial⟩
        | branch cnd t =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, pure_bind,
              supportAnsAt] at hst ⊢
            cases cnd with
            | eq i j =>
                simp only [RamGadgets.liftCond8, hRegEq i, hRegEq j] at hst
                by_cases hle₀ : c₀.time + 1 ≤ T₀
                · have hle : c.time + 1 ≤ T := by omega
                  simp only [hle, hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst ⊢
                  subst hst; refine ⟨_, rfl, ?_, hdata, by dsimp; omega, hq, htch⟩
                  dsimp only; split_ifs <;> omega
                · by_cases hle : c.time + 1 ≤ T
                  · refine ⟨.fault, by simp [hle₀], ?_⟩
                    simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                    subst hst; omega
                  · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                    subst hst; exact ⟨.fault, by simp [hle₀], trivial⟩
            | lt i j =>
                simp only [RamGadgets.liftCond8, hRegEq i, hRegEq j] at hst
                by_cases hle₀ : c₀.time + 1 ≤ T₀
                · have hle : c.time + 1 ≤ T := by omega
                  simp only [hle, hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst ⊢
                  subst hst; refine ⟨_, rfl, ?_, hdata, by dsimp; omega, hq, htch⟩
                  dsimp only; split_ifs <;> omega
                · by_cases hle : c.time + 1 ≤ T
                  · refine ⟨.fault, by simp [hle₀], ?_⟩
                    simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                    subst hst; omega
                  · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                    subst hst; exact ⟨.fault, by simp [hle₀], trivial⟩
        | rand d s =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, bind_assoc,
              pure_bind] at hst ⊢
            rw [hRegEq s] at hst
            simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst ⊢
            obtain ⟨v, hvMem, hv⟩ := hst
            by_cases hf : Fits w v.val
            · simp only [hf, ↓reduceIte] at hv
              by_cases hle₀ : c₀.time + 1 ≤ T₀
              · have hle : c.time + 1 ≤ T := by omega
                simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
                subst hv
                exact ⟨.next ⟨c₀.pc + 1, c₀.data.set d v.val, c₀.time + 1, c₀.queries, c₀.touched⟩,
                  ⟨v, hvMem, by simp [hf, hle₀]⟩, by dsimp; omega,
                  by rw [proj8Data_set_emb8, hdata], by dsimp; omega, hq, htch⟩
              · by_cases hle : c.time + 1 ≤ T
                · refine ⟨.fault, ⟨v, hvMem, by simp [hf, hle₀]⟩, ?_⟩
                  simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
                  subst hv; omega
                · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
                  subst hv; exact ⟨.fault, ⟨v, hvMem, by simp [hf, hle₀]⟩, trivial⟩
            · simp only [hf, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
              exact ⟨.fault, ⟨v, hvMem, by simp [hf]⟩, by subst hv; trivial⟩
        | query ptr len out outLen =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
              hRegEq ptr, hRegEq len, hRegEq out, hMemEq] at hst ⊢
            by_cases hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))
            · simp only [hfA, ↓reduceIte] at hst ⊢
              cases hDec : BitCodec.decode (α := W.Domain)
                  (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
              | none =>
                  rw [hDec] at hst
                  simp only [pure_bind, supportAnsAt, simulateQ_pure, support_pure,
                    Set.mem_singleton_iff] at hst ⊢
                  exact ⟨.fault, rfl, by subst hst; trivial⟩
              | some qp =>
                  rw [hDec] at hst
                  simp only [bind_assoc, supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst ⊢
                  obtain ⟨ans, hansMem, hans⟩ := hst
                  let bits := BitCodec.encode (⟨qp.1, ans⟩ : Σ q' : W.Domain, W.Range q')
                  let ws := packBits w bits
                  by_cases hfB : Fits w bits.length ∧ Fits w (c₀.data.regs out + ws.length)
                  · simp only [bits, ws] at hfB
                    simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, support_pure,
                      Set.mem_singleton_iff, exists_eq_left] at hans
                    by_cases hle₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀
                    · have hle : c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T := by omega
                      simp only [bits, ws] at hle₀ hle
                      simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                        Set.mem_singleton_iff] at hans
                      subst hans
                      refine ⟨.next ⟨c₀.pc + 1,
                          ⟨Function.update c₀.data.regs outLen bits.length,
                            writeWords c₀.data.mem (c₀.data.regs out) ws⟩,
                          c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length,
                          c₀.queries + 1,
                          c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                            Finset.Ico (c₀.data.regs out) (c₀.data.regs out + ws.length)⟩,
                        ⟨ans, hansMem, by
                          simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, support_pure,
                            Set.mem_singleton_iff, exists_eq_left, hle₀]; rfl⟩,
                        by dsimp; omega, ?_, by dsimp [ws, bits]; omega, by dsimp; omega, by dsimp; rw [htch]⟩
                      simp only [proj8Data]
                      congr 1; funext j
                      by_cases hj : j = outLen
                      · subst hj; simp; rfl
                      · have hne : emb8 j ≠ emb8 outLen := fun heq => hj (RamGadgets.emb8_injective heq)
                        simp [Function.update, hj, hne, hRegEq j]
                    · by_cases hle : c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T
                      · simp only [bits, ws] at hle₀ hle
                        refine ⟨.fault, ⟨ans, hansMem, by
                          simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, support_pure,
                            Set.mem_singleton_iff, exists_eq_left, hle₀]⟩, ?_⟩
                        simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                          Set.mem_singleton_iff] at hans; subst hans; omega
                      · simp only [bits, ws] at hle₀ hle
                        simp only [hle, ↓reduceIte, simulateQ_pure, support_pure,
                          Set.mem_singleton_iff] at hans; subst hans
                        exact ⟨.fault, ⟨ans, hansMem, by
                          simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, support_pure,
                            Set.mem_singleton_iff, exists_eq_left, hle₀]⟩, trivial⟩
                  · simp only [bits, ws] at hfB
                    simp only [hfB, ↓reduceIte, simulateQ_pure, support_pure,
                      Set.mem_singleton_iff, exists_eq_left] at hans
                    exact ⟨.fault, ⟨ans, hansMem, by
                      simp only [hfB, ↓reduceIte, simulateQ_pure, support_pure,
                        Set.mem_singleton_iff, exists_eq_left]⟩, by subst hans; trivial⟩
            · simp only [hfA, ↓reduceIte, pure_bind, supportAnsAt, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
        | «macro» _ ptr len _ _ =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, RAMMacros.none,
              hRegEq ptr, hRegEq len] at hst ⊢
            by_cases hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) <;>
              (simp only [hfA, ↓reduceIte, simulateQ_pure, pure_bind, supportAnsAt, support_pure,
                Set.mem_singleton_iff] at hst ⊢
               exact ⟨.fault, rfl, by subst hst; trivial⟩)
        | halt ptr len =>
            simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
              hRegEq ptr, hRegEq len, hMemEq, supportAnsAt] at hst ⊢
            by_cases hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len))
            · simp only [hfA, ↓reduceIte, pure_bind] at hst ⊢
              by_cases hle₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀
              · have hle : c.time + 1 + wordsFor w (c₀.data.regs len) ≤ T := by omega
                simp only [hle, hle₀, ↓reduceIte, simulateQ_pure, support_pure,
                  Set.mem_singleton_iff] at hst ⊢
                subst hst
                exact ⟨_, rfl, rfl, hpc, hdata, by dsimp; omega, hq, by dsimp; rw [htch]⟩
              · by_cases hle : c.time + 1 + wordsFor w (c₀.data.regs len) ≤ T
                · refine ⟨.fault, by simp [hle₀], ?_⟩
                  simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                  subst hst; omega
                · simp only [hle, ↓reduceIte, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst
                  subst hst; exact ⟨.fault, by simp [hle₀], trivial⟩
            · simp only [hfA, ↓reduceIte, pure_bind, simulateQ_pure, support_pure,
                Set.mem_singleton_iff] at hst ⊢
              exact ⟨.fault, rfl, by subst hst; trivial⟩
      · by_cases hLe : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs ≤ T
        · refine ⟨.fault, by simp [hLe₀, supportAnsAt], ?_⟩
          cases st <;> first | trivial | (rw [hPre, htime] at hLe; omega)
        · simp only [hLe, Option.map_some, ↓reduceIte, supportAnsAt, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hst
          subst hst
          exact ⟨.fault, by simp [hLe₀, supportAnsAt], trivial⟩

/-- Transfer `ramRunHaltsFlat` from `p₀` to any wrapper `p` embedding `shiftLift8 off p₀` at `off`
(works even when another block is appended after `shiftLift8 off p₀`!). -/
theorem ramRunHaltsFlat_shiftLift8 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ (fuel fuel' qP qG wP : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      fuel ≤ fuel' →
      CfgLiftRel off Δt c c₀ →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG wP c₀ →
      ramRunHaltsFlat W w p T Q S ansW memOK
        (fun out snap tU qP' qG' wP' => Δt ≤ tU ∧ post out (proj8 snap) (tU - Δt) qP' qG' wP')
        fuel' qP qG wP c
  | 0, _, _, _, _, _, _, _, _, h => False.elim h
  | fuel + 1, 0, _, _, _, _, _, hle, _, _ => by omega
  | fuel + 1, fuel' + 1, qP, qG, wP, c, c₀, hle, hRel, ⟨ht₀, hq₀, hs₀, hm₀, hPre₀, hNext₀⟩ => by
      obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe
        have hNone : p₀[c₀.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
        exact hNext₀ .fault (by simp [ramStepWithin, hNone, supportAnsAt])
      have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hpc]; exact hSlice c₀.pc hLt
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by
        rw [← hdata]; rfl
      refine ⟨by omega, by omega, by rw [htch]; exact hs₀, by rw [htch]; exact hm₀, ?_, fun st hst => ?_⟩
      · unfold ramQueryPreOK at hPre₀ ⊢
        rw [hpc']
        cases hIns : p₀[c₀.pc]? with
        | none => trivial
        | some ins =>
            rw [hIns] at hPre₀
            cases ins with
            | query ptr len _ _ =>
                dsimp only [Option.map_some, shiftLiftInstr8]
                rw [hRegEq ptr, hRegEq len, hq, htch]; exact hPre₀
            | _ => trivial
      · obtain ⟨st₀, hst₀, hMatch⟩ :=
          ramStepWithin_shiftLift8_support_mid hSlice hT ⟨hpc, hdata, htime, hq, htch⟩ hLt st hst
        have hN := hNext₀ st₀ hst₀
        match st, st₀, hMatch, hN with
        | _, .fault, _, hN => exact False.elim hN
        | .next c', .next c₀', hMatch, hN =>
            have hDtEq : c'.time - c.time - 1 = c₀'.time - c₀.time - 1 := by
              have := hMatch.2.2.1; omega
            dsimp only at hN ⊢
            rw [hpc', hDtEq]
            cases hIns : p₀[c₀.pc]? with
            | none =>
                rw [hIns] at hN
                exact ramRunHaltsFlat_shiftLift8 hSlice hT fuel fuel' _ _ _ (by omega) hMatch hN
            | some ins =>
                rw [hIns] at hN
                cases ins with
                | query ptr len o ol =>
                    simp only [Option.map_some, shiftLiftInstr8, hRegEq ptr, hRegEq len, hMemEq]
                    exact ramRunHaltsFlat_shiftLift8 hSlice hT fuel fuel' _ _ _ (by omega) hMatch hN
                | _ =>
                    simp only [Option.map_some, shiftLiftInstr8]
                    exact ramRunHaltsFlat_shiftLift8 hSlice hT fuel fuel' _ _ _ (by omega) hMatch hN
        | .halt out c', .halt out₀ c₀', ⟨hout, hRel'⟩, hN =>
            subst hout
            have ht' := hRel'.2.2.1
            have hP : proj8 ⟨c'.data, c'.touched⟩ = ⟨c₀'.data, c₀'.touched⟩ := by
              simp only [proj8, hRel'.2.1, hRel'.2.2.2.2]
            refine ⟨by omega, by have := hRel'.2.2.2.1; omega,
              by rw [hRel'.2.2.2.2]; exact hN.2.2.1, by rw [hRel'.2.2.2.2]; exact hN.2.2.2.1,
              by omega, ?_⟩
            rw [hP, show c'.time - Δt = c₀'.time by omega]
            exact hN.2.2.2.2
        | .fault, .next _, hMatch, _ | .fault, .halt _ _, hMatch, _
        | .next _, .halt _ _, hMatch, _ | .halt _ _, .next _, hMatch, _ =>
            exact False.elim hMatch

/-- Transfer `ramCanonQueriesWhere` across an embedded `shiftLift8 off p₀` given `ramRunHaltsFlat`. -/
theorem ramCanonQueriesWhere_shiftLift8_of_haltsFlat {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {qBufOK : ℕ → List Bool → Prop} :
    ∀ (fuel fuel' qP qG wP : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      fuel ≤ fuel' →
      CfgLiftRel off Δt c c₀ →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG wP c₀ →
      ramCanonQueriesWhere W w qBufOK p₀ T₀ ansW fuel c₀ →
      ramCanonQueriesWhere W w qBufOK p T ansW fuel' c
  | 0, _, _, _, _, _, _, _, _, hH, _ => False.elim hH
  | fuel + 1, 0, _, _, _, _, _, hle, _, _, _ => by omega
  | fuel + 1, fuel' + 1, qP, qG, wP, c, c₀, hle, hRel, hH, ⟨hCan₀, hNext₀⟩ => by
      obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe
        have hNone : p₀[c₀.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
        exact hH.2.2.2.2.2 .fault (by simp [ramStepWithin, hNone, supportAnsAt])
      have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hpc]; exact hSlice c₀.pc hLt
      refine ⟨?_, fun st hst => ?_⟩
      · rw [hpc']
        cases hIns : p₀[c₀.pc]? with
        | none => trivial
        | some ins =>
            rw [hIns] at hCan₀
            cases ins with
            | query ptr len out outLen =>
                intro _
                have hp : c.data.regs (emb8 ptr) = c₀.data.regs ptr := by rw [← hdata]; rfl
                have hl : c.data.regs (emb8 len) = c₀.data.regs len := by rw [← hdata]; rfl
                have hm : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
                have hPreT : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
                  by_contra hOver
                  have hFault : RAMStep.fault ∈ supportAnsAt (spec := W) ansW
                      (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                    unfold ramStepWithin; rw [hIns]
                    have hNotLe : ¬ c₀.time + ramInstrPreCost w RAMMacros.none
                        (.query ptr len out outLen) c₀.data.regs ≤ T₀ := by
                      dsimp only [ramInstrPreCost]; omega
                    simp [hNotLe, supportAnsAt]
                  exact hH.2.2.2.2.2 .fault hFault
                rw [hp, hl, hm]
                exact hCan₀ hPreT
            | _ => trivial
      · obtain ⟨st₀, hst₀, hMatch⟩ :=
          ramStepWithin_shiftLift8_support_mid hSlice hT ⟨hpc, hdata, htime, hq, htch⟩ hLt st hst
        have hN := hNext₀ st₀ hst₀
        have hHN := hH.2.2.2.2.2 st₀ hst₀
        match st, st₀, hMatch, hHN, hN with
        | _, .fault, _, hHN, _ => exact False.elim hHN
        | .next _, .next _, hMatch, hHN, hN =>
            exact ramCanonQueriesWhere_shiftLift8_of_haltsFlat hSlice hT fuel fuel' _ _ _
              (by omega) hMatch hHN hN
        | .next _, .halt _ _, hMatch, _, _ => exact False.elim hMatch
        | .halt _ _, _, _, _, _ | .fault, _, _, _, _ => trivial

/-- Exact `restrictAnsPred P` transfer of `ramRunWithin` across an embedded `shiftLift8 off p₀`
given `ramRunHaltsFlat` on `p₀` (projection via `proj8`, working on middle or tail slices!). -/
theorem ramRunWithin_shiftLift8_restrictAnsPred {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ (fuel fuel' qP qG wP : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      fuel ≤ fuel' →
      CfgLiftRel off Δt c c₀ →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel qP qG wP c₀ →
      (fun o => o.map fun (out, c') => (out, proj8 ⟨c'.data, c'.touched⟩)) <$>
          simulateQ (restrictAnsPred (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p T fuel' c) =
        (fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot r))) <$>
          simulateQ (restrictAnsPred (spec := W) P)
            (ramRunWithin (spec := W) w RAMMacros.none p₀ T₀ fuel c₀)
  | 0, _, _, _, _, _, _, _, _, hH => False.elim hH
  | fuel + 1, 0, _, _, _, _, _, hle, _, _ => by omega
  | fuel + 1, fuel' + 1, qP, qG, wP, c, c₀, hle, hRel, hH => by
      obtain ⟨hpc, hdata, htime, hq, htch⟩ := hRel
      have hNextH := hH.2.2.2.2.2
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe
        have hNone : p₀[c₀.pc]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hGe)
        exact hNextH .fault (by simp [ramStepWithin, hNone, supportAnsAt])
      have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by rw [hpc]; exact hSlice c₀.pc hLt
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by
        rw [← hdata]; rfl
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hdata]; rfl
      have hNotFault₀ : RAMStep.fault ∉ supportAnsAt (spec := W) ansW
          (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := fun hf => hNextH .fault hf
      cases hIns : p₀[c₀.pc]? with
      | none =>
          exfalso; apply hNotFault₀; simp [ramStepWithin, hIns, supportAnsAt]
      | some ins =>
          have hPre₀ : c₀.time + ramInstrPreCost w RAMMacros.none ins c₀.data.regs ≤ T₀ := by
            by_contra hOver; apply hNotFault₀
            simp [ramStepWithin, hIns, hOver, supportAnsAt]
          have hPreCostEq : ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs =
              ramInstrPreCost w RAMMacros.none ins c₀.data.regs := by
            cases ins <;> simp [shiftLiftInstr8, ramInstrPreCost, hRegEq]
          have hPre : c.time + ramInstrPreCost w RAMMacros.none (shiftLiftInstr8 off ins) c.data.regs ≤ T := by
            rw [hPreCostEq]; omega
          simp only [ramRunWithin, ramStepWithin, hpc', hIns, Option.map_some, hPre, hPre₀, ↓reduceIte]
          cases ins with
          | const dst val =>
              have hf : Fits w val := by
                by_contra hnf; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hnf, supportAnsAt]
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hf, ht0, ht1,
                ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next { c₀ with
                  pc := c₀.pc + 1, data := c₀.data.set dst val, time := c₀.time + 1 } ∈
                  supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, hf, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                ⟨by dsimp; omega, by dsimp; rw [← hdata]; exact proj8Data_set_emb8 _ _ _,
                  by dsimp; omega, hq, htch⟩ (hNextH _ hStepMem)
          | copy dst src =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq, ht0, ht1,
                ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next { c₀ with
                  pc := c₀.pc + 1, data := c₀.data.set dst (c₀.data.regs src), time := c₀.time + 1 } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                ⟨by dsimp; omega, by dsimp; rw [← hdata]; exact proj8Data_set_emb8 _ _ _,
                  by dsimp; omega, hq, htch⟩ (hNextH _ hStepMem)
          | bin op dst a b =>
              have hf : Fits w (op.eval (c₀.data.regs a) (c₀.data.regs b)) := by
                by_contra hnf; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hnf, supportAnsAt]
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq, hf, ht0, ht1,
                ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next { c₀ with
                  pc := c₀.pc + 1,
                  data := c₀.data.set dst (op.eval (c₀.data.regs a) (c₀.data.regs b)),
                  time := c₀.time + 1 } ∈ supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, hf, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                ⟨by dsimp; omega, by dsimp; rw [← hdata]; exact proj8Data_set_emb8 _ _ _,
                  by dsimp; omega, hq, htch⟩ (hNextH _ hStepMem)
          | load dst addr =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq, hMemEq,
                ht0, ht1, ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next { c₀ with
                  pc := c₀.pc + 1,
                  data := c₀.data.set dst (c₀.data.mem (c₀.data.regs addr)), time := c₀.time + 1,
                  touched := insert (c₀.data.regs addr) c₀.touched } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                ⟨by dsimp; omega, by dsimp; rw [← hdata]; exact proj8Data_set_emb8 _ _ _,
                  by dsimp; omega, hq, by dsimp; rw [htch]⟩ (hNextH _ hStepMem)
          | store addr src =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq,
                ht0, ht1, ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next { c₀ with
                  pc := c₀.pc + 1,
                  data := ⟨c₀.data.regs, Function.update c₀.data.mem (c₀.data.regs addr) (c₀.data.regs src)⟩,
                  time := c₀.time + 1, touched := insert (c₀.data.regs addr) c₀.touched } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                ⟨by dsimp; omega, by simp only [proj8Data, hRegEq, hMemEq],
                  by dsimp; omega, hq, by dsimp; rw [htch]⟩ (hNextH _ hStepMem)
          | jump tgt =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, ht0, ht1,
                ↓reduceIte, pure_bind]
              have hStepMem : RAMStep.next { c₀ with pc := tgt, time := c₀.time + 1 } ∈
                  supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
              refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                ⟨by dsimp, hdata, by dsimp; omega, hq, htch⟩ (hNextH _ hStepMem)
          | branch cnd tgt =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              cases cnd with
              | eq i j =>
                  simp only [shiftLiftInstr8, RamGadgets.liftCond8, ramStep, hpc', hIns,
                    Option.map_some, hRegEq, ht0, ht1, ↓reduceIte, pure_bind]
                  have hStepMem : RAMStep.next { c₀ with
                      pc := if decide (c₀.data.regs i = c₀.data.regs j) = true then tgt else c₀.pc + 1,
                      time := c₀.time + 1 } ∈
                      supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                    simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
                  refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                    ⟨by dsimp; split_ifs <;> omega, hdata, by dsimp; omega, hq, htch⟩ (hNextH _ hStepMem)
              | lt i j =>
                  simp only [shiftLiftInstr8, RamGadgets.liftCond8, ramStep, hpc', hIns,
                    Option.map_some, hRegEq, ht0, ht1, ↓reduceIte, pure_bind]
                  have hStepMem : RAMStep.next { c₀ with
                      pc := if decide (c₀.data.regs i < c₀.data.regs j) = true then tgt else c₀.pc + 1,
                      time := c₀.time + 1 } ∈
                      supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                    simp [ramStepWithin, hIns, hPre₀, ramStep, ht0, supportAnsAt]
                  refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                    ⟨by dsimp; split_ifs <;> omega, hdata, by dsimp; omega, hq, htch⟩ (hNextH _ hStepMem)
          | rand dst hi =>
              have ht0 : c₀.time + 1 ≤ T₀ := by dsimp [ramInstrPreCost] at hPre₀; omega
              have ht1 : c.time + 1 ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some,
                bind_assoc, pure_bind, simulateQ_bind, map_bind]
              rw [hRegEq hi]
              congr 1; funext x
              have hfX : Fits w x.val := by
                by_contra hnf; apply hNotFault₀
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, bind_assoc, pure_bind,
                  supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                refine ⟨x, ?_, by simp [hnf]⟩
                have hQ : simulateQ (restrictAnsAt (spec := W) ansW)
                    (query (spec := unifSpec + W) (.inl (c₀.data.regs hi))) =
                    restrictAnsAt (spec := W) ansW (.inl (c₀.data.regs hi)) := by simp [OracleSpec.query]
                rw [hQ]; simp [restrictAnsAt]
              simp only [hfX, ↓reduceIte, ht0, ht1]
              have hStepMem : RAMStep.next { c₀ with
                  pc := c₀.pc + 1, data := c₀.data.set dst x.val, time := c₀.time + 1 } ∈
                  supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, bind_assoc, pure_bind,
                  supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                refine ⟨x, ?_, by simp [hfX, ht0]⟩
                have hQ : simulateQ (restrictAnsAt (spec := W) ansW)
                    (query (spec := unifSpec + W) (.inl (c₀.data.regs hi))) =
                    restrictAnsAt (spec := W) ansW (.inl (c₀.data.regs hi)) := by simp [OracleSpec.query]
                rw [hQ]; simp [restrictAnsAt]
              refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                ⟨by dsimp; omega, by dsimp; rw [proj8Data_set_emb8, hdata], by dsimp; omega, hq, htch⟩
                (hNextH _ hStepMem)
          | query ptr len out outLen =>
              have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
                by_contra hnf; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hnf, supportAnsAt]
              have hDecSome : ∃ q0 rem, BitCodec.decode (α := W.Domain)
                  (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) = some (q0, rem) := by
                cases hd : BitCodec.decode (α := W.Domain)
                    (unpackWords w c₀.data.mem (c₀.data.regs ptr) (c₀.data.regs len)) with
                | none =>
                    exfalso; apply hNotFault₀
                    simp [ramStepWithin, hIns, hPre₀, ramStep, hfA, hd, supportAnsAt]
                | some qr => exact ⟨qr.1, qr.2, rfl⟩
              obtain ⟨q0, rem, hDec⟩ := hDecSome
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq, hMemEq,
                hfA, ↓reduceIte, hDec, bind_assoc, simulateQ_bind]
              have hQEq : simulateQ (restrictAnsPred (spec := W) P)
                  (query (spec := unifSpec + W) (.inr q0)) =
                  restrictAnsPred (spec := W) P (.inr q0) := by simp [OracleSpec.query]
              rw [hQEq]
              simp only [restrictAnsPred, bind_map_left, map_bind]
              congr 1; funext ⟨ans, hPans⟩
              have hSh : ShortAnsAt W ansW q0 ans := hP q0 ans hPans
              let bits := BitCodec.encode (⟨q0, ans⟩ : Σ q : W.Domain, W.Range q)
              let ws := packBits w bits
              let o := c₀.data.regs out
              have hInrMem : ans ∈ support (simulateQ (restrictAnsAt (spec := W) ansW)
                  (query (spec := unifSpec + W) (.inr q0))) := by
                have hQ : simulateQ (restrictAnsAt (spec := W) ansW)
                    (query (spec := unifSpec + W) (.inr q0)) =
                    restrictAnsAt (spec := W) ansW (.inr q0) := by simp [OracleSpec.query]
                rw [hQ]; simp only [restrictAnsAt, support_map, Set.mem_image]
                exact ⟨⟨ans, hSh⟩, by simp, rfl⟩
              have hfB : Fits w bits.length ∧ Fits w (o + ws.length) := by
                by_contra hnf; apply hNotFault₀
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, hfA, hDec, bind_assoc,
                  supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans, hInrMem, by simp [bits, ws, o, hnf]⟩
              have hT2₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T₀ := by
                by_contra hOver; apply hNotFault₀
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, hfA, hDec, bind_assoc,
                  supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans, hInrMem, by simp [bits, ws, o, hfB, hOver]⟩
              have hT2 : c.time + 1 + wordsFor w (c₀.data.regs len) + ws.length ≤ T := by omega
              dsimp only [bits, ws, o] at hfB hT2 hT2₀
              simp only [hfB, and_self, ↓reduceIte, simulateQ_pure, pure_bind, hT2, hT2₀]
              have hStepMem : RAMStep.next { c₀ with
                  pc := c₀.pc + 1,
                  data := (⟨c₀.data.regs, writeWords c₀.data.mem o ws⟩ : RAMData r).set outLen bits.length,
                  time := c₀.time + 1 + wordsFor w (c₀.data.regs len) + ws.length,
                  queries := c₀.queries + 1,
                  touched := c₀.touched ∪ Finset.Ico (c₀.data.regs ptr) (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) ∪
                    Finset.Ico o (o + ws.length) } ∈ supportAnsAt (spec := W) ansW
                  (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
                simp only [ramStepWithin, hIns, hPre₀, ↓reduceIte, ramStep, hfA, hDec, bind_assoc,
                  supportAnsAt, simulateQ_bind, mem_support_bind_iff]
                exact ⟨ans, hInrMem, by simp [bits, ws, o, hfB, hT2₀, RAMData.set]⟩
              refine ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP fuel fuel' _ _ _ (by omega)
                ⟨by dsimp; omega, ?_, by dsimp only [o, ws]; omega, by dsimp; omega, by dsimp; rw [htch]⟩
                (hNextH _ hStepMem)
              dsimp only; rw [← hdata]
              exact proj8Data_set_emb8
                ⟨c.data.regs, writeWords (proj8Data c.data).mem ((proj8Data c.data).regs out)
                  (packBits w (BitCodec.encode (⟨q0, ans⟩ : Σ q : W.Domain, W.Range q)))⟩
                outLen (BitCodec.encode (⟨q0, ans⟩ : Σ q : W.Domain, W.Range q)).length
          | «macro» _ _ _ _ _ =>
              exfalso; apply hNotFault₀
              simp [ramStepWithin, hIns, ramStep, RAMMacros.none, supportAnsAt]
          | halt ptr len =>
              have hfA : Fits w (c₀.data.regs ptr + wordsFor w (c₀.data.regs len)) := by
                by_contra hnf; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hnf, supportAnsAt]
              have hT2₀ : c₀.time + 1 + wordsFor w (c₀.data.regs len) ≤ T₀ := by
                by_contra hOver; apply hNotFault₀
                simp [ramStepWithin, hIns, hPre₀, ramStep, hfA, hOver, supportAnsAt]
              have hT2 : c.time + 1 + wordsFor w (c₀.data.regs len) ≤ T := by omega
              simp only [shiftLiftInstr8, ramStep, hpc', hIns, Option.map_some, hRegEq, hMemEq,
                hfA, ↓reduceIte, hT2, hT2₀, pure_bind, simulateQ_pure, map_pure]
              congr 1; congr 1; congr 1
              simp only [proj8, hdata, htch]

/-- Exact `evalRAMPhase` transfer under `restrictAnsPred P` across `PureExec` + `shiftLift8`. -/
theorem evalRAMPhase_shiftLift8_restrictAnsPred {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off steps T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + steps ≤ T) {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    {c₀ c : RAMCfg (r + 8)} {c₁ : RAMCfg r}
    (hLoad : ramLoad w snap bs = some c₀)
    (hLoad₁ : ramLoad w (proj8 snap) bs = some c₁)
    (hProl : PureExec w T S memOK p steps c₀ c)
    (hRel : CfgLiftRel off steps c c₁)
    (hHalt : ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post T₀ 0 0 0 c₁) :
    simulateQ (restrictAnsPred (spec := W) P)
        (Prod.map id proj8 <$> evalRAMPhase (spec := W) w RAMMacros.none p T snap bs) =
      simulateQ (restrictAnsPred (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p₀ T₀ (proj8 snap) bs) := by
  have hBase := ramRunWithin_shiftLift8_restrictAnsPred hSlice hT hP T₀ (T - steps) 0 0 0
    (by omega) hRel hHalt
  have hFuelEq : steps + (T - steps) = T := Nat.add_sub_cancel' (by omega)
  unfold evalRAMPhase ramRunPhase
  rw [hLoad, hLoad₁]
  dsimp only
  have hR := hProl.ramRunWithin (W := W) (fuel := T - steps)
  rw [hFuelEq] at hR
  rw [hR, map_bind, simulateQ_bind, simulateQ_bind]
  refine Eq.trans
    (b := (fun o => match o with | some pr => pr | none => ([], RAMSnapshot.empty r)) <$>
      ((fun o => o.map fun (out, c') => (out, proj8 ⟨c'.data, c'.touched⟩)) <$>
        simulateQ (restrictAnsPred (spec := W) P)
          (ramRunWithin (spec := W) w RAMMacros.none p T (T - steps) c))) ?_ ?_
  · rw [Functor.map_map, map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_
    cases o <;> simp [simulateQ_pure, proj8_empty]
  · rw [hBase, Functor.map_map, map_eq_bind_pure_comp]
    refine bind_congr fun o => ?_
    cases o <;> simp [simulateQ_pure]

/-- Helper: `ramLoad` commutes with `proj8` on `(r + 8)` snapshots. -/
private theorem ramLoad_proj8 {r : ℕ} (w : ℕ) (snap : RAMSnapshot (r + 8)) (bs : List Bool) :
    (∀ c, ramLoad w snap bs = some c →
      ∃ c₀, ramLoad w (proj8 snap) bs = some c₀ ∧ CfgLiftRel 0 0 c c₀) ∧
    (∀ c₀, ramLoad w (proj8 snap) bs = some c₀ →
      ∃ c, ramLoad w snap bs = some c ∧ CfgLiftRel 0 0 c c₀) := by
  unfold ramLoad
  constructor
  · intro c hc
    dsimp only at hc ⊢
    split_ifs at hc with hFit
    cases hc
    exact ⟨⟨0, ⟨(proj8 snap).data.regs, writeWords (proj8 snap).data.mem 0 (bs.length :: packBits w bs)⟩,
      0, 0, (proj8 snap).touched ∪ Finset.range ((packBits w bs).length + 1)⟩,
      by simp [hFit], rfl, rfl, rfl, rfl, rfl⟩
  · intro c₀ hc₀
    dsimp only at hc₀ ⊢
    split_ifs at hc₀ with hFit
    cases hc₀
    exact ⟨⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: packBits w bs)⟩,
      0, 0, snap.touched ∪ Finset.range ((packBits w bs).length + 1)⟩,
      by simp [hFit], rfl, rfl, rfl, rfl, rfl⟩

/-- Pure `liftRegs8` transfer of `RAMPhaseHaltsFlat`, `RAMPhaseCanonQueriesWhere`, and exact
`restrictAnsPred P` `evalRAMPhase` equality. -/
theorem liftRegs8_phaseHaltsFlat_and_honest {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p₀ : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    (hFlat : RAMPhaseHaltsFlat W w p₀ T Q S ansW memOK post (proj8 snap) bs)
    (hCan : RAMPhaseCanonQueriesWhere W w qBufOK p₀ T ansW (proj8 snap) bs) :
    RAMPhaseHaltsFlat W w (liftRegs8 p₀) T Q S ansW memOK
      (fun out snap' tU qP qG wP => post out (proj8 snap') tU qP qG wP) snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBufOK (liftRegs8 p₀) T ansW snap bs ∧
    ∀ (P : (q : W.Domain) → W.Range q → Prop),
      (∀ q a, P q a → ShortAnsAt W ansW q a) →
      simulateQ (restrictAnsPred (spec := W) P)
        (Prod.map id proj8 <$>
          evalRAMPhase (spec := W) w RAMMacros.none (liftRegs8 p₀) T snap bs) =
      simulateQ (restrictAnsPred (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p₀ T (proj8 snap) bs) := by
  obtain ⟨c₁, hLoad₁, hRun₁⟩ := hFlat
  obtain ⟨c₀, hLoad₀, hRel⟩ := (ramLoad_proj8 w snap bs).2 c₁ hLoad₁
  have hSlice : ∀ k < p₀.length, (liftRegs8 p₀)[k + 0]? = (p₀[k]?).map (shiftLiftInstr8 0) := by
    intro k hk; simp [liftRegs8, shiftLift8, hk]
  refine ⟨⟨c₀, hLoad₀, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => by simpa using h.2)
      (ramRunHaltsFlat_shiftLift8 hSlice (by omega) T T 0 0 0 le_rfl hRel hRun₁)⟩,
    fun c' hL' => by
      rw [hLoad₀] at hL'; cases hL'
      exact ramCanonQueriesWhere_shiftLift8_of_haltsFlat hSlice (by omega) T T 0 0 0 le_rfl hRel
        hRun₁ (hCan c₁ hLoad₁),
    fun P hP => evalRAMPhase_shiftLift8_restrictAnsPred hSlice (by omega) hP hLoad₀ hLoad₁
      (PureExec.refl c₀) hRel hRun₁⟩

/-- Strengthen `RAMPhaseHaltsStepAt` postcondition with its own `memOK` (before weakening `memOK`
to `bankSz w`). -/
theorem ramPhaseHaltsStepAt_with_memOK {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (h : RAMPhaseHaltsStepAt W w p T Q S ansW memOK post snap bs) :
    RAMPhaseHaltsStepAt W w p T Q S ansW memOK (fun out sn => post out sn ∧ memOK sn.touched) snap bs := by
  have go : ∀ (fuel : ℕ) (c : RAMCfg r),
      ramRunHaltsAt W w p T Q S ansW memOK post fuel c →
      ramRunHaltsAt W w p T Q S ansW memOK (fun out sn => post out sn ∧ memOK sn.touched) fuel c := by
    intro fuel
    induction fuel with
    | zero => intro _ hf; exact False.elim hf
    | succ fuel ih =>
        intro c ⟨ht, hq, hs, hm, hPre, hNext⟩
        refine ⟨ht, hq, hs, hm, hPre, fun st hst => ?_⟩
        have hN := hNext st hst
        cases st with
        | fault => exact hN
        | next c' => exact ih c' hN
        | halt out c' => exact ⟨hN.1, hN.2.1, hN.2.2.1, hN.2.2.2.1, hN.2.2.2.2, hN.2.2.2.1⟩
  obtain ⟨c₀, hL, hR⟩ := h
  exact ⟨c₀, hL, go T c₀ hR⟩

private theorem emb8_ne_s7 {r : ℕ} (j : Fin r) : emb8 j ≠ s7 := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [emb8, s7] at hv
  omega

/-- Any single `ramStepWithin` step at a `shiftLiftInstr8` instruction preserves `regs s7`. -/
private theorem ramStepWithin_shiftLift8_s7 {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off T : ℕ} {p : RAMProgram (r + 8)} {ansW : W.Domain → ℕ}
    {c : RAMCfg (r + 8)} {ins : RAMInstr r}
    (hpc : p[c.pc]? = some (shiftLiftInstr8 off ins)) :
    ∀ st ∈ supportAnsAt (spec := W) ansW (ramStepWithin (spec := W) w RAMMacros.none T p c),
      match st with
      | .fault => True
      | .halt _ c' => c'.data.regs s7 = c.data.regs s7
      | .next c' => c'.data.regs s7 = c.data.regs s7 := by
  intro st hst
  unfold ramStepWithin at hst
  rw [hpc] at hst; dsimp only at hst
  split_ifs at hst with hPre
  · simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at hst
    obtain ⟨st0, hst0, hFin⟩ := hst
    have hPost : match st0 with
        | .fault => True
        | .halt _ c' => c'.data.regs s7 = c.data.regs s7
        | .next c' => c'.data.regs s7 = c.data.regs s7 := by
      cases ins with
      | const d v =>
          simp only [shiftLiftInstr8, ramStep, hpc] at hst0
          split_ifs at hst0 <;>
            (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0; subst hst0)
          · simp [RAMData.set, Function.update_of_ne (emb8_ne_s7 d).symm]
          · trivial
      | copy d s =>
          simp only [shiftLiftInstr8, ramStep, hpc, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hst0
          subst hst0; simp [RAMData.set, Function.update_of_ne (emb8_ne_s7 d).symm]
      | bin op d a b =>
          simp only [shiftLiftInstr8, ramStep, hpc] at hst0
          split_ifs at hst0 <;>
            (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0; subst hst0)
          · simp [RAMData.set, Function.update_of_ne (emb8_ne_s7 d).symm]
          · trivial
      | load d a =>
          simp only [shiftLiftInstr8, ramStep, hpc, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hst0
          subst hst0; simp [RAMData.set, Function.update_of_ne (emb8_ne_s7 d).symm]
      | store a s =>
          simp only [shiftLiftInstr8, ramStep, hpc, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hst0
          subst hst0; rfl
      | jump t =>
          simp only [shiftLiftInstr8, ramStep, hpc, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hst0
          subst hst0; rfl
      | branch cnd t =>
          simp only [shiftLiftInstr8, ramStep, hpc, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hst0
          subst hst0; rfl
      | rand d hi =>
          simp only [shiftLiftInstr8, ramStep, hpc, simulateQ_bind, mem_support_bind_iff] at hst0
          obtain ⟨v, _, hv⟩ := hst0
          split_ifs at hv <;>
            (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv; subst hv)
          · simp [RAMData.set, Function.update_of_ne (emb8_ne_s7 d).symm]
          · trivial
      | query ptr len outR outLen =>
          simp only [shiftLiftInstr8, ramStep, hpc] at hst0
          split_ifs at hst0 with hFA
          · cases hDec : BitCodec.decode (α := W.Domain)
                (unpackWords w c.data.mem (c.data.regs (emb8 ptr)) (c.data.regs (emb8 len))) with
            | none =>
                rw [hDec] at hst0
                simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
                subst hst0; trivial
            | some qr =>
                rw [hDec] at hst0
                simp only [simulateQ_bind, mem_support_bind_iff] at hst0
                obtain ⟨ans, _, hans⟩ := hst0
                split_ifs at hans <;>
                  (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hans; subst hans)
                · simp [Function.update_of_ne (emb8_ne_s7 outLen).symm]
                · trivial
          · simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0
            subst hst0; trivial
      | «macro» _ _ _ _ _ =>
          simp only [shiftLiftInstr8, ramStep, hpc, RAMMacros.none] at hst0
          split_ifs at hst0 <;>
            (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0; subst hst0; trivial)
      | halt ptr len =>
          simp only [shiftLiftInstr8, ramStep, hpc] at hst0
          split_ifs at hst0 <;>
            (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst0; subst hst0)
          · rfl
          · trivial
    cases st0 with
    | fault => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hFin; subst hFin; trivial
    | halt out c' =>
        dsimp only at hPost hFin
        split_ifs at hFin <;> (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hFin; subst hFin)
        · exact hPost
        · trivial
    | next c' =>
        dsimp only at hPost hFin
        split_ifs at hFin <;> (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hFin; subst hFin)
        · exact hPost
        · trivial
  · rw [mem_supportAnsAt_pure_p] at hst; subst hst; trivial

/-- Strengthen `ramRunHaltsFlat_shiftLift8` with universal `RAMDataFits w` and `regs s7`
preservation across all shifted steps. -/
theorem ramRunHaltsFlat_shiftLift8_s7_ramDataFits {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w off Δt T₀ T Q S : ℕ} {p₀ : RAMProgram r} {p : RAMProgram (r + 8)}
    (hSlice : ∀ k < p₀.length, p[k + off]? = (p₀[k]?).map (shiftLiftInstr8 off))
    (hT : T₀ + Δt ≤ T) {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop} :
    ∀ (fuel₀ fuel qP qG wP : ℕ) {c : RAMCfg (r + 8)} {c₀ : RAMCfg r},
      fuel₀ ≤ fuel →
      CfgLiftRel off Δt c c₀ →
      RAMDataFits w c.data →
      ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel₀ qP qG wP c₀ →
      ramRunHaltsFlat W w p T Q S ansW memOK
        (fun out snap tU qP' qG' wP' =>
          tU ≤ T₀ + Δt ∧ post out (proj8 snap) (tU - Δt) qP' qG' wP' ∧
          RAMDataFits w snap.data ∧ snap.data.regs s7 = c.data.regs s7)
        fuel qP qG wP c
  | 0, _, _, _, _, _, _, _, _, _, h => False.elim h
  | fuel₀ + 1, 0, _, _, _, _, _, hFuel, _, _, _ => by omega
  | fuel₀ + 1, fuel + 1, qP, qG, wP, c, c₀, hFuel, hRel, hDF, ⟨ht0, hq0, hs0, hm0, hPre0, hNext0⟩ => by
      have hLt : c₀.pc < p₀.length := by
        by_contra hGe
        have hF : RAMStep.fault ∈ supportAnsAt (spec := W) ansW
            (ramStepWithin (spec := W) w RAMMacros.none T₀ p₀ c₀) := by
          simp [ramStepWithin, List.getElem?_eq_none (Nat.le_of_not_lt hGe), supportAnsAt]
        exact hNext0 .fault hF
      have hpc' : p[c.pc]? = (p₀[c₀.pc]?).map (shiftLiftInstr8 off) := by
        rw [hRel.1]; exact hSlice c₀.pc hLt
      have hpc0Some : p₀[c₀.pc]? = some p₀[c₀.pc] := List.getElem?_eq_getElem hLt
      have hpc'Some : p[c.pc]? = some (shiftLiftInstr8 off p₀[c₀.pc]) := by
        rw [hpc', hpc0Some]; rfl
      have hMemEq : c.data.mem = c₀.data.mem := by rw [← hRel.2.1]; rfl
      have hRegEq : ∀ j : Fin r, c.data.regs (emb8 j) = c₀.data.regs j := fun j => by
        rw [← hRel.2.1]; rfl
      have hPre : ramQueryPreOK w p Q S memOK c := by
        unfold ramQueryPreOK at hPre0 ⊢
        rw [hpc']
        cases hIns : p₀[c₀.pc]? with
        | none => trivial
        | some ins =>
            rw [hIns] at hPre0
            cases ins with
            | query ptr len o ol =>
                simpa [shiftLiftInstr8, hRegEq, hRel.2.2.2.1, hRel.2.2.2.2] using hPre0
            | _ => trivial
      refine ⟨by have := hRel.2.2.1; omega, hRel.2.2.2.1 ▸ hq0, hRel.2.2.2.2 ▸ hs0,
        hRel.2.2.2.2 ▸ hm0, hPre, fun st hst => ?_⟩
      obtain ⟨st₀, hst₀, hMatch⟩ := ramStepWithin_shiftLift8_support_mid hSlice hT hRel hLt st hst
      have hN₀ := hNext0 st₀ hst₀
      have hDFStep := ramDataFits_ramStepWithin (W := W) (ansW := ansW) hDF hst
      have hs7Step := ramStepWithin_shiftLift8_s7 (W := W) (ansW := ansW) hpc'Some st hst
      cases st₀ with
      | fault => exact False.elim hN₀
      | halt out₀ c₀' =>
          cases st with
          | fault => exact False.elim hMatch
          | next _ => exact False.elim hMatch
          | halt out c' =>
              obtain ⟨rfl, hRel'⟩ := hMatch
              have hTimeEq : c'.time - Δt = c₀'.time := by have := hRel'.2.2.1; omega
              have hProj : proj8 ⟨c'.data, c'.touched⟩ = ⟨c₀'.data, c₀'.touched⟩ := by
                simp only [proj8, hRel'.2.1, hRel'.2.2.2.2]
              refine ⟨by have := hRel'.2.2.1; have := hN₀.1; omega,
                hRel'.2.2.2.1 ▸ hN₀.2.1, hRel'.2.2.2.2 ▸ hN₀.2.2.1,
                hRel'.2.2.2.2 ▸ hN₀.2.2.2.1,
                by have := hRel'.2.2.1; have := hN₀.1; omega,
                by rw [hProj, hTimeEq]; exact hN₀.2.2.2.2, hDFStep, hs7Step⟩
      | next c₀' =>
          cases st with
          | fault => exact False.elim hMatch
          | halt _ _ => exact False.elim hMatch
          | next c' =>
              have hRel' : CfgLiftRel off Δt c' c₀' := hMatch
              have hDiffEq : c'.time - c.time - 1 = c₀'.time - c₀.time - 1 := by
                have := hRel.2.2.1; have := hRel'.2.2.1; omega
              dsimp only at hN₀ ⊢
              rw [hpc', hDiffEq]
              have hRec : ∀ {qP' qG' wP' : ℕ},
                  ramRunHaltsFlat W w p₀ T₀ Q S ansW memOK post fuel₀ qP' qG' wP' c₀' →
                  ramRunHaltsFlat W w p T Q S ansW memOK
                    (fun out snap tU qP'' qG'' wP'' =>
                      tU ≤ T₀ + Δt ∧ post out (proj8 snap) (tU - Δt) qP'' qG'' wP'' ∧
                      RAMDataFits w snap.data ∧ snap.data.regs s7 = c.data.regs s7)
                    fuel qP' qG' wP' c' := fun hN =>
                ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hs7Step⟩)
                  (ramRunHaltsFlat_shiftLift8_s7_ramDataFits hSlice hT fuel₀ fuel _ _ _
                    (by omega) hRel' hDFStep hN)
              cases hIns : p₀[c₀.pc]? with
              | none =>
                  rw [hIns] at hN₀
                  exact hRec hN₀
              | some ins =>
                  rw [hIns] at hN₀
                  cases ins with
                  | query ptr len o ol =>
                      simp only [Option.map_some, shiftLiftInstr8, hRegEq ptr, hRegEq len, hMemEq]
                      exact hRec hN₀
                  | _ =>
                      simp only [Option.map_some, shiftLiftInstr8]
                      exact hRec hN₀

/-- Pure `liftRegs8` transfer preserving `RAMDataFits w` and `regs s7`. -/
theorem liftRegs8_phaseHaltsFlat_s7_ramDataFits {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p₀ : RAMProgram r} {ansW : W.Domain → ℕ}
    {memOK : Finset ℕ → Prop} {qBufOK : ℕ → List Bool → Prop}
    {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot (r + 8)} {bs : List Bool}
    (hDF : RAMDataFits w snap.data)
    (hFlat : RAMPhaseHaltsFlat W w p₀ T Q S ansW memOK post (proj8 snap) bs)
    (hCan : RAMPhaseCanonQueriesWhere W w qBufOK p₀ T ansW (proj8 snap) bs) :
    RAMPhaseHaltsFlat W w (liftRegs8 p₀) T Q S ansW memOK
      (fun out snap' tU qP qG wP =>
        post out (proj8 snap') tU qP qG wP ∧ RAMDataFits w snap'.data ∧
        snap'.data.regs s7 = snap.data.regs s7) snap bs ∧
    RAMPhaseCanonQueriesWhere W w qBufOK (liftRegs8 p₀) T ansW snap bs ∧
    ∀ (P : (q : W.Domain) → W.Range q → Prop),
      (∀ q a, P q a → ShortAnsAt W ansW q a) →
      simulateQ (restrictAnsPred (spec := W) P)
        (Prod.map id proj8 <$>
          evalRAMPhase (spec := W) w RAMMacros.none (liftRegs8 p₀) T snap bs) =
      simulateQ (restrictAnsPred (spec := W) P)
        (evalRAMPhase (spec := W) w RAMMacros.none p₀ T (proj8 snap) bs) := by
  obtain ⟨c₁, hLoad₁, hRun₁⟩ := hFlat
  obtain ⟨c₀, hLoad₀, hRel⟩ := (ramLoad_proj8 w snap bs).2 c₁ hLoad₁
  have hDF₀ : RAMDataFits w c₀.data := ramDataFits_ramLoad hDF hLoad₀
  have hs7₀ : c₀.data.regs s7 = snap.data.regs s7 := by
    unfold ramLoad at hLoad₀; dsimp only at hLoad₀; split_ifs at hLoad₀; cases hLoad₀; rfl
  have hSlice : ∀ k < p₀.length, (liftRegs8 p₀)[k + 0]? = (p₀[k]?).map (shiftLiftInstr8 0) := by
    intro k hk; simp [liftRegs8, shiftLift8, hk]
  refine ⟨⟨c₀, hLoad₀, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨by simpa using h.2.1, h.2.2.1, h.2.2.2.trans hs7₀⟩)
      (ramRunHaltsFlat_shiftLift8_s7_ramDataFits hSlice (by omega) T T 0 0 0 le_rfl hRel hDF₀ hRun₁)⟩,
    fun c' hL' => by
      rw [hLoad₀] at hL'; cases hL'
      exact ramCanonQueriesWhere_shiftLift8_of_haltsFlat hSlice (by omega) T T 0 0 0 le_rfl hRel
        hRun₁ (hCan c₁ hLoad₁),
    fun P hP => evalRAMPhase_shiftLift8_restrictAnsPred hSlice (by omega) hP hLoad₀ hLoad₁
      (PureExec.refl c₀) hRel hRun₁⟩

/-- Extract `post` from `RAMPhaseHaltsFlat` on `support (simulateQ (restrictAnsPred P) (evalRAMPhase ...))`. -/
theorem post_of_haltsFlat_evalRAMPhase {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {P : (q : W.Domain) → W.Range q → Prop}
    (hP : ∀ q a, P q a → ShortAnsAt W ansW q a)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → ℕ → ℕ → ℕ → ℕ → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hFlat : RAMPhaseHaltsFlat W w p T Q S ansW memOK post snap bs)
    {pr : List Bool × RAMSnapshot r}
    (hpr : pr ∈ support (simulateQ (restrictAnsPred (spec := W) P)
      (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs))) :
    ∃ tU qP qG wP, post pr.1 pr.2 tU qP qG wP := by
  have go : ∀ (fuel qP qG wP : ℕ) (c : RAMCfg r),
      ramRunHaltsFlat W w p T Q S ansW memOK post fuel qP qG wP c →
      ∀ o ∈ supportAnsAt (spec := W) ansW (ramRunWithin (spec := W) w RAMMacros.none p T fuel c),
        ∃ out c' tU qP' qG' wP', o = some (out, c') ∧ post out ⟨c'.data, c'.touched⟩ tU qP' qG' wP' := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ h; exact False.elim h
    | succ fuel ih =>
        intro qP qG wP c ⟨_, _, _, _, _, hNext⟩ o ho
        rw [ramRunWithin.eq_def] at ho
        simp only [supportAnsAt, simulateQ_bind, mem_support_bind_iff] at ho
        obtain ⟨st, hst, hRest⟩ := ho
        have hN := hNext st hst
        cases st with
        | fault => exact False.elim hN
        | halt out c' =>
            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hRest
            exact ⟨out, c', c'.time, qP, qG, wP, hRest, hN.2.2.2.2⟩
        | next c' => exact ih _ _ _ c' hN o hRest
  have hprA := support_restrictAnsPred_mono hP _ pr hpr
  obtain ⟨c₀, hLoad, hRun⟩ := hFlat
  unfold evalRAMPhase ramRunPhase at hprA
  rw [hLoad] at hprA
  simp only [simulateQ_bind, mem_support_bind_iff] at hprA
  obtain ⟨o, ho, hEq⟩ := hprA
  obtain ⟨out, c', tU, qP', qG', wP', rfl, hPost⟩ := go T 0 0 0 c₀ hRun o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hEq
  subst hEq
  exact ⟨tU, qP', qG', wP', hPost⟩

private theorem list_getElem?_append3_left {α : Type} (a b c : List α) (j : ℕ) (hj : j < a.length) :
    (a ++ b ++ c)[j]? = a[j]? := by
  rw [List.append_assoc, List.getElem?_append_left hj]

end ExecHelpers

/-! ## §3. Amortized 5-Invariant `FlatCliSpec` Phase Pack (`hndlPrefixWrap_spec_parts`) -/

section SpecParts

private theorem invN_of_data_eq {S₀ : _root_.ReductionDsl.Sig}
    {w HB Δ Q k : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool} {σ : _root_.ReductionDsl.Ty S₀}
    {snap snap' : RAMSnapshot numRegs} {s : σ.denote}
    (hData : snap'.data = snap.data) (hInv : InvN w enc HB Δ Q σ k snap s) :
    InvN w enc HB Δ Q σ k snap' s := by
  obtain ⟨h1, h2, h3⟩ := hInv
  exact ⟨by rw [hData]; exact h1, by rw [hData]; exact h2, by rw [hData]; exact h3⟩

/-- Remaining `MPrimGA` query-count obligation for `hndlWrapInvPre`. -/
@[expose] def hndlWrapQPreNeed {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  (fuel * max (pack.qPreM 0) (pack.qPreM 1) +
      max pack.qC (pack.qR + qTot * max (pack.qPostM 0) (pack.qPostM 1)) + pack.qF ≤ qPRem) ∨
  (rem 0 * max (pack.qPreM 0) (pack.qPostM 0) + rem 1 * max (pack.qPreM 1) (pack.qPostM 1) +
      max pack.qC pack.qR + pack.qF ≤ qPRem)

/-- Remaining `MPrimGA` query-count obligation for `hndlWrapInvPaused`. -/
@[expose] def hndlWrapQPauNeed {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  (pack.qR + qTot * max (pack.qPostM 0) (pack.qPostM 1) + pack.qF ≤ qPRem) ∨
  (rem 0 * pack.qPostM 0 + rem 1 * pack.qPostM 1 + pack.qR + pack.qF ≤ qPRem)

/-- Remaining `MPrimGA` query-count obligation for `hndlWrapInvPost`. -/
@[expose] def hndlWrapQPostNeed {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (qPRem : ℕ) : Prop :=
  (fuel * max (pack.qPostM 0) (pack.qPostM 1) + pack.qF ≤ qPRem) ∨
  (rem 0 * pack.qPostM 0 + rem 1 * pack.qPostM 1 + pack.qF ≤ qPRem)

/-- Per-kind wrapped step time ceiling for `hndlPrefixWrapTransducer`. -/
@[expose] def hndlWrapTKMax (ℓ qep w n : ℕ) (R : TwoStageRAMTransducer) (k : Fin 2) : ℕ :=
  max (R.tPreK.getD k.val 0) (R.tPostK.getD k.val 0) + ramKindIO w (sessionIOBound ℓ qep n) +
    (16 + hndlPrefixWrapDelta ℓ qep n)

/-- Honest/reachable snapshot state predicates (reused directly in `FlatModelNoAbortPred`!). -/
@[expose] def hndlWrapHPre {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (_rem : Fin 2 → ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧
  RAMDataFits w snap_w.data ∧
  snap_w.data.regs s7 = 0 ∧
  ∃ s, hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k fuel (proj12 snap_w) s ∧
    hndlPrefixReach1 S ℓ qep n b qStart qs k fuel s

@[expose] def hndlWrapHPaused {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (gq : (BhGA S ℓ).Domain) (_rem : Fin 2 → ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  (∃ sid, gq = .inl (.inr (.startDR sid))) ∧
  (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n ∧
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧
  RAMDataFits w snap_w.data ∧
  snap_w.data.regs s7 = 0 ∧
  ∃ pv s, hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq (proj12 snap_w) pv s ∧
    hndlPrefixReachP S ℓ qep n b qStart qs gq pv s

@[expose] def hndlWrapHPost {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (_rem : Fin 2 → ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧
  RAMDataFits w snap_w.data ∧
  snap_w.data.regs s7 ≤ 1 ∧
  ∃ s, hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k fuel (proj12 snap_w) s ∧
    hndlPrefixReach2 S ℓ qep n b qStart qs fuel s

/-- 5 amortized invariants `(InvPre, InvPaused, InvDone, InvPost, InvFin)` for `hndlPrefixWrapTransducer`. -/
@[expose] def hndlWrapInvPre {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  fuel ≤ qTot ∧
  hndlWrapHPre pack fuel rem snap_w ∧
  rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
    R.tCD + (R.tRes + 16) + R.tFin + 9 * qPRem ≤ tRem ∧
  hndlWrapQPreNeed pack fuel rem qPRem ∧
  rem 0 * max (pack.wPreM 0) (pack.wPostM 0) + rem 1 * max (pack.wPreM 1) (pack.wPostM 1) +
    max pack.wC pack.wR + pack.wF ≤ wPRem ∧
  wPRem ≤ pack.W_R_exec

@[expose] def hndlWrapInvPaused {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (gq : (BhGA S ℓ).Domain) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  hndlWrapHPaused pack gq rem snap_w ∧
  rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
    (R.tRes + 16) + R.tFin + 9 * qPRem ≤ tRem ∧
  hndlWrapQPauNeed pack rem qPRem ∧
  rem 0 * pack.wPostM 0 + rem 1 * pack.wPostM 1 + pack.wR + pack.wF ≤ wPRem ∧
  wPRem ≤ pack.W_R_exec

@[expose] def hndlWrapInvDone {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧
  RAMDataFits w snap_w.data ∧
  snap_w.data.regs s7 = 0 ∧
  (∃ s, hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k qTot (proj12 snap_w) s ∧
    hndlPrefixReach2 S ℓ qep n b qStart qs qTot s) ∧
  R.tFin ≤ tRem ∧ pack.qF ≤ qPRem ∧ pack.wF ≤ wPRem ∧ wPRem ≤ pack.W_R_exec

@[expose] def hndlWrapInvPost {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  fuel ≤ qTot ∧
  hndlWrapHPost pack fuel rem snap_w ∧
  rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
    R.tFin + 9 * qPRem ≤ tRem ∧
  hndlWrapQPostNeed pack fuel rem qPRem ∧
  rem 0 * pack.wPostM 0 + rem 1 * pack.wPostM 1 + pack.wF ≤ wPRem ∧
  wPRem ≤ pack.W_R_exec

@[expose] def hndlWrapInvFin {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {qep w n : ℕ} {hWin : RAMWordWindow w}
    {hLaw : LawfulBitCodec Pt} {hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw}
    {hP : CryptoWellFormedPrimitivesδ MP.P} {hSpqr : SpqrOutBounded MP.P}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {k : ℕ}
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (tRem qPRem wPRem : ℕ)
    (snap_w : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r) :
    Prop :=
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
  (∀ a ∈ snap_w.touched, a < pack.S_R) ∧
  RAMDataFits w snap_w.data ∧
  snap_w.data.regs s7 ≤ 1 ∧
  (∃ m ≤ qTot, ∃ s, hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap_w) s ∧
    hndlPrefixReach2 S ℓ qep n b qStart qs m s) ∧
  R.tFin ≤ tRem ∧ pack.qF ≤ qPRem ∧ pack.wF ≤ wPRem ∧ wPRem ≤ pack.W_R_exec

set_option maxHeartbeats 400000 in
private theorem hndlPrefixWrap_spec_init {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let Q_R := 2 * CryptoVerification.E2E.Abstract.modelStepCostMin S ℓ qep b qStart qs
    let T_R_tot := pack.T_split + 9 * Q_R + (16 + hndlPrefixWrapDelta ℓ qep n) * (counts 0 + counts 1 + 1)
    let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.initP Rw.tInit Rw.tInit (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ snap₀ tU qP qG wP =>
          qG = 0 ∧ tU ≤ T_R_tot ∧ qP ≤ Q_R ∧ wP ≤ pack.W_R_exec ∧
          hndlWrapInvPre pack qTot counts (T_R_tot - tU) (Q_R - qP) (pack.W_R_exec - wP) snap₀)
        (RAMSnapshot.empty Rw.r) [] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.initP Rw.tInit ansChal (RAMSnapshot.empty Rw.r) [] := by
  intro Rw qDR qTot counts nIO nAns Q_R T_R_tot ansChal
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Δp := hndlPrefixWrapDelta ℓ qep n
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hFlat1Head : ∀ rl bs,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose.flatPrefixQBufOK1 Pt ℓ rl bs →
      bs.head? = some false := by
    rintro rl bs ⟨pq, rfl⟩; rfl
  have hKB := pack.hKB2
  have hSumT : R.tInit + R.tCD + (R.tRes + 16) + R.tFin + 9 * Q_R +
      counts 0 * hndlWrapTKMax ℓ qep w n R 0 + counts 1 * hndlWrapTKMax ℓ qep w n R 1 ≤ T_R_tot := by
    have hKB' := hKB.2.2
    rw [Fin.sum_univ_two] at hKB'
    dsimp only [hndlWrapTKMax, T_R_tot]
    simp only [Fin.val_zero, Fin.val_one] at hKB' ⊢
    change R.tInit + R.tCD + R.tRes + R.tFin +
      (counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO) +
        counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO)) ≤ pack.T_split at hKB'
    change R.tInit + R.tCD + (R.tRes + 16) + R.tFin + 9 * Q_R +
      counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO + (16 + Δp)) +
      counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO + (16 + Δp)) ≤
      pack.T_split + 9 * Q_R + (16 + Δp) * (counts 0 + counts 1 + 1)
    have h0 : counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO + (16 + Δp)) =
        counts 0 * (max (R.tPreK.getD 0 0) (R.tPostK.getD 0 0) + ramKindIO w nIO) + (16 + Δp) * counts 0 := by ring
    have h1 : counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO + (16 + Δp)) =
        counts 1 * (max (R.tPreK.getD 1 0) (R.tPostK.getD 1 0) + ramKindIO w nIO) + (16 + Δp) * counts 1 := by ring
    have h2 : (16 + Δp) * (counts 0 + counts 1 + 1) = (16 + Δp) * counts 0 + (16 + Δp) * counts 1 + (16 + Δp) := by ring
    rw [h0, h1, h2]
    clear * - hKB'; omega
  -- 1. initP
  obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hInit
  have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)
  obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon
    (snap_w := proj8 (RAMSnapshot.empty Rw.r)) hH' hCnt hWds hCan
  obtain ⟨hFlat8, hCan8, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits
    (snap := RAMSnapshot.empty Rw.r) ramDataFits_empty hFlat4 hCan4
  refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO false) hCan8⟩
  obtain ⟨c₀, hL, hRun⟩ := hFlat8
  refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) (ramRunHaltsFlat_mono_Q hQLe hRun)⟩
  obtain ⟨⟨htU, hqP, hwP, hqG, ⟨s₀, hI1, hR1⟩, hMem'⟩, hDF', hs7'⟩ := h
  have hqG0 : qG = 0 := hqG hFlat1Head
  have hQPre : hndlWrapQPreNeed pack qTot counts (Q_R - qP) := by
    unfold hndlWrapQPreNeed
    dsimp only [Q_R, qTot, qDR, counts]
    rcases pack.hQSum with hU | hK
    · exact Or.inl (by clear * - hU hqP; omega)
    · exact Or.inr (by clear * - hK hqP; omega)
  have hqP_le : qP ≤ Q_R := by
    dsimp only [Q_R]
    rcases pack.hQSum with hU | hK <;> omega
  have hWSum := pack.hWSum
  have hTInitLe : R.tInit + R.tCD + (R.tRes + 16) + R.tFin + 9 * Q_R +
      counts 0 * hndlWrapTKMax ℓ qep w n R 0 + counts 1 * hndlWrapTKMax ℓ qep w n R 1 ≤ T_R_tot := hSumT
  dsimp only [R, counts, T_R_tot, qTot, qDR] at hTInitLe htU ⊢
  dsimp only [counts, qDR] at hWSum
  exact ⟨hqG0, by clear * - htU hTInitLe; omega, hqP_le, by clear * - hwP hWSum; omega, le_rfl,
    ⟨hMem', hDF', hs7', s₀, hI1, hR1⟩, by clear * - htU hTInitLe; omega, hQPre,
    by clear * - hwP hWSum; omega, by clear * - hwP hWSum; omega⟩

set_option maxHeartbeats 800000 in
private theorem hndlPrefixWrap_spec_pre {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let nChMax := 18 * ℓ + 2 ^ 26
    ∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (gq : (BhGA S ℓ).Domain),
      hndlWrapInvPre pack (fuel + 1) rem tRem qPRem wPRem snap →
      0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tStep := stepFuel w Rw.tPre Rw.tPreK ws.game gq
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePreP tStep tStep (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun outBits snap' tU qP qG wP =>
          qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          match outBits with
          | true :: chBits =>
              chBits.length ≤ nChMax ∧
              (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
              hndlWrapInvPaused pack gq rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | false :: respBits =>
              respBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
                BitCodec.encode gq ++ respBits ∧
              hndlWrapInvPre pack fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | [] => True)
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.handlePreP tStep ansChal snap (BitCodec.encode gq) := by
  intro Rw ws nIO nAns ansChal nChMax
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Rw0 := wrapHaltCap2 ℓ R
  let nDh := min (min b.q_on b.q_total) S.N_dh
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw4 : 4 ≤ w := le_trans (by decide) hWin.1
  have hw64 : 64 ≤ w := hWin.1
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217_1 : Fits w (2 ^ 17 + 1) := lt_of_lt_of_le (by decide) hPow64
  have hCapSm_1 : Fits w (18 * ℓ + 2 ^ 26 + 1) := lt_of_lt_of_le (by omega) hPow64
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hFlat1Head : ∀ rl bs,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose.flatPrefixQBufOK1 Pt ℓ rl bs →
      bs.head? = some false := by
    rintro rl bs ⟨pq, rfl⟩; rfl
  have hLay : LayoutOK (compNatFB nIO) (compNatHB nIO) 2 60 := by
    unfold LayoutOK compNatFB compNatHB; omega
  have hKB := pack.hKB2
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  -- 2. handlePreP
  intro fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen rem' tStep
  obtain ⟨hFuelLe, ⟨hMemSnap, hDFSnap, hs7Snap, s, hI1, hR1⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
  have hStepEq : tStep = stepFuel w R.tPre R.tPreK ws.game gq + 32 :=
    (hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq).1
  have hStepLe : tStep ≤ hndlWrapTKMax ℓ qep w n R (bhQueryKind gq) := by
    rw [hStepEq]
    have h1 := stepFuel_le_kindMax (w := w) (nIO := nIO) (tMax := R.tPre) (game := ws.game)
      hKB.1 (k := bhQueryKind gq) rfl hLen
    change stepFuel w R.tPre R.tPreK ws.game gq ≤ R.tPreK.getD (bhQueryKind gq).val 0 + ramKindIO w nIO at h1
    dsimp only [hndlWrapTKMax, hndlPrefixWrapDelta]
    change stepFuel w R.tPre R.tPreK ws.game gq + 32 ≤
      max (R.tPreK.getD (bhQueryKind gq).val 0) (R.tPostK.getD (bhQueryKind gq).val 0) +
        ramKindIO w nIO + (16 + (nIO + 120))
    clear * - h1; omega
  have hKi : bhQueryKind gq = 0 ∨ bhQueryKind gq = 1 := by
    generalize bhQueryKind gq = ki; fin_cases ki <;> simp
  have hRemUpd :
      rem' 0 * hndlWrapTKMax ℓ qep w n R 0 + rem' 1 * hndlWrapTKMax ℓ qep w n R 1 +
        hndlWrapTKMax ℓ qep w n R (bhQueryKind gq) =
      rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 := by
    dsimp only [rem']
    rcases hKi with hk0 | hk1
    · rw [hk0] at hRemPos ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      cases hR0 : rem 0 with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
    · rw [hk1] at hRemPos ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      cases hR1 : rem 1 with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
  have hWUpd :
      rem' 0 * max (pack.wPreM 0) (pack.wPostM 0) + rem' 1 * max (pack.wPreM 1) (pack.wPostM 1) +
        pack.wPreM (bhQueryKind gq) ≤
      rem 0 * max (pack.wPreM 0) (pack.wPostM 0) + rem 1 * max (pack.wPreM 1) (pack.wPostM 1) := by
    dsimp only [rem']
    rcases hKi with hk0 | hk1
    · rw [hk0] at hRemPos ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      cases hR0 : rem 0 with
      | zero => omega
      | succ m =>
          have : pack.wPreM 0 ≤ max (pack.wPreM 0) (pack.wPostM 0) := le_max_left _ _
          simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
    · rw [hk1] at hRemPos ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      cases hR1 : rem 1 with
      | zero => omega
      | succ m =>
          have : pack.wPreM 1 ≤ max (pack.wPreM 1) (pack.wPostM 1) := le_max_left _ _
          simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
  have hQPreUpd : ∀ qP ≤ pack.qPreM (bhQueryKind gq),
      qP ≤ qPRem ∧ hndlWrapQPreNeed pack fuel rem' (qPRem - qP) ∧
      hndlWrapQPauNeed pack rem' (qPRem - qP) := by
    intro qP hqP
    rcases hQRem with hU | hK
    · have hStepQ : pack.qPreM (bhQueryKind gq) ≤ max (pack.qPreM 0) (pack.qPreM 1) := by
        rcases hKi with hk0 | hk1
        · rw [hk0]; exact le_max_left _ _
        · rw [hk1]; exact le_max_right _ _
      have hMul : (fuel + 1) * max (pack.qPreM 0) (pack.qPreM 1) =
          fuel * max (pack.qPreM 0) (pack.qPreM 1) + max (pack.qPreM 0) (pack.qPreM 1) :=
        Nat.succ_mul _ _
      exact ⟨by omega, Or.inl (by omega), Or.inl (by omega)⟩
    · have hRemQ :
          rem' 0 * max (pack.qPreM 0) (pack.qPostM 0) +
            rem' 1 * max (pack.qPreM 1) (pack.qPostM 1) + pack.qPreM (bhQueryKind gq) ≤
          rem 0 * max (pack.qPreM 0) (pack.qPostM 0) +
            rem 1 * max (pack.qPreM 1) (pack.qPostM 1) := by
        dsimp only [rem']
        rcases hKi with hk0 | hk1
        · rw [hk0] at hRemPos ⊢
          simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          cases hR0 : rem 0 with
          | zero => omega
          | succ m =>
              have : pack.qPreM 0 ≤ max (pack.qPreM 0) (pack.qPostM 0) := le_max_left _ _
              simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
        · rw [hk1] at hRemPos ⊢
          simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          cases hR1 : rem 1 with
          | zero => omega
          | succ m =>
              have : pack.qPreM 1 ≤ max (pack.qPreM 1) (pack.qPostM 1) := le_max_left _ _
              simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
      have hPostLe : rem' 0 * pack.qPostM 0 + rem' 1 * pack.qPostM 1 ≤
          rem' 0 * max (pack.qPreM 0) (pack.qPostM 0) +
            rem' 1 * max (pack.qPreM 1) (pack.qPostM 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right _ _))
          (Nat.mul_le_mul_left _ (le_max_right _ _))
      exact ⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩
  have hWPostLe : rem' 0 * pack.wPostM 0 + rem' 1 * pack.wPostM 1 ≤
      rem' 0 * max (pack.wPreM 0) (pack.wPostM 0) +
        rem' 1 * max (pack.wPreM 1) (pack.wPostM 1) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right _ _))
      (Nat.mul_le_mul_left _ (le_max_right _ _))
  -- Load input & execute 12-instr Stage-1 prologue dispatch
  have hBsLtSR : (BitCodec.encode gq).length + 1 < pack.S_R := by
    have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega
  have hFitBs : Fits w (BitCodec.encode gq).length := lt_trans (by omega) pack.hFitsSR
  have hWfLe : wordsFor w (BitCodec.encode gq).length ≤ (BitCodec.encode gq).length :=
    Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w _
  have hLoadFit : Fits w (BitCodec.encode gq).length ∧ Fits w ((packBits w (BitCodec.encode gq)).length + 1) := by
    rw [packBits_length hw0]
    exact ⟨hFitBs, lt_trans (by omega : wordsFor w (BitCodec.encode gq).length + 1 < pack.S_R) pack.hFitsSR⟩
  have hLoadW : ∃ c₀, ramLoad w snap (BitCodec.encode gq) = some c₀ := by
    unfold ramLoad; dsimp only; simp only [hLoadFit, and_self, ↓reduceIte]; exact ⟨_, rfl⟩
  obtain ⟨c₀, hLoad0⟩ := hLoadW
  have hC0Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ (∀ a ∈ c₀.touched, a < pack.S_R) := by
    have hL := hLoad0
    unfold ramLoad at hL; dsimp only at hL; simp only [hLoadFit, and_self, ↓reduceIte, Option.some.injEq] at hL
    subst hL
    refine ⟨rfl, rfl, rfl, fun a ha => ?_⟩
    simp only [Finset.mem_union, Finset.mem_range] at ha
    rcases ha with h1 | h2
    · exact hMemSnap a h1
    · rw [packBits_length hw0] at h2; omega
  have hCard0 : c₀.touched.card ≤ bankSz w :=
    Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.touched_card_le_of_lt
      (fun a ha => lt_of_lt_of_le (hC0Props.2.2.2 a ha) hSR_bank) le_rfl
  have hPreSlice : ∀ j < 12, Rw.handlePreP[j]? =
      (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))[j]? := fun j hj =>
    let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
    list_getElem?_append3_left (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))
      (shiftLift8 12 Rw0.handlePreP) (shiftLift8 (12 + Rw0.handlePreP.length) preRev)
      j (by simp [hj])
  dsimp only [tStep] at hStepEq hStepLe ⊢
  generalize hTstep_eq : stepFuel w Rw.tPre Rw.tPreK ws.game gq = Tstep at hStepEq hStepLe ⊢
  obtain ⟨stepsP, cP, hStepsP, eProl, hpcP, hTimeP, hQP, hTchP, hProjP, hs7P, hDFP⟩ :=
    hndlPrefixPrePrologue_dispatch (S := S) (ℓ := ℓ) (T := Tstep) (S_mem := bankSz w)
      (memOK := fun s => ∀ x ∈ s, x < bankSz w)
      hw64 hPreSlice hLoad0 hDFSnap (by omega) hCard0
      (fun a ha => lt_of_lt_of_le (hC0Props.2.2.2 a ha) hSR_bank)
  have hfEq : stepsP + (Tstep - stepsP) = Tstep := Nat.add_sub_cancel' (by omega)
  have hFitNIO : Fits w nIO :=
    lt_trans (by have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega) pack.hFitsSR
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · -- Branch 1: `.revealDhSecrets` → standalone zero-query `revDhPreProg`
    subst hRev
    have hkRev : fuel + qTot + 1 < qTot + qTot + 1 := by omega
    have hInvN : InvN w (aEnc ℓ Pt) (compNatHB nIO)
        (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k) (qTot + qTot + 1)
        (PrefixExecSigmaTy S ℓ Pt) ((fuel + qTot + 1) + 1) (proj12 snap) s :=
      (show (fuel + 1) + (qTot + 1) = (fuel + qTot + 1) + 1 by omega) ▸ hI1
    have hFuel0_ge : 120 * nIO + 10000000 ≤ stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)) :=
      pack.hFuelA1_ge
    generalize hT0_eq : stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)) = T0 at hStepEq hFuel0_ge
    have hSpecRev := revDhPreProg_spec (MPrimGA ℓ Pt + SessGA ℓ) hWin b qStart nIO
      (compNatFB nIO) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
      (qTot + qTot + 1) pack.S_R T0
      ansChal hNE hkRev hInvN hR1.2 hMemSnap (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR
      hnDhIO pack.hDelta_ge pack.hHmax_le hFuel0_ge
    have hHRev' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hSpecRev.2.2.2.2.1
    obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon
      (snap_w := (proj8 snap : RAMSnapshot (numRegs + 4))) hHRev' hSpecRev.2.2.2.2.2.1 hSpecRev.2.2.2.2.2.2.1
      (hSpecRev.2.2.2.2.2.2.2 (flatR2QBufOK Pt ℓ nIO (fun _ => True) false))
    obtain ⟨cRev4, hLoadRev4, hRunRev4⟩ := hFlat4
    obtain ⟨c0', hLoad0', hRel0⟩ := (ramLoad_proj8 w snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))).2 cRev4 hLoadRev4
    have hC0Eq : c0' = c₀ := Option.some.inj (hLoad0'.symm.trans hLoad0)
    subst c0'
    have hcRevPc0 : cRev4.pc = 0 := by have h1 := hRel0.1; have h2 := hC0Props.1; omega
    have hcRevTime0 : cRev4.time = 0 := by have h1 := hRel0.2.2.1; have h2 := hC0Props.2.1; omega
    have hIsRevT : isRevDhBh (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) = true :=
      (isRevDhBh_eq_true_iff _).mpr rfl
    have hpcPRev : cP.pc = 12 + Rw0.handlePreP.length := by simpa [hIsRevT] using hpcP
    have hRelP : CfgLiftRel (12 + Rw0.handlePreP.length) stepsP cP cRev4 :=
      ⟨by rw [hpcPRev, hcRevPc0, Nat.zero_add], hProjP.trans hRel0.2.1,
        by rw [hTimeP, hcRevTime0, Nat.zero_add], by rw [hQP, ← hC0Props.2.2.1]; exact hRel0.2.2.2.1,
        hTchP.trans hRel0.2.2.2.2⟩
    have hSliceRev : ∀ j < (liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)).length,
        Rw.handlePreP[j + (12 + Rw0.handlePreP.length)]? =
          ((liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh))[j]?).map
            (shiftLiftInstr8 (12 + Rw0.handlePreP.length)) := by
      intro j _
      let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
      have hL : (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length)).length +
          (shiftLift8 12 Rw0.handlePreP).length = 12 + Rw0.handlePreP.length := by
        rw [hndlPrefixPrePrologue_length, shiftLift8_length]
      have hG := list_getElem?_append3_right
        (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))
        (shiftLift8 12 Rw0.handlePreP) (shiftLift8 (12 + Rw0.handlePreP.length) preRev) j
      rw [hL] at hG
      exact hG.trans List.getElem?_map
    have hTRev : T0 + stepsP ≤ Tstep := by omega
    have hRun8 := ramRunHaltsFlat_shiftLift8_s7_ramDataFits hSliceRev hTRev _ (Tstep - stepsP) 0 0 0 (by omega)
      hRelP hDFP (ramRunHaltsFlat_mono_Q (Nat.zero_le Tstep) hRunRev4)
    have hCan8 := ramCanonQueriesWhere_shiftLift8_of_haltsFlat hSliceRev hTRev _ (Tstep - stepsP)
      0 0 0 (by omega) hRelP (ramRunHaltsFlat_mono_Q (Nat.zero_le Tstep) hRunRev4)
      (hCan4 cRev4 hLoadRev4)
    refine ⟨⟨c₀, hLoad0, ?_⟩, fun c' hL' => by
      rw [hLoad0] at hL'; cases hL'
      have hC := eProl.ramCanonQueriesWhere hCan8; rwa [hfEq] at hC⟩
    have hR := pureExec_ramRunHaltsFlat eProl (by omega) hRun8
    rw [hfEq] at hR
    refine ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hR
    obtain ⟨_, ⟨htU, hqP0, hwP0, hqG0_fn, hOutEq, hInvNext, hMemNext⟩, hDF', hs7'⟩ := h
    have hqP' : qP = 0 := Nat.le_zero.mp hqP0
    have hwP' : wP = 0 := Nat.le_zero.mp hwP0
    have hqG' : qG = 0 :=
      hqG0_fn (fun _ _ h => by
        rcases h with ⟨pq, rfl⟩ | h2
        · rfl
        · cases h2.1)
    have hQU := hQPreUpd 0 (Nat.zero_le _)
    subst hOutEq
    have hSig : BitCodec.encode (⟨.inl (.inl .revealDhSecrets), ws.game.decR (.inl (.inl .revealDhSecrets))
          (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
            (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
            (extractDhSecretsResp S ℓ Pt nDh s))⟩ : Σ q', (BhGA S ℓ).Range q') =
        BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) ++
          @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
            (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
            (extractDhSecretsResp S ℓ Pt nDh s) := by
      rw [bhGA_encode_sigma_eq S ℓ _ _]; dsimp only [ws, prefixWire, nDh]; rw [hSpecRev.2.1]
    have htU_le : tU ≤ Tstep := by omega
    change rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
      R.tCD + (R.tRes + 16) + R.tFin + 9 * qPRem ≤ tRem at hTRem
    have hTSub : rem' 0 * hndlWrapTKMax ℓ qep w n R 0 + rem' 1 * hndlWrapTKMax ℓ qep w n R 1 +
        R.tCD + (R.tRes + 16) + R.tFin + 9 * (qPRem - qP) ≤ tRem - tU := by omega
    refine ⟨hqG', by omega, by omega, by omega, hSpecRev.1, hSig,
      by omega, ⟨hMemNext, hDF', (hs7'.trans hs7P).trans hs7Snap, s, hInvNext, hndlPrefixReach1_step_down hR1⟩,
      hTSub, hqP' ▸ hQU.2.1, by omega, by omega⟩
  · -- Branch 2: ALL non-`.revealDhSecrets` queries `gq` (including `SM.corr`!) → `shiftLift8 12 Rw0.handlePreP`
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPre fuel (proj12 snap) s gq (by omega) hI1 hR1 hMemSnap hLen
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)
    obtain ⟨bTag, tl, hEncEq, _, _⟩ := bhGA_encode_cons S ℓ gq
    generalize hT0_eq : stepFuel w R.tPre R.tPreK ws.game gq = T0 at hStepEq hQLe hH' hCnt hWds hCan
    obtain ⟨hFlat4, hCan4, _⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
      (snap_w := (proj8 snap : RAMSnapshot (R.r + 4)))
      (cap0 := 2 ^ 17 + 1) (cap1 := 18 * ℓ + 2 ^ 26 + 1)
      hw4 hCap217_1 hCapSm_1 hQLe (hEncEq ▸ hH') (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
    rw [← hEncEq] at hFlat4 hCan4
    obtain ⟨cMid4, hLoadMid4, hRunMid4⟩ := hFlat4
    obtain ⟨c0', hLoad0', hRel0⟩ := (ramLoad_proj8 w snap (BitCodec.encode gq)).2 cMid4 hLoadMid4
    have hC0Eq : c0' = c₀ := Option.some.inj (hLoad0'.symm.trans hLoad0)
    subst c0'
    have hIsRevF : isRevDhBh gq = false := by
      cases hR : isRevDhBh gq with
      | false => rfl
      | true => exact absurd ((isRevDhBh_eq_true_iff gq).mp hR) hRev
    have hpcP12 : cP.pc = 12 := by simpa [hIsRevF] using hpcP
    have hcMidPc0 : cMid4.pc = 0 := by have h1 := hRel0.1; have h2 := hC0Props.1; omega
    have hcMidTime0 : cMid4.time = 0 := by have h1 := hRel0.2.2.1; have h2 := hC0Props.2.1; omega
    have hRelP : CfgLiftRel 12 stepsP cP cMid4 :=
      ⟨by rw [hpcP12, hcMidPc0, Nat.zero_add], hProjP.trans hRel0.2.1,
        by rw [hTimeP, hcMidTime0, Nat.zero_add], by rw [hQP, ← hC0Props.2.2.1]; exact hRel0.2.2.2.1,
        hTchP.trans hRel0.2.2.2.2⟩
    have hSliceMid : ∀ j < Rw0.handlePreP.length,
        Rw.handlePreP[j + 12]? = (Rw0.handlePreP[j]?).map (shiftLiftInstr8 12) := by
      intro j hj
      let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
      have hG := list_getElem?_append3_mid
        (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))
        (shiftLift8 12 Rw0.handlePreP) (shiftLift8 (12 + Rw0.handlePreP.length) preRev)
        j (by rw [shiftLift8_length]; exact hj)
      rw [hndlPrefixPrePrologue_length] at hG
      exact hG.trans List.getElem?_map
    have hTMid : (T0 + 16) + stepsP ≤ Tstep := by omega
    have hQMid : T0 + 16 ≤ Tstep := by omega
    have hRun8 := ramRunHaltsFlat_shiftLift8_s7_ramDataFits hSliceMid hTMid _ (Tstep - stepsP) 0 0 0 (by omega)
      hRelP hDFP (ramRunHaltsFlat_mono_Q hQMid hRunMid4)
    have hCan8 := ramCanonQueriesWhere_shiftLift8_of_haltsFlat hSliceMid hTMid _ (Tstep - stepsP)
      0 0 0 (by omega) hRelP (ramRunHaltsFlat_mono_Q hQMid hRunMid4) (hCan4 cMid4 hLoadMid4)
    refine ⟨⟨c₀, hLoad0, ?_⟩, ramPhaseCanonQueriesWhere_mono
        (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO false)
        (fun c' hL' => by
          rw [hLoad0] at hL'; cases hL'
          have hC := eProl.ramCanonQueriesWhere hCan8; rwa [hfEq] at hC)⟩
    have hR := pureExec_ramRunHaltsFlat eProl (by omega) hRun8
    rw [hfEq] at hR
    refine ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hR
    obtain ⟨_, ⟨htU, hqP, hwP, hqG, hOut⟩, hDF', hs7'⟩ := h
    have htU_le : tU ≤ Tstep := by omega
    change rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
      R.tCD + (R.tRes + 16) + R.tFin + 9 * qPRem ≤ tRem at hTRem
    have hTSub : rem' 0 * hndlWrapTKMax ℓ qep w n R 0 + rem' 1 * hndlWrapTKMax ℓ qep w n R 1 +
        R.tCD + (R.tRes + 16) + R.tFin + 9 * (qPRem - qP) ≤ tRem - tU := by omega
    have hTPau : rem' 0 * hndlWrapTKMax ℓ qep w n R 0 + rem' 1 * hndlWrapTKMax ℓ qep w n R 1 +
        (R.tRes + 16) + R.tFin + 9 * (qPRem - qP) ≤ tRem - tU := by omega
    have hqG0 : qG = 0 := hqG hFlat1Head
    have hQU := hQPreUpd qP hqP
    refine ⟨hqG0, by omega, hQU.1, by omega, ?_⟩
    rcases hOut with rfl | ⟨hOutLen, hPost, hMem'⟩
    · trivial
    · cases out with
      | nil => trivial
      | cons bOut tlOut =>
          cases bOut with
          | true =>
              simp only [List.length_cons] at hOutLen
              have hChLen : tlOut.length ≤ nChMax := by
                cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hOutLen <;>
                  dsimp only [nChMax] <;> omega
              exact ⟨hChLen, hPost.2.2.1,
                ⟨hPost.1, hLen, hMem', hDF', (hs7'.trans hs7P).trans hs7Snap, hPost.2.2.2⟩,
                hTPau, hQU.2.2, by omega, by omega⟩
          | false =>
              have hSig : BitCodec.encode (⟨gq, ws.game.decR gq tlOut⟩ : Σ q', (BhGA S ℓ).Range q') =
                  BitCodec.encode gq ++ tlOut := by
                rw [bhGA_encode_sigma_eq S ℓ gq _, ← hPost.1]
              have hRespLen : tlOut.length ≤ hndlBhAnsBudget S ℓ b qStart gq := by
                have hSh := hPost.2.1.1
                unfold ShortAnsAt at hSh
                rw [hSig, List.length_append] at hSh
                have hTightLe := bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart gq
                omega
              exact ⟨hRespLen, hSig, by omega,
                ⟨hMem', hDF', (hs7'.trans hs7P).trans hs7Snap, hPost.2.2⟩,
                hTSub, hQU.2.1, by omega, by omega⟩

set_option maxHeartbeats 400000 in
private theorem hndlPrefixWrap_spec_cd {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    ∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (bOut : Bool),
      hndlWrapInvPre pack fuel rem tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.chDoneP Rw.tCD Rw.tCD (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun chBits snap' tU qP qG wP =>
          qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
          hndlWrapInvDone pack (tRem - tU) (qPRem - qP) (wPRem - wP) snap')
        snap [bOut] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.chDoneP Rw.tCD ansChal snap [bOut] := by
  intro Rw nIO nAns ansChal
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hFlat1Head : ∀ rl bs,
      Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixWordsClose.flatPrefixQBufOK1 Pt ℓ rl bs →
      bs.head? = some false := by
    rintro rl bs ⟨pq, rfl⟩; rfl
  -- 3. chDoneP
  intro fuel rem tRem qPRem wPRem snap bOut hInv
  obtain ⟨hFuelLe, ⟨hMemSnap, hDFSnap, hs7Snap, s, hI1, hR1⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
  obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hCD fuel (proj12 snap) s bOut hFuelLe hI1 hR1 hMemSnap
  have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)
  obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := proj8 snap) hH' hCnt hWds hCan
  obtain ⟨hFlat8, hCan8, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDFSnap hFlat4 hCan4
  refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO false) hCan8⟩
  obtain ⟨c₀, hL, hRun⟩ := hFlat8
  refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) (ramRunHaltsFlat_mono_Q hQLe hRun)⟩
  obtain ⟨⟨htU, hqP, hwP, hqG, ⟨hDec, s₂, hI2, hR2⟩, hMem'⟩, hDF', hs7'⟩ := h
  have hQDone : qP ≤ qPRem ∧ pack.qF ≤ qPRem - qP := by
    rcases hQRem with hU | hK <;> exact ⟨by omega, by omega⟩
  exact ⟨hqG hFlat1Head, by omega, hQDone.1, by omega, hDec,
    hMem', hDF', hs7'.trans hs7Snap, ⟨s₂, hI2, hR2⟩, by omega, hQDone.2, by omega, by omega⟩

set_option maxHeartbeats 400000 in
private theorem hndlPrefixWrap_spec_res {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    ∀ (gq : (BhGA S ℓ).Domain) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r),
      hndlWrapInvPaused pack gq rem tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.resumeP Rw.tRes Rw.tRes (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun respBits snap' tU qP _ wP =>
          tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (respBits = [] ∨
            (respBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
             BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
               BitCodec.encode gq ++ respBits ∧
             hndlWrapInvPost pack qTot rem (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
        snap [flip] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.resumeP Rw.tRes ansChal snap [flip] := by
  intro Rw ws qDR qTot nIO nAns ansChal
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  -- 4. resumeP
  intro gq rem tRem qPRem wPRem snap hInv
  obtain ⟨⟨hPau, hLen, hMemSnap, hDFSnap, hs7Snap, pv, s, hIP, hRP⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
  obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq (proj12 snap) pv s flip hPau hLen hIP hRP hMemSnap
  have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)
  obtain ⟨hFlat4, hCan4, _⟩ := wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17)
    hw0 hCap217 hQLe hH' hCnt hWds hCan
  obtain ⟨hFlat8, hCan8, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDFSnap hFlat4 hCan4
  refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO true) hCan8⟩
  obtain ⟨c₀, hL, hRun⟩ := hFlat8
  refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hRun⟩
  obtain ⟨⟨htU, hqP, hwP, _, hOut⟩, hDF', hs7'⟩ := h
  have hQRes : qP ≤ qPRem ∧ hndlWrapQPostNeed pack qTot rem (qPRem - qP) := by
    unfold hndlWrapQPauNeed at hQRem
    unfold hndlWrapQPostNeed
    dsimp only [qTot, qDR] at hQRem ⊢
    rcases hQRem with hU | hK
    · exact ⟨by clear * - hU hqP; omega, Or.inl (by clear * - hU hqP; omega)⟩
    · exact ⟨by clear * - hK hqP; omega, Or.inr (by clear * - hK hqP; omega)⟩
  have h217Le : 2 ^ 17 ≤ hndlBhAnsBudget S ℓ b qStart gq := by
    rcases hPau with ⟨sid, rfl⟩
    have h1 : 2 ^ 17 ≤ bhAnsBudgetTight S ℓ (.inl (.inr (.startDR sid))) := by
      dsimp [bhAnsBudgetTight]; omega
    exact h1.trans (bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart _)
  refine ⟨by omega, hQRes.1, by omega, ?_⟩
  rcases hOut with rfl | ⟨hOutLen, ⟨hEnc, _, s₂, hI2, hR2⟩, hMem'⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hOutLen.trans h217Le, by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hEnc],
      le_rfl, ⟨hMem', hDF', by omega, s₂, hI2, hR2⟩, by omega, hQRes.2, by omega, by omega⟩

set_option maxHeartbeats 800000 in
private theorem hndlPrefixWrap_spec_post {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    ∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (gq : (BhGA S ℓ).Domain),
      hndlWrapInvPost pack (fuel + 1) rem tRem qPRem wPRem snap →
      0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tStep := stepFuel w Rw.tPost Rw.tPostK ws.game gq
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePostP tStep tStep (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun respBits snap' tU qP _ wP =>
          tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (respBits = [] ∨
            (respBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
             BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
               BitCodec.encode gq ++ respBits ∧
             hndlWrapInvPost pack fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.handlePostP tStep ansChal snap (BitCodec.encode gq) := by
  intro Rw ws nIO nAns ansChal
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qTot := b.q_total + qStart + qDR
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Rw0 := wrapHaltCap2 ℓ R
  let nDh := min (min b.q_on b.q_total) S.N_dh
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw4 : 4 ≤ w := le_trans (by decide) hWin.1
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hnAns1 : 1 ≤ nAns := by dsimp only [nAns]; unfold sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  have hLawM := lawful_mPrimG_domain ℓ Pt hLaw
  have hLawS := lawful_sessG_domain ℓ
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
  have hCapSm : Fits w (18 * ℓ + 2 ^ 26) := lt_of_lt_of_le (by omega) hPow64
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → (∀ x ∈ s₂, x < bankSz w) → (∀ x ∈ s₁, x < bankSz w) :=
    fun _ _ hsub hs x hx => hs x (hsub hx)
  have hLay : LayoutOK (compNatFB nIO) (compNatHB nIO) 2 60 := by
    unfold LayoutOK compNatFB compNatHB; omega
  have hKB := pack.hKB2
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  -- 5. handlePostP
  intro fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen rem' tStep
  obtain ⟨hFuelLe, ⟨hMemSnap, hDFSnap, hs7Snap, s, hI2, hR2⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
  have hFuelInfo := hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq
  have hStepRevLe : stepFuel w R.tPost R.tPostK ws.game gq + 16 ≤ tStep := hFuelInfo.2.1
  have hStepTenLe : 10 * stepFuel w Rw0.tPost Rw0.tPostK ws.game gq + nIO + 120 ≤ tStep :=
    hFuelInfo.2.2 hLen
  have hT0Max : stepFuel w R.tPost R.tPostK ws.game gq + 16 + nIO + 83 ≤
      hndlWrapTKMax ℓ qep w n R (bhQueryKind gq) := by
    have h1 := stepFuel_le_kindMax (w := w) (nIO := nIO) (tMax := R.tPost) (game := ws.game)
      hKB.2.1 (k := bhQueryKind gq) rfl hLen
    change stepFuel w R.tPost R.tPostK ws.game gq ≤ R.tPostK.getD (bhQueryKind gq).val 0 + ramKindIO w nIO at h1
    dsimp only [hndlWrapTKMax, hndlPrefixWrapDelta]
    change stepFuel w R.tPost R.tPostK ws.game gq + 16 + nIO + 83 ≤
      max (R.tPreK.getD (bhQueryKind gq).val 0) (R.tPostK.getD (bhQueryKind gq).val 0) +
        ramKindIO w nIO + (16 + (nIO + 120))
    clear * - h1; omega
  have hKi : bhQueryKind gq = 0 ∨ bhQueryKind gq = 1 := by
    generalize bhQueryKind gq = ki; fin_cases ki <;> simp
  have hRemUpd :
      rem' 0 * hndlWrapTKMax ℓ qep w n R 0 + rem' 1 * hndlWrapTKMax ℓ qep w n R 1 +
        hndlWrapTKMax ℓ qep w n R (bhQueryKind gq) =
      rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 := by
    dsimp only [rem']
    rcases hKi with hk0 | hk1
    · rw [hk0] at hRemPos ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      cases hR0 : rem 0 with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
    · rw [hk1] at hRemPos ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      cases hR1 : rem 1 with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
  have hWUpd :
      rem' 0 * pack.wPostM 0 + rem' 1 * pack.wPostM 1 + pack.wPostM (bhQueryKind gq) =
      rem 0 * pack.wPostM 0 + rem 1 * pack.wPostM 1 := by
    dsimp only [rem']
    rcases hKi with hk0 | hk1
    · rw [hk0] at hRemPos ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      cases hR0 : rem 0 with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
    · rw [hk1] at hRemPos ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      cases hR1 : rem 1 with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
  have hQPostUpd : ∀ qP ≤ pack.qPostM (bhQueryKind gq),
      qP ≤ qPRem ∧ hndlWrapQPostNeed pack fuel rem' (qPRem - qP) := by
    intro qP hqP
    rcases hQRem with hU | hK
    · have hStepQ : pack.qPostM (bhQueryKind gq) ≤ max (pack.qPostM 0) (pack.qPostM 1) := by
        rcases hKi with hk0 | hk1
        · rw [hk0]; exact le_max_left _ _
        · rw [hk1]; exact le_max_right _ _
      have hMul : (fuel + 1) * max (pack.qPostM 0) (pack.qPostM 1) =
          fuel * max (pack.qPostM 0) (pack.qPostM 1) + max (pack.qPostM 0) (pack.qPostM 1) :=
        Nat.succ_mul _ _
      exact ⟨by omega, Or.inl (by omega)⟩
    · have hRemQ :
          rem' 0 * pack.qPostM 0 + rem' 1 * pack.qPostM 1 + pack.qPostM (bhQueryKind gq) =
          rem 0 * pack.qPostM 0 + rem 1 * pack.qPostM 1 := by
        dsimp only [rem']
        rcases hKi with hk0 | hk1
        · rw [hk0] at hRemPos ⊢
          simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          cases hR0 : rem 0 with
          | zero => omega
          | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
        · rw [hk1] at hRemPos ⊢
          simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          cases hR1 : rem 1 with
          | zero => omega
          | succ m => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
      exact ⟨by omega, Or.inr (by omega)⟩
  dsimp only [tStep] at hStepRevLe hStepTenLe ⊢
  generalize hTstep_eq : stepFuel w Rw.tPost Rw.tPostK ws.game gq = Tstep at hStepRevLe hStepTenLe ⊢
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · -- Branch 1: `.revealDhSecrets` → standalone zero-query `revDhPostProg`
    subst hRev
    have hBsLtSR : (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)).length + 1 < pack.S_R := by
      have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega
    have hFitBs : Fits w (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)).length :=
      lt_trans (by omega) pack.hFitsSR
    have hWfLe : wordsFor w (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)).length ≤
        (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)).length :=
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w _
    have hLoadFit : Fits w (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)).length ∧
        Fits w ((packBits w (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))).length + 1) := by
      rw [packBits_length hw0]
      exact ⟨hFitBs, lt_trans (by omega) pack.hFitsSR⟩
    have hLoadW : ∃ c₀, ramLoad w snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) = some c₀ := by
      unfold ramLoad; dsimp only; simp only [hLoadFit, and_self, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨c₀, hLoad0⟩ := hLoadW
    have hC0Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ (∀ a ∈ c₀.touched, a < pack.S_R) := by
      have hL := hLoad0
      unfold ramLoad at hL; dsimp only at hL; simp only [hLoadFit, and_self, ↓reduceIte, Option.some.injEq] at hL
      subst hL
      refine ⟨rfl, rfl, rfl, fun a ha => ?_⟩
      simp only [Finset.mem_union, Finset.mem_range] at ha
      rcases ha with h1 | h2
      · exact hMemSnap a h1
      · rw [packBits_length hw0] at h2; omega
    have hCard0 : c₀.touched.card ≤ bankSz w :=
      Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.touched_card_le_of_lt
        (fun a ha => lt_of_lt_of_le (hC0Props.2.2.2 a ha) hSR_bank) le_rfl
    let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
    have hProlSlice : ∀ j < 13, Rw.handlePostP[j]? =
        (hndlPrefixPostPrologue (r := Rw0.r) (13 + Rw0.handlePostP.length))[j]? :=
      fun j hj => wrapSessFsGuardProg_getElem?_prol Rw0.handlePostP postRev hj
    obtain ⟨stepsP, cP, hStepsP, eProl, hpcP, hTimeP, hQP, hTchP, hProjP, _, hs7P, hDFP⟩ :=
      hndlPrefixPostPrologue_dispatch (S := S) (ℓ := ℓ) (T := Tstep) (S_mem := bankSz w)
        (memOK := fun s => ∀ x ∈ s, x < bankSz w)
        hw64 hProlSlice hLoad0 hDFSnap (by omega) hCard0
        (fun a ha => lt_of_lt_of_le (hC0Props.2.2.2 a ha) hSR_bank)
    have hfEq : stepsP + (Tstep - stepsP) = Tstep := Nat.add_sub_cancel' (by omega)
    have hFitNIO : Fits w nIO :=
      lt_trans (by have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega) pack.hFitsSR
    have hkRev : fuel < qTot + qTot + 1 := by omega
    have hFuel0_ge : 120 * nIO + 10000000 ≤ stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)) :=
      pack.hFuelA2_ge
    generalize hT0_eq : stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)) = T0 at hStepRevLe hT0Max hFuel0_ge
    have hSpecRev := revDhPostProg_spec (MPrimGA ℓ Pt + SessGA ℓ) hWin b qStart nIO
      (compNatFB nIO) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
      (qTot + qTot + 1) pack.S_R T0
      ansChal hNE hkRev hI2 hR2.2 hMemSnap (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR
      hnDhIO pack.hDelta_ge pack.hHmax_le hFuel0_ge
    have hHRev' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hSpecRev.2.2.2.2.1
    obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon
      (snap_w := (proj8 snap : RAMSnapshot (numRegs + 4))) hHRev' hSpecRev.2.2.2.2.2.1 hSpecRev.2.2.2.2.2.2.1
      (hSpecRev.2.2.2.2.2.2.2 (flatR2QBufOK Pt ℓ nIO (fun _ => True) true))
    obtain ⟨cRev4, hLoadRev4, hRunRev4⟩ := hFlat4
    obtain ⟨c0', hLoad0', hRel0⟩ := (ramLoad_proj8 w snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))).2 cRev4 hLoadRev4
    have hC0Eq : c0' = c₀ := Option.some.inj (hLoad0'.symm.trans hLoad0)
    subst c0'
    have hcRevPc0 : cRev4.pc = 0 := by have h1 := hRel0.1; have h2 := hC0Props.1; omega
    have hcRevTime0 : cRev4.time = 0 := by have h1 := hRel0.2.2.1; have h2 := hC0Props.2.1; omega
    have hIsRevT : isRevDhBh (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) = true :=
      (isRevDhBh_eq_true_iff _).mpr rfl
    have hpcPRev : cP.pc = 13 + Rw0.handlePostP.length := by simpa [hIsRevT] using hpcP
    have hRelP : CfgLiftRel (13 + Rw0.handlePostP.length) stepsP cP cRev4 :=
      ⟨by rw [hpcPRev, hcRevPc0, Nat.zero_add], hProjP.trans hRel0.2.1,
        by rw [hTimeP, hcRevTime0, Nat.zero_add], by rw [hQP, ← hC0Props.2.2.1]; exact hRel0.2.2.2.1,
        hTchP.trans hRel0.2.2.2.2⟩
    have hSliceRev : ∀ j < postRev.length,
        Rw.handlePostP[j + (13 + Rw0.handlePostP.length)]? =
          (postRev[j]?).map (shiftLiftInstr8 (13 + Rw0.handlePostP.length)) := by
      intro j hj
      have hG := wrapSessFsGuardProg_getElem?_rev (w := w) Rw0.handlePostP postRev hj
      change (wrapSessFsGuardProg w Rw0.handlePostP postRev)[j + (13 + Rw0.handlePostP.length)]? = _
      rw [hG]
      unfold shiftLift8
      exact List.getElem?_map
    have hTRev : T0 + stepsP ≤ Tstep := by omega
    have hRun8 := ramRunHaltsFlat_shiftLift8_s7_ramDataFits hSliceRev hTRev _ (Tstep - stepsP) 0 0 0 (by omega)
      hRelP hDFP (ramRunHaltsFlat_mono_Q (Nat.zero_le Tstep) hRunRev4)
    have hCan8 := ramCanonQueriesWhere_shiftLift8_of_haltsFlat hSliceRev hTRev _ (Tstep - stepsP)
      0 0 0 (by omega) hRelP (ramRunHaltsFlat_mono_Q (Nat.zero_le Tstep) hRunRev4)
      (hCan4 cRev4 hLoadRev4)
    refine ⟨⟨c₀, hLoad0, ?_⟩, fun c' hL' => by
      rw [hLoad0] at hL'; cases hL'
      have hC := eProl.ramCanonQueriesWhere hCan8; rwa [hfEq] at hC⟩
    have hR := pureExec_ramRunHaltsFlat eProl (by omega) hRun8
    rw [hfEq] at hR
    refine ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hR
    obtain ⟨htU_step, ⟨_, hqP0, hwP0, _, hOutEq, hInvNext, hMemNext⟩, hDF', hs7'⟩ := h
    have hqP' : qP = 0 := Nat.le_zero.mp hqP0
    have hwP' : wP = 0 := Nat.le_zero.mp hwP0
    have hQU := hQPostUpd 0 (Nat.zero_le _)
    subst hOutEq
    have hSig : BitCodec.encode (⟨.inl (.inl .revealDhSecrets), ws.game.decR (.inl (.inl .revealDhSecrets))
          (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
            (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
            (extractDhSecretsResp S ℓ Pt nDh s))⟩ : Σ q', (BhGA S ℓ).Range q') =
        BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) ++
          @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
            (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
            (extractDhSecretsResp S ℓ Pt nDh s) := by
      rw [bhGA_encode_sigma_eq S ℓ _ _]; dsimp only [ws, prefixWire, nDh]; rw [hSpecRev.2.1]
    change rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
      R.tFin + 9 * qPRem ≤ tRem at hTRem
    have hTSub : rem' 0 * hndlWrapTKMax ℓ qep w n R 0 + rem' 1 * hndlWrapTKMax ℓ qep w n R 1 +
        R.tFin + 9 * (qPRem - qP) ≤ tRem - tU := by omega
    exact ⟨by omega, by omega, by omega, Or.inr ⟨hSpecRev.1, hSig, by omega,
      ⟨hMemNext, hDF', by omega, s, hInvNext, hndlPrefixReach2_step_down hR2⟩,
      hTSub, hqP' ▸ hQU.2, by omega, by omega⟩⟩
  · -- Branch 2: ALL non-`.revealDhSecrets` queries `gq` (including `SM.corr`!) → FS-guarded `wrapSessFsGuardProg`
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ :=
      pack.hPost fuel (proj12 snap) s gq (by omega) hI2 hR2 hMemSnap hLen
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp (ramPhaseHaltsStepAt_with_memOK hH)
    obtain ⟨bTag, tl, hEncEq, _, hTightEq_notDl⟩ := bhGA_encode_cons S ℓ gq
    have hRw0Step : stepFuel w Rw0.tPost Rw0.tPostK ws.game gq = stepFuel w R.tPost R.tPostK ws.game gq + 16 :=
      stepFuel_wrapHaltCap2_post ℓ w R ws.game gq
    rw [hRw0Step] at hStepTenLe
    generalize hT0_eq : stepFuel w R.tPost R.tPostK ws.game gq = T0 at hStepRevLe hStepTenLe hT0Max hQLe hH' hCnt hWds hCan
    obtain ⟨hFlat4, hCan4, _⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
      (snap_w := (proj8 snap : RAMSnapshot (R.r + 4)))
      (cap0 := 2 ^ 17) (cap1 := 18 * ℓ + 2 ^ 26)
      hw4 hCap217 hCapSm hQLe (hEncEq ▸ hH') (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
    rw [← hEncEq] at hFlat4 hCan4
    obtain ⟨c₀, hL₀, hR₀⟩ := hFlat4
    have hR₀Q := ramRunHaltsFlat_mono_Q (Q₂ := Tstep) (by omega) hR₀
    let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
    obtain ⟨hFlatW, hCanW⟩ := wrapSessFsGuard_evalRAMPhase_haltsFlat_and_canon
      (S := S) (Pt := Pt) (ℓ := ℓ) (nIO := nIO) (nAns := nAns) (T₀ := T0 + 16) (T := Tstep)
      (Q := Tstep) (S_mem := bankSz w) (p₀ := Rw0.handlePostP) (postRev := postRev)
      hw64 hw192 hnAns1 hLawM hLawS hNE (by omega) hMemSub hDFSnap hs7Snap hRev ⟨c₀, hL₀, hR₀Q⟩ hCan4
    refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK2_imp_r2 ℓ nIO) hCanW⟩
    obtain ⟨c₀, hL₀, hR₀⟩ := hFlatW
    refine ⟨c₀, hL₀, ramRunHaltsFlat_mono (fun out sn tU qP qG wP h => ?_) hR₀⟩
    obtain ⟨_, hArm⟩ := h
    change rem 0 * hndlWrapTKMax ℓ qep w n R 0 + rem 1 * hndlWrapTKMax ℓ qep w n R 1 +
      R.tFin + 9 * qPRem ≤ tRem at hTRem
    rcases hArm with ⟨rfl, out_e, snap₀_e, tU₀, qP_e, qG_e, wP_e, hqPLe, hwPLe, htULe, htU0Le, hqPe, hwPe, _, _⟩ |
        ⟨snap₀', tU₀, qG₀, hDataEq, hTchSub, htULe, ⟨htU0Le, hqP, hwP, _, hOut⟩, hDF', hs7'⟩
    · have hQU := hQPostUpd qP (hqPLe.trans hqPe)
      exact ⟨by omega, hQU.1, by omega, Or.inl rfl⟩
    · have hQU := hQPostUpd qP hqP
      have hTSub : rem' 0 * hndlWrapTKMax ℓ qep w n R 0 + rem' 1 * hndlWrapTKMax ℓ qep w n R 1 +
          R.tFin + 9 * (qPRem - qP) ≤ tRem - tU := by omega
      refine ⟨by omega, hQU.1, by omega, ?_⟩
      rcases hOut with rfl | ⟨hOutLen, hPost, hMem'⟩
      · exact Or.inl rfl
      · rcases hPost with rfl | ⟨hEnc, hDlLen, s', hI2', hR2'⟩
        · exact Or.inl rfl
        · have hRespLen : out.length ≤ hndlBhAnsBudget S ℓ b qStart gq := by
            have hTightLe := bhAnsBudgetTight_le_hndlBhAnsBudget S ℓ b qStart gq
            by_cases hDl : isBhDlOrIj gq
            · have hLenDl := hDlLen hDl
              have hBndDl : bhAnsBudgetTight S ℓ gq = 8 * ℓ + 1024 := by
                rcases gq with (_ | _) | ⟨i, (((_ | _) | _) | _) | _⟩ <;> simp [isBhDlOrIj, bhAnsBudgetTight] at hDl ⊢
              omega
            · rw [hTightEq_notDl hDl] at hTightLe; omega
          have hData12 : (proj12 sn).data = (proj4 snap₀').data :=
            congrArg (proj4Data (r := R.r)) hDataEq
          exact Or.inr ⟨hRespLen, by rw [bhGA_encode_sigma_eq S ℓ gq _, ← hEnc],
            by omega, ⟨fun a ha => hMem' a (hTchSub ha), hDF', hs7', s', invN_of_data_eq hData12 hI2', hR2'⟩,
            hTSub, hQU.2, by omega, by omega⟩

set_option maxHeartbeats 400000 in
private theorem hndlPrefixWrap_spec_fin {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    ∀ (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot Rw.r) (bOut : Bool),
      hndlWrapInvFin pack tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.finishP Rw.tFin Rw.tFin (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
        snap [bOut, flip] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.finishP Rw.tFin ansChal snap [bOut, flip] := by
  intro Rw nIO nAns ansChal
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  -- 6. finishP
  intro tRem qPRem wPRem snap bOut hInv
  obtain ⟨hMemSnap, hDFSnap, _, ⟨m, hmLe, s, hI2, hR2⟩, hTRem, hQRem, hWRem, hWLe⟩ := hInv
  obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hFin m (proj12 snap) s bOut flip hmLe hI2 hR2 hMemSnap
  have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
  obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := proj8 snap) hH' hCnt hWds hCan
  obtain ⟨hFlat8, hCan8, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDFSnap hFlat4 hCan4
  refine ⟨?_, ramPhaseCanonQueriesWhere_mono (fun _ _ => flatPrefixQBufOK1_imp_r2 ℓ nIO true) hCan8⟩
  obtain ⟨c₀, hL, hRun⟩ := hFlat8
  refine ⟨c₀, hL, ramRunHaltsFlat_mono (fun _ _ tU qP _ wP h => by
      obtain ⟨⟨htU, hqP, hwP, _, _⟩, _, _⟩ := h
      exact ⟨by omega, by omega, by omega⟩)
    (ramRunHaltsFlat_mono_Q hQLe hRun)⟩

/-- **Unified 6-Phase `RAMPhaseHaltsFlat` + `RAMPhaseCanonQueriesWhere` Builder** for
`Rw_hndl := hndlPrefixWrapTransducer ...` at `ansG1 := hndlBhAnsBudget S ℓ b qStart` and
`qPredSess := fun _ => True` (preserving full Forward-Secrecy `SM.corr` queries on Stage 2!). -/
theorem hndlPrefixWrap_spec_parts {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    let Q_R := 2 * CryptoVerification.E2E.Abstract.modelStepCostMin S ℓ qep b qStart qs
    let T_R_tot := pack.T_split + 9 * Q_R + (16 + hndlPrefixWrapDelta ℓ qep n) * (counts 0 + counts 1 + 1)
    let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
    let nChMax := 18 * ℓ + 2 ^ 26
    -- 1. hInit
    (RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.initP Rw.tInit Rw.tInit (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ snap₀ tU qP qG wP =>
          qG = 0 ∧ tU ≤ T_R_tot ∧ qP ≤ Q_R ∧ wP ≤ pack.W_R_exec ∧
          hndlWrapInvPre pack qTot counts (T_R_tot - tU) (Q_R - qP) (pack.W_R_exec - wP) snap₀)
        (RAMSnapshot.empty Rw.r) [] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.initP Rw.tInit ansChal (RAMSnapshot.empty Rw.r) []) ∧
    -- 2. hPre
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (gq : (BhGA S ℓ).Domain),
      hndlWrapInvPre pack (fuel + 1) rem tRem qPRem wPRem snap →
      0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tStep := stepFuel w Rw.tPre Rw.tPreK ws.game gq
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePreP tStep tStep (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun outBits snap' tU qP qG wP =>
          qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          match outBits with
          | true :: chBits =>
              chBits.length ≤ nChMax ∧
              (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
              hndlWrapInvPaused pack gq rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | false :: respBits =>
              respBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
              BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
                BitCodec.encode gq ++ respBits ∧
              hndlWrapInvPre pack fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap'
          | [] => True)
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.handlePreP tStep ansChal snap (BitCodec.encode gq)) ∧
    -- 3. hCD
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (bOut : Bool),
      hndlWrapInvPre pack fuel rem tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.chDoneP Rw.tCD Rw.tCD (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun chBits snap' tU qP qG wP =>
          qG = 0 ∧ tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (∃ ctx remC, BitCodec.decode (α := PrefixCtx) chBits = some (ctx, remC)) ∧
          hndlWrapInvDone pack (tRem - tU) (qPRem - qP) (wPRem - wP) snap')
        snap [bOut] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) false)
        Rw.chDoneP Rw.tCD ansChal snap [bOut]) ∧
    -- 4. hRes
    (∀ (gq : (BhGA S ℓ).Domain) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r),
      hndlWrapInvPaused pack gq rem tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.resumeP Rw.tRes Rw.tRes (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun respBits snap' tU qP _ wP =>
          tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (respBits = [] ∨
            (respBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
             BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
               BitCodec.encode gq ++ respBits ∧
             hndlWrapInvPost pack qTot rem (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
        snap [flip] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.resumeP Rw.tRes ansChal snap [flip]) ∧
    -- 5. hPost
    (∀ (fuel : ℕ) (rem : Fin 2 → ℕ) (tRem qPRem wPRem : ℕ)
        (snap : RAMSnapshot Rw.r) (gq : (BhGA S ℓ).Domain),
      hndlWrapInvPost pack (fuel + 1) rem tRem qPRem wPRem snap →
      0 < rem (bhQueryKind gq) →
      (BitCodec.encode gq).length ≤ nIO →
      let rem' := Function.update rem (bhQueryKind gq) (rem (bhQueryKind gq) - 1)
      let tStep := stepFuel w Rw.tPost Rw.tPostK ws.game gq
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePostP tStep tStep (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun respBits snap' tU qP _ wP =>
          tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem ∧
          (respBits = [] ∨
            (respBits.length ≤ hndlBhAnsBudget S ℓ b qStart gq ∧
             BitCodec.encode (⟨gq, ws.game.decR gq respBits⟩ : Σ q', (BhGA S ℓ).Range q') =
               BitCodec.encode gq ++ respBits ∧
             hndlWrapInvPost pack fuel rem' (tRem - tU) (qPRem - qP) (wPRem - wP) snap')))
        snap (BitCodec.encode gq) ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.handlePostP tStep ansChal snap (BitCodec.encode gq)) ∧
    -- 6. hFin
    (∀ (tRem qPRem wPRem : ℕ) (snap : RAMSnapshot Rw.r) (bOut : Bool),
      hndlWrapInvFin pack tRem qPRem wPRem snap →
      RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.finishP Rw.tFin Rw.tFin (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w)
        (fun _ _ tU qP _ wP => tU ≤ tRem ∧ qP ≤ qPRem ∧ wP ≤ wPRem)
        snap [bOut, flip] ∧
      RAMPhaseCanonQueriesWhere (MPrimGA ℓ Pt + SessGA ℓ) w
        (flatR2QBufOK Pt ℓ nIO (fun _ => True) true)
        Rw.finishP Rw.tFin ansChal snap [bOut, flip]) :=
  ⟨hndlPrefixWrap_spec_init S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k pack hSR_bank,
   hndlPrefixWrap_spec_pre S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ b qStart qs k pack hSR_bank hNE hnDhIO,
   hndlPrefixWrap_spec_cd S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k pack hSR_bank,
   hndlPrefixWrap_spec_res S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k flip pack hSR_bank,
   hndlPrefixWrap_spec_post S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ b qStart qs k pack hSR_bank hNE hnDhIO,
   hndlPrefixWrap_spec_fin S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k flip pack hSR_bank⟩

end SpecParts

/-! ## §4. Honest-Path `evalRAMPhase` Transport & `FlatModelNoAbortPred` -/

section HonestTransportAndNoAbort

/-- Bridge `Coup` on `OptionT.lift` to a concrete support witness: every `pr ∈ support x` pairs with
some `v ∈ support y` satisfying `Rel pr v`. -/
private theorem exists_rel_of_coup_lift {ι : Type} {W : OracleSpec ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    (hC : Coup Rel (OptionT.lift x) (OptionT.lift y)) :
    ∀ a ∈ support x, ∃ b ∈ support y, Rel a b := by
  obtain ⟨J, hJ1, hJ2, hRel⟩ := hC
  intro a ha
  have h1 : some a ∈ support (Prod.fst <$> J).run := by
    rw [hJ1, OptionT.run_lift, mem_support_bind_iff]
    exact ⟨a, ha, by simp⟩
  rw [OptionT.run_map, support_map] at h1
  obtain ⟨o, ho, hEq⟩ := h1
  cases o with
  | none => cases hEq
  | some p =>
      cases hEq
      refine ⟨p.2, ?_, hRel p ho⟩
      have h2 : some p.2 ∈ support (OptionT.lift y).run := by
        rw [← hJ2, OptionT.run_map, support_map]
        exact ⟨some p, ho, rfl⟩
      rw [OptionT.run_lift, mem_support_bind_iff] at h2
      obtain ⟨b, hb, hEqb⟩ := h2
      simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hEqb
      subst hEqb; exact hb

/-- Support of `simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ) ∘ₛ e.impl) (wireEval cm ρ)` is
contained in BOTH `gsupp I qcs.A (wireEval cm ρ)` AND `support (simulateQ (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl) (wireEval cm ρ))`. -/
private theorem support_wireEval_mprimSessHonestBoth {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    let hw0 := hwPos hWin
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
    let impl := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
    AnswersIn impl qcs.A ∧
    ∀ {α : Type} (oa : OracleComp (unifSpec + wireSpec (prefixLiftIface ℓ Pt MP w hw0)) α)
      (v : α), v ∈ support (simulateQ impl oa) →
      v ∈ gsupp (prefixLiftIface ℓ Pt MP w hw0) qcs.A oa ∧
      v ∈ support (simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ e.impl) oa) := by
  intro hw0 qcs e impl
  have hHonA : ∀ g z a, MPrimSessHonestBoth ℓ (e.toQ ⟨g, z⟩) a → qcs.A g z (e.ansBack ⟨g, z⟩ a) :=
    fun g z a ha => qcs.honest_to_A_sessionIO hw0 g z a (mprimSessHonestBoth_imp_honest _ _ ha)
  have hAnsIn : AnswersIn impl qcs.A := by
    intro g z y hy
    dsimp only [impl] at hy
    rw [QueryImpl.apply_compose] at hy
    rw [Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inr, simulateQ_map] at hy
    have hQ : simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ))
        (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inr (e.toQ ⟨g, z⟩))) =
        restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) (.inr (e.toQ ⟨g, z⟩)) := by
      simp [OracleSpec.query]
    rw [hQ] at hy
    simp only [restrictAnsPred, Functor.map_map, support_map, Set.mem_image] at hy
    obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
    exact hHonA g z a ha
  refine ⟨hAnsIn, fun oa v hv => ⟨gsupp_of_simulateQ impl qcs.A hAnsIn oa hv, ?_⟩⟩
  revert v hv
  induction oa using OracleComp.inductionOn with
  | pure a =>
      intro v hv
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hv
      subst hv; simp
  | query_bind q mx ih =>
      intro v hv
      rcases q with u | q'
      · have hSim1 : simulateQ impl (liftM (OracleSpec.query (Sum.inl u)) >>= mx) =
            impl (Sum.inl u) >>= fun r => simulateQ impl (mx r) := by
          simp [OracleSpec.query]
        have hSim2 : simulateQ (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl)
              (liftM (OracleSpec.query (Sum.inl u)) >>= mx) =
            (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl) (Sum.inl u) >>=
              fun r => simulateQ (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl) (mx r) := by
          simp [OracleSpec.query]
        rw [hSim1, mem_support_bind_iff] at hv
        rw [hSim2, mem_support_bind_iff]
        obtain ⟨r, _, hr⟩ := hv
        refine ⟨r, ?_, ih r v hr⟩
        rw [QueryImpl.apply_compose,
          Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inl]
        have hQ : simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inl u)) =
            restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) (.inl u) := by
          simp [OracleSpec.query]
        rw [hQ]; simp [restrictHonest]
      · have hSim1 : simulateQ impl (liftM (OracleSpec.query (Sum.inr q')) >>= mx) =
            impl (Sum.inr q') >>= fun r => simulateQ impl (mx r) := by
          simp [OracleSpec.query]
        have hSim2 : simulateQ (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl)
              (liftM (OracleSpec.query (Sum.inr q')) >>= mx) =
            (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl) (Sum.inr q') >>=
              fun r => simulateQ (restrictHonest (MPrimSessHonest ℓ) ∘ₛ e.impl) (mx r) := by
          simp [OracleSpec.query]
        rw [hSim1, mem_support_bind_iff] at hv
        rw [hSim2, mem_support_bind_iff]
        obtain ⟨y, hy, hv'⟩ := hv
        dsimp only [impl] at hy
        rw [QueryImpl.apply_compose,
          Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inr, simulateQ_map] at hy
        have hQ1 : simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ))
            (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inr (e.toQ q'))) =
            restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) (.inr (e.toQ q')) := by
          simp [OracleSpec.query]
        rw [hQ1] at hy
        simp only [restrictAnsPred, Functor.map_map, support_map, Set.mem_image] at hy
        obtain ⟨⟨a, ha⟩, _, rfl⟩ := hy
        refine ⟨e.ansBack q' a, ?_, ih _ v hv'⟩
        rw [QueryImpl.apply_compose,
          Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl_inr, simulateQ_map]
        have hQ2 : simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ))
            (query (spec := unifSpec + (MPrimG ℓ Pt + SessG ℓ)) (.inr (e.toQ q'))) =
            restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) (.inr (e.toQ q')) := by
          simp [OracleSpec.query]
        rw [hQ2]
        simp only [restrictHonest, Functor.map_map, support_map, Set.mem_image]
        refine ⟨⟨a, mprimSessHonestBoth_imp_honest _ _ ha⟩, by simp, rfl⟩

/-- Unified `PhaseOKG` → `MPrimSessHonestBoth ℓ` support transfer across `WireIso.ofBij prefixWireBij`. -/
private theorem support_evalRAMPhase_of_phaseOKG {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {ℓ qep w n : ℕ} {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (_root_.ReductionDsl.Ty (atomicSig ℓ Pt))} {t : _root_.ReductionDsl.Ty (atomicSig ℓ Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : _root_.ReductionDsl.Comp (_root_.ReductionDsl.atomicPureOps ℓ Pt)
      (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t}
    {ρ : _root_.ReductionDsl.Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hPhase : PhaseOKG w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _)
      (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A
      p fuel snap bs cm ρ m Rel) :
    let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w (hwPos hWin))
    ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimG ℓ Pt + SessG ℓ) w RAMMacros.none p fuel snap bs)),
      ∃ v,
        v ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin))
          (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr).A (wireEval cm ρ) ∧
        v ∈ support (simulateQ (restrictHonest (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonest ℓ) ∘ₛ e.impl)
          (wireEval cm ρ)) ∧
        Rel pr (m v) := by
  intro e pr hpr
  obtain ⟨hAnsIn, hSuppSub⟩ := support_wireEval_mprimSessHonestBoth (qep := qep) (n := n) (MP := MP)
    hWin hLaw hPtW hP hSpqr
  let impl := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
  have hCoup := phaseOKG_coup w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) _ p fuel snap bs cm ρ m Rel
    hPhase impl hAnsIn
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hCoup
  have hpr' : pr ∈ support (simulateQ impl
      (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w (hwPos hWin))) w RAMMacros.none p fuel snap bs)) := by
    rw [evalRAMPhase_transport e] at hpr
    simpa [impl, QueryImpl.simulateQ_compose] using hpr
  obtain ⟨mv, hmv, hRel⟩ := exists_rel_of_coup_lift hCoup pr hpr'
  rw [simulateQ_map, support_map] at hmv
  obtain ⟨v, hv, rfl⟩ := hmv
  obtain ⟨hG, hH⟩ := hSuppSub (wireEval cm ρ) v hv
  exact ⟨v, hG, hH, hRel⟩

private theorem wireIso_prefixWireBij_impl_eq_wireBridge {ℓ w : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) :
    @Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl _ _
        (wireSpec (prefixLiftIface ℓ Pt MP w hw0)) (MPrimG ℓ Pt + SessG ℓ)
        (prefixWireBij ℓ Pt MP w hw0).domCodec (prefixWireBij ℓ Pt MP w hw0).pairCodec _ _
        (WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)) =
      wireBridge (prefixLiftIface ℓ Pt MP w hw0) := by
  funext q
  rcases q with u | ⟨g, x⟩
  · rfl
  · exact ((prefixWireBij ℓ Pt MP w hw0).bridge g x).symm

/-- Transfer `IsQueryBoundP` syntactically across any `Coup` on `OptionT.lift`. -/
private theorem isQueryBoundP_of_coup_lift {ι : Type} {W : OracleSpec ι} {α β : Type}
    {Rel : α → β → Prop} {x : OracleComp W α} {y : OracleComp W β}
    {P : ι → Prop} [DecidablePred P] {q : ℕ}
    (hC : Coup Rel (OptionT.lift x) (OptionT.lift y)) :
    x.IsQueryBoundP P q ↔ y.IsQueryBoundP P q := by
  obtain ⟨J, hJ1, hJ2, _⟩ := hC
  have h1 : Option.map Prod.fst <$> J.run = Option.some <$> x := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ1
  have h2 : Option.map Prod.snd <$> J.run = Option.some <$> y := by
    simpa [OptionT.run_map, OptionT.run_lift] using congrArg OptionT.run hJ2
  rw [← OracleComp.isQueryBoundP_map_iff x Option.some q, ← h1,
    OracleComp.isQueryBoundP_map_iff J.run (Option.map Prod.fst) q,
    ← OracleComp.isQueryBoundP_map_iff J.run (Option.map Prod.snd) q, h2,
    OracleComp.isQueryBoundP_map_iff y Option.some q]

/-- Lift a `modelCls ... 0 = true` query bound through `simulateQ (restrictAnsPred P_ans)`
to `isSessDomain`. -/
private theorem isQueryBoundP_simulateQ_restrictAnsPred {Pt : Type} {ℓ : ℕ}
    {P_ans : ∀ q : (MPrimGA ℓ Pt + SessGA ℓ).Domain, (MPrimGA ℓ Pt + SessGA ℓ).Range q → Prop}
    {α : Type} {X : OracleComp (unifSpec + (MPrimGA ℓ Pt + SessGA ℓ)) α} {n : ℕ}
    (hX : X.IsQueryBoundP (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) n) :
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_ans) X).IsQueryBoundP
      isSessDomain n := by
  induction X using OracleComp.inductionOn generalizing n with
  | pure a => simp
  | query_bind q mx ih =>
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query]
      have hq := (isQueryBoundP_query_bind_iff _ q mx n).mp hX
      rcases q with u | (mp | sq)
      · have hF : ¬ (modelCls ℓ Pt (SessG ℓ).Domain 0 (.inl u) = true) := by simp [modelCls]
        have hCont := hq.2
        simp only [hF] at hCont
        change (liftM (OracleSpec.query
            (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) (.inl u)) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP isSessDomain n
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [isSessDomain]), fun r => by
          simpa [isSessDomain] using ih r (hCont r)⟩
      · have hF : ¬ (modelCls ℓ Pt (SessG ℓ).Domain 0 (.inr (.inl mp)) = true) := by simp [modelCls]
        have hCont := hq.2
        simp only [hF] at hCont
        change ((Subtype.val <$> liftM (OracleSpec.query
            (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) (.inr (.inl mp)))) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP isSessDomain n
        rw [bind_map_left, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp [isSessDomain]), fun r => by
          simpa [isSessDomain] using ih r.1 (hCont r.1)⟩
      · have hT : modelCls ℓ Pt (SessG ℓ).Domain 0 (.inr (.inr sq)) = true := by simp [modelCls]
        have hPos : 0 < n := hq.1.resolve_left (not_not.mpr hT)
        have hCont := hq.2
        simp only [hT, ↓reduceIte] at hCont
        change ((Subtype.val <$> liftM (OracleSpec.query
            (spec := unifSpec + specAnsPred (MPrimGA ℓ Pt + SessGA ℓ) P_ans) (.inr (.inr sq)))) >>=
          fun r => simulateQ (restrictAnsPred P_ans) (mx r)).IsQueryBoundP isSessDomain n
        rw [bind_map_left, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr hPos, fun r => by
          simpa [isSessDomain] using ih r.1 (hCont r.1)⟩

private theorem liftPureC_isQueryBoundP_of_queries {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) Γ t)
    (ρ : Env Γ) {qW : ℕ}
    (hq : c.queries (fun _ => 1) (fun _ => 0) ≤ qW) :
    let I := e2eSessionTargetIfaceR ℓ Pt w hw0
    let cR := reSampC (e2eSessionReSampFn ℓ Pt w hw0) c
    let cL := Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) cR)
    IsQueryBoundP (cL.eval ρ) (fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true) qW := by
  intro I cR cL
  let P : ℕ ⊕ ((_root_.SignalPqxdh.PrimQuery ⊕ _root_.SessionPrim.SessPrimQuery ℓ Pt) ⊕
      (SessG ℓ).Domain) → Prop :=
    fun i => modelCls ℓ Pt (SessG ℓ).Domain 0 i = true
  have htbl := modelTblOK_modelRawTbl ℓ Pt (SessG ℓ) MP
  rw [Comp.inlR_eval]
  have hU0 : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P ((modelE ℓ Pt (SessG ℓ)).emb i)) 0 := by
    intro n
    have h0 := fwdU_e2eSessionTargetIfaceR_wQ (bPt := inferInstance) ℓ Pt w hw0 n
    refine IsQueryBoundP.of_imp (fun i hi => ?_) h0
    rcases i with _ | _ <;> simp [P, modelE, TEmbed.mid, modelCls, wQ] at hi ⊢
  have hU : ∀ n, ((withOpQ I (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).fwdU n).IsQueryBoundP P 0 :=
    fwdU_withOpQ_isQueryBoundP_zero P hU0
  have hwTag : ∀ g z, P ((withOpQ I (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)).enc g z) →
      1 ≤ wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I)
        (fun _ => 1) g := by
    rintro (⟨o, ho⟩ | (⟨s, hs⟩ | g)) z hp
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp ho
      have hf := (htbl o io hio).2 z
      simp only [withOpQ, hio, Option.get_some, P] at hp
      rw [hf] at hp; cases hp
    · cases hs
    · simp [wOrig]
  have hBnd := Comp.queryBound_eval P
    (wOrig I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) (fun _ => 1))
    (fun _ => 0) hwTag hU
    (liftC I (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl I) cR) ρ
  refine hBnd.mono ?_
  have h1 := liftC_queries_wOrig (I := I) (Emb := modelE ℓ Pt (SessG ℓ))
    (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP) (stbl := noStbl I) (fun _ => 1) cR
  have h2 := queries_reSampC (e2eSessionReSampFn ℓ Pt w hw0) (fun _ => 1) (fun _ => 0) c
  exact (h1.trans h2).le.trans hq

/-- Polymorphic helper over an opaque `R_orig`: avoids unfolding `redsHalted` inside `compUnInl`
or `guardPurePrefixRed2`. -/
private theorem guardPurePrefixRed2_handlePost_isQueryBoundP {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w : ℕ} (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (R_orig : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (CryptoVerification.E2E.e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (_root_.ReductionDsl.prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    {qW : ℕ}
    (hq : R_orig.handlePost.queries (fun _ => 1) (fun _ => 0) ≤ qW)
    (s₀ : (Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.guardPurePrefixRed2
      S ℓ w (liftPureRed2 (W := SessG ℓ) MP
        (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))).σ.denote)
    (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote) :
    ((Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs.guardPurePrefixRed2
        S ℓ w (liftPureRed2 (W := SessG ℓ) MP
          (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)))).handlePost.eval
        (.cons s₀ (.cons qv .nil))).IsQueryBoundP
      (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) qW := by
  let R_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  let Rp := liftPureRed2 (W := SessG ℓ) MP R_sat
  change (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s₀ (.cons qv .nil)) = true
      then Rp.handlePost.eval (.cons s₀ (.cons qv .nil))
      else pure ((.inl (.inl (.inl ())), s₀))).IsQueryBoundP
    (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) qW
  by_cases hg : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s₀ (.cons qv .nil)) = true
  · simp only [hg, ↓reduceIte]
    have hUn : Rp.handlePost.eval (.cons s₀ (.cons qv .nil)) =
        (liftRestRed2 (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))
          (e2eRest ℓ Pt (SessG ℓ)) R_sat).handlePost.eval (.cons s₀ (.cons qv .nil)) :=
      (compUnInl_eval _ _ _).trans (compUnInl_eval _ _ _)
    rw [hUn]
    exact liftPureC_isQueryBoundP_of_queries MP hw0 R_orig.handlePost (.cons s₀ (.cons qv .nil)) hq
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    exact (isQueryBoundP_pure _ _ 0).mono (Nat.zero_le qW)

set_option maxHeartbeats 600000 in
/-- Unconditional ≤1 `SessGA` query bound on the compiled Stage-2 handler `R.handlePostP`
under `MPrimSessHonestBoth ℓ` for EVERY query `gq` (including `SM.corr`!). -/
private theorem r_handlePost_isQueryBoundP_sess1 {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (m : ℕ) (gq : (BhGA S ℓ).Domain)
    (snap0 : RAMSnapshot (hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hLen : (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n)
    (hm : m < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hI2 : hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) snap0 s)
    (hR2 : hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
        (stepFuel w R.tPost R.tPostK ws.game gq) snap0 (BitCodec.encode gq))).IsQueryBoundP
      isSessDomain 1 := by
  intro R ws
  let hw0 := hwPos hWin
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let Rp' := hndlPrefixRedGuarded S ℓ MP qep w hw0 b qStart qDR qInst k
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let e := WireIso.ofBij (prefixWireBij ℓ Pt MP w hw0)
  let impl := restrictAnsPred (spec := MPrimG ℓ Pt + SessG ℓ) (MPrimSessHonestBoth ℓ) ∘ₛ e.impl
  have hAnsIn := (support_wireEval_mprimSessHonestBoth (qep := qep) (n := n) (MP := MP)
    hWin hLaw hPtW hP hSpqr).1
  have hCoup := phaseOKG_coup w RAMMacros.none (@sEnc (atomicSig ℓ Pt) _) _ _ _ _ _ _ _ _ _
    (pack.hCoupPost m gq snap0 s hLen hm hI2 hR2) impl hAnsIn
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hCoup
  have hLHS : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
          (stepFuel w R.tPost R.tPostK ws.game gq) snap0 (BitCodec.encode gq)) =
      simulateQ impl (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0))
        w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) snap0
        (BitCodec.encode gq)) := by
    rw [evalRAMPhase_transport e]
    simp [impl, QueryImpl.simulateQ_compose]
  have hQBMap : (simulateQ impl
      (evalRAMPhase (spec := wireSpec (prefixLiftIface ℓ Pt MP w hw0))
        w RAMMacros.none R.handlePostP (stepFuel w R.tPost R.tPostK ws.game gq) snap0
        (BitCodec.encode gq))).IsQueryBoundP isSessDomain 1 := by
    refine (isQueryBoundP_of_coup_lift (P := isSessDomain) (q := 1) hCoup).mpr ?_
    rw [simulateQ_map, OracleComp.isQueryBoundP_map_iff]
    have hRHS : simulateQ impl (wireEval Rp'.handlePost (.cons s (.cons (Cd.qenc gq) .nil))) =
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (MPrimSessHonestBoth ℓ))
          (Rp'.handlePost.eval (.cons s (.cons (Cd.qenc gq) .nil))) := by
      simp only [impl, QueryImpl.simulateQ_compose]
      rw [wireIso_prefixWireBij_impl_eq_wireBridge MP hw0, wireBridge_sound]
    rw [hRHS]
    apply isQueryBoundP_simulateQ_restrictAnsPred
    let F : ∀ (σ : Ty (atomicSig ℓ Pt)),
        Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
          [σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]
          (.prod (e2eTargetGameCodecSat S ℓ Pt w).R σ) → Prop :=
      fun σ c => ∀ (s₀ : σ.denote) (qv : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote),
        (c.eval (.cons s₀ (.cons qv .nil))).IsQueryBoundP
          (fun q => modelCls ℓ Pt (SessG ℓ).Domain 0 q = true) 1
    refine (hndlPrefixRedGuarded_handlePost_congr S ℓ MP qep w hw0 b qStart qDR qInst k F).mpr ?_
      s (Cd.qenc gq)
    intro s₀ qv
    have hq1 : ((redsHalted S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).handlePost.queries
        (fun _ => 1) (fun _ => 0) ≤ 1 :=
      prefixHandlePostHalted_queries_le _ _ _ _ _ _
    exact guardPurePrefixRed2_handlePost_isQueryBoundP MP hw0
      ((redsHalted S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
      hq1 s₀ qv
  rw [hLHS]; exact hQBMap

set_option maxHeartbeats 800000 in
/-- **Per-phase honest `evalRAMPhase` transport equalities** (under `MPrimSessHonestBoth ℓ`)
between `Rw_hndl := hndlPrefixWrapTransducer ...` and `R := hndlPrefixTransducer ...` (plus exact
deterministic `.revealDhSecrets` outputs, `RAMDataFits w` / `s7` preservation, and `trackCorrFlag`
exact transport on Stage-2 `handlePostP`!), used by `hndlPrefixWrap_noAbortPred`,
`HndlPrefixWrapCoup`, and `hndlPrefixWrap_handlePost_smFsGuardedShort`. -/
theorem hndlPrefixWrap_honest_phases {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let qTot := b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i
    let nIO := sessionIOBound ℓ qep n
    let nDh := min (min b.q_on b.q_total) S.N_dh
    let P_hon := MPrimSessHonestBoth (Pt := Pt) ℓ
    -- 1. initP
    (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (Prod.map id proj12 <$>
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
            (RAMSnapshot.empty Rw.r) []) =
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) []) ∧
      ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.initP Rw.tInit
          (RAMSnapshot.empty Rw.r) [])),
        RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = 0) ∧
    -- 2. chDoneP
    (∀ (m : ℕ) (snap : RAMSnapshot Rw.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut : Bool),
      m ≤ qTot → hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap) s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k m s → (∀ a ∈ snap.touched, a < pack.S_R) →
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (Prod.map id proj12 <$>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.chDoneP Rw.tCD
              snap [bOut]) =
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.chDoneP R.tCD
            (proj12 snap) [bOut]) ∧
      (RAMDataFits w snap.data →
        ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.chDoneP Rw.tCD
            snap [bOut])),
          RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = snap.data.regs s7)) ∧
    -- 3. resumeP
    (∀ (gq : (BhGA S ℓ).Domain) (snap : RAMSnapshot Rw.r) (pv : (ReductionDsl.Ty.opt (S := atomicSig ℓ Pt) .nat).denote)
        (s : (PrefixExecSigmaTy S ℓ Pt).denote),
      (∃ sid, gq = .inl (.inr (.startDR sid))) → (BitCodec.encode gq).length ≤ nIO →
      hndlPrefixInvP S ℓ MP qep w n hWin b qStart qs k gq (proj12 snap) pv s →
      hndlPrefixReachP S ℓ qep n b qStart qs gq pv s → (∀ a ∈ snap.touched, a < pack.S_R) →
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (Prod.map id proj12 <$>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
              snap [flip]) =
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes
            (proj12 snap) [flip]) ∧
      (RAMDataFits w snap.data →
        ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.resumeP Rw.tRes
            snap [flip])),
          RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = snap.data.regs s7)) ∧
    -- 4. finishP
    (∀ (m : ℕ) (snap : RAMSnapshot Rw.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (bOut : Bool),
      m ≤ qTot → hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap) s →
      hndlPrefixReach2 S ℓ qep n b qStart qs m s → (∀ a ∈ snap.touched, a < pack.S_R) →
      simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (Prod.map id proj12 <$>
            evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.finishP Rw.tFin
              snap [bOut, flip]) =
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.finishP R.tFin
            (proj12 snap) [bOut, flip])) ∧
    -- 5. handlePreP (2-way: `.revealDhSecrets` vs all other queries including local `SM.corr`)
    (∀ (m : ℕ) (snap : RAMSnapshot Rw.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (gq : (BhGA S ℓ).Domain),
      m < qTot → hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k (m + 1) (proj12 snap) s →
      hndlPrefixReach1 S ℓ qep n b qStart qs k (m + 1) s → (∀ a ∈ snap.touched, a < pack.S_R) →
      (BitCodec.encode gq).length ≤ nIO → RAMDataFits w snap.data →
      let tStep := stepFuel w Rw.tPre Rw.tPreK ws.game gq
      (gq = .inl (.inl .revealDhSecrets) →
        ∃ snap',
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP tStep snap
            (BitCodec.encode gq) =
            pure (false :: @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), snap') ∧
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
            (stepFuel w R.tPre R.tPreK ws.game gq) (proj12 snap) (BitCodec.encode gq) =
            pure (false :: @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), proj12 snap') ∧
          hndlPrefixInv1 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap') s ∧
          (∀ a ∈ snap'.touched, a < pack.S_R) ∧
          RAMDataFits w snap'.data ∧ snap'.data.regs s7 = snap.data.regs s7) ∧
      (gq ≠ .inl (.inl .revealDhSecrets) →
        simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (Prod.map id proj12 <$>
              evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP tStep snap
                (BitCodec.encode gq)) =
          simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
              (stepFuel w R.tPre R.tPreK ws.game gq) (proj12 snap) (BitCodec.encode gq)) ∧
        ∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP tStep snap
            (BitCodec.encode gq))),
          RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = snap.data.regs s7)) ∧
    -- 6. handlePostP (2-way: `.revealDhSecrets` vs FS-guarded all other queries)
    (∀ (m : ℕ) (snap : RAMSnapshot Rw.r) (s : (PrefixExecSigmaTy S ℓ Pt).denote) (gq : (BhGA S ℓ).Domain),
      m < qTot → hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) (proj12 snap) s →
      hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s → (∀ a ∈ snap.touched, a < pack.S_R) →
      (BitCodec.encode gq).length ≤ nIO → RAMDataFits w snap.data → snap.data.regs s7 ≤ 1 →
      let tStep := stepFuel w Rw.tPost Rw.tPostK ws.game gq
      (gq = .inl (.inl .revealDhSecrets) →
        ∃ snap',
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP tStep snap
            (BitCodec.encode gq) =
            pure (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), snap') ∧
          evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
            (stepFuel w R.tPost R.tPostK ws.game gq) (proj12 snap) (BitCodec.encode gq) =
            pure (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), proj12 snap') ∧
          hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k m (proj12 snap') s ∧
          (∀ a ∈ snap'.touched, a < pack.S_R) ∧
          RAMDataFits w snap'.data ∧ snap'.data.regs s7 = snap.data.regs s7) ∧
      (gq ≠ .inl (.inl .revealDhSecrets) →
        (∀ pr ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP tStep snap
              (BitCodec.encode gq))),
          ∃ snap₀',
            (pr.1, snap₀') ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK ws.game gq) (proj12 snap) (BitCodec.encode gq))) ∧
            (proj12 pr.2).data = snap₀'.data ∧ pr.2.touched ⊆ snap₀'.touched ∧
            RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 ≤ 1) ∧
        (∀ (initCorr : Bool), snap.data.regs s7 = (if initCorr then 1 else 0) →
          (initCorr = false ∨
            (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                (stepFuel w R.tPost R.tPostK ws.game gq) (proj12 snap) (BitCodec.encode gq))).IsQueryBoundP
              isNonCorrSessDomain 0) →
          simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              ((fun pr => ((pr.1, proj12 pr.2), decide (pr.2.data.regs s7 = 1))) <$>
                evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP tStep snap
                  (BitCodec.encode gq)) =
            trackCorrFlag initCorr
              (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
                (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
                  (stepFuel w R.tPost R.tPostK ws.game gq) (proj12 snap) (BitCodec.encode gq)))))) := by
  intro R Rw ws qTot nIO nDh P_hon
  let Rw0 := wrapHaltCap2 ℓ R
  let nAns := sessionGameAnsBound ℓ qep n
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hw0 : 0 < w := pos_of_ramWordWindow hWin
  have hw4 : 4 ≤ w := le_trans (by decide) hWin.1
  have hw64 : 64 ≤ w := hWin.1
  have hw192 : w ≤ 192 := hWin.2
  have hnAns1 : 1 ≤ nAns := by unfold nAns sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
  have hLawM := lawful_mPrimG_domain ℓ Pt hLaw
  have hLawS := lawful_sessG_domain ℓ
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
  have hCap217_1 : Fits w (2 ^ 17 + 1) := lt_of_lt_of_le (by decide) hPow64
  have hCapSm : Fits w (18 * ℓ + 2 ^ 26) := lt_of_lt_of_le (by omega) hPow64
  have hCapSm_1 : Fits w (18 * ℓ + 2 ^ 26 + 1) := lt_of_lt_of_le (by omega) hPow64
  have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
    fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
  have hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → (∀ x ∈ s₂, x < bankSz w) → ∀ x ∈ s₁, x < bankSz w :=
    fun _ _ hsub h2 x hx => h2 x (hsub hx)
  have hLay : LayoutOK (compNatFB nIO) (compNatHB nIO) 2 60 := by
    unfold LayoutOK compNatFB compNatHB; omega
  have hHonSub : ∀ q a, P_hon q a → ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal q a :=
    mprimSessHonestBoth_imp_short S
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. initP
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hInit
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon
      (snap_w := proj8 (RAMSnapshot.empty Rw.r)) hH' hCnt hWds hCan
    obtain ⟨hFlat8, _, hHon8⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits
      (snap := RAMSnapshot.empty Rw.r) ramDataFits_empty hFlat4 hCan4
    refine ⟨map_proj12_eq (r := R.r) (restrictAnsPred P_hon) _ _ _ (hHon8 P_hon hHonSub)
      (congrArg (simulateQ (restrictAnsPred P_hon))
        (evalRAMPhase_liftRegs4 w R.tInit R.initP (proj8 (RAMSnapshot.empty Rw.r)) [])),
      fun pr hpr => ?_⟩
    obtain ⟨_, _, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub hFlat8 hpr
    exact ⟨hDF', hs7'⟩
  · -- 2. chDoneP
    intro m snap s bOut hm hI1 hR1 hMemSnap
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hCD m (proj12 snap) s bOut hm hI1 hR1 hMemSnap
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := proj8 snap) hH' hCnt hWds hCan
    have hEq8 := (liftRegs8_phaseHaltsFlat_and_honest (snap := snap) hFlat4 hCan4).2.2 P_hon hHonSub
    refine ⟨map_proj12_eq (r := R.r) (restrictAnsPred P_hon) _ _ _ hEq8
      (congrArg (simulateQ (restrictAnsPred P_hon))
        (evalRAMPhase_liftRegs4 w R.tCD R.chDoneP (proj8 snap) [bOut])),
      fun hDF pr hpr => ?_⟩
    obtain ⟨hFlat8, _, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDF hFlat4 hCan4
    obtain ⟨_, _, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub hFlat8 hpr
    exact ⟨hDF', hs7'⟩
  · -- 3. resumeP
    intro gq snap pv s hPau hLen hIP hRP hMemSnap
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hRes gq (proj12 snap) pv s flip hPau hLen hIP hRP hMemSnap
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨hFlat4, hCan4, hEq4⟩ := wrapHaltCapConst_phaseHaltsFlat_and_honest (cap := 2 ^ 17)
      hw0 hCap217 hQLe hH' hCnt hWds hCan
    have hEq8 := (liftRegs8_phaseHaltsFlat_and_honest (snap := snap) hFlat4 hCan4).2.2 P_hon hHonSub
    have hLenOK : ∀ pr ∈ support (simulateQ (restrictAnsPred P_hon)
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes
          (proj12 snap) [flip])), pr.1.length ≤ 2 ^ 17 := by
      intro pr hpr
      obtain ⟨v, _, _, hEnc, hDec, ⟨hSh, _⟩, _⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr
        (pack.hCoupRes (proj12 snap) pv s gq flip hPau hLen hIP hRP) pr hpr
      rcases hPau with ⟨sid, rfl⟩
      unfold ShortAnsAt at hSh
      rw [bhGA_encode_sigma_eq S ℓ _ _, List.length_append, ← hDec, ← hEnc] at hSh
      dsimp [bhAnsBudgetTight] at hSh; omega
    refine ⟨map_proj12_eq (r := R.r) (restrictAnsPred P_hon) _ _ _ hEq8 (hEq4 P_hon hHonSub hLenOK),
      fun hDF pr hpr => ?_⟩
    obtain ⟨hFlat8, _, _⟩ := liftRegs8_phaseHaltsFlat_s7_ramDataFits hDF hFlat4 hCan4
    obtain ⟨_, _, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub hFlat8 hpr
    exact ⟨hDF', hs7'⟩
  · -- 4. finishP
    intro m snap s bOut hm hI2 hR2 hMemSnap
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hFin m (proj12 snap) s bOut flip hm hI2 hR2 hMemSnap
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨hFlat4, hCan4⟩ := liftRegs4_phaseHaltsFlat_and_canon (snap_w := proj8 snap) hH' hCnt hWds hCan
    have hEq8 := (liftRegs8_phaseHaltsFlat_and_honest (snap := snap) hFlat4 hCan4).2.2 P_hon hHonSub
    exact map_proj12_eq (r := R.r) (restrictAnsPred P_hon) _ _ _ hEq8
      (congrArg (simulateQ (restrictAnsPred P_hon))
        (evalRAMPhase_liftRegs4 w R.tFin R.finishP (proj8 snap) [bOut, flip]))
  · -- 5. handlePreP
    intro m snap s gq hm hI1 hR1 hMemSnap hLen hDF tStep
    have hStepEq : tStep = stepFuel w R.tPre R.tPreK ws.game gq + 32 :=
      (hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq).1
    have hBsLtSR : (BitCodec.encode gq).length + 1 < pack.S_R := by
      have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega
    have hFitBs : Fits w (BitCodec.encode gq).length := lt_trans (by omega) pack.hFitsSR
    have hWfLe : wordsFor w (BitCodec.encode gq).length ≤ (BitCodec.encode gq).length :=
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w _
    have hLoadFit : Fits w (BitCodec.encode gq).length ∧ Fits w ((packBits w (BitCodec.encode gq)).length + 1) := by
      rw [packBits_length hw0]
      exact ⟨hFitBs, lt_trans (by omega : wordsFor w (BitCodec.encode gq).length + 1 < pack.S_R) pack.hFitsSR⟩
    have hLoadW : ∃ c₀, ramLoad w snap (BitCodec.encode gq) = some c₀ := by
      unfold ramLoad; dsimp only; simp only [hLoadFit, and_self, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨c₀, hLoad0⟩ := hLoadW
    have hC0Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ (∀ a ∈ c₀.touched, a < pack.S_R) := by
      have hL := hLoad0
      unfold ramLoad at hL; dsimp only at hL; simp only [hLoadFit, and_self, ↓reduceIte, Option.some.injEq] at hL
      subst hL
      refine ⟨rfl, rfl, rfl, fun a ha => ?_⟩
      simp only [Finset.mem_union, Finset.mem_range] at ha
      rcases ha with h1 | h2
      · exact hMemSnap a h1
      · rw [packBits_length hw0] at h2; omega
    have hCard0 : c₀.touched.card ≤ bankSz w :=
      Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.touched_card_le_of_lt
        (fun a ha => lt_of_lt_of_le (hC0Props.2.2.2 a ha) hSR_bank) le_rfl
    have hPreSlice : ∀ j < 12, Rw.handlePreP[j]? =
        (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))[j]? := fun j hj =>
      let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
      list_getElem?_append3_left (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))
        (shiftLift8 12 Rw0.handlePreP) (shiftLift8 (12 + Rw0.handlePreP.length) preRev)
        j (by simp [hj])
    dsimp only [tStep] at hStepEq ⊢
    generalize hTstep_eq : stepFuel w Rw.tPre Rw.tPreK ws.game gq = Tstep at hStepEq ⊢
    obtain ⟨stepsP, cP, hStepsP, eProl, hpcP, hTimeP, hQP, hTchP, hProjP, hs7P, hDFP⟩ :=
      hndlPrefixPrePrologue_dispatch (S := S) (ℓ := ℓ) (T := Tstep) (S_mem := bankSz w)
        (memOK := fun s => ∀ x ∈ s, x < bankSz w)
        hw64 hPreSlice hLoad0 hDF (by rw [hStepEq]; omega)
        hCard0 (fun a ha => lt_of_lt_of_le (hC0Props.2.2.2 a ha) hSR_bank)
    have hfEq : stepsP + (Tstep - stepsP) = Tstep := Nat.add_sub_cancel' (by omega)
    have hFitNIO : Fits w nIO :=
      lt_trans (by have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega) pack.hFitsSR
    refine ⟨?_, ?_⟩
    · -- 5a. `.revealDhSecrets`
      rintro rfl
      have hkRev : m + qTot + 1 < qTot + qTot + 1 := by omega
      have hInvN : InvN w (aEnc ℓ Pt) (compNatHB nIO)
          (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k) (qTot + qTot + 1)
          (PrefixExecSigmaTy S ℓ Pt) ((m + qTot + 1) + 1) (proj12 snap) s :=
        (show (m + 1) + (qTot + 1) = (m + qTot + 1) + 1 by omega) ▸ hI1
      have hFuel0_ge : 120 * nIO + 10000000 ≤ stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)) :=
        pack.hFuelA1_ge
      generalize hT0_eq : stepFuel w R.tPre R.tPreK ws.game (.inl (.inl .revealDhSecrets)) = T0 at hStepEq hFuel0_ge
      have hSpecRev := revDhPreProg_spec (MPrimGA ℓ Pt + SessGA ℓ) hWin b qStart nIO
        (compNatFB nIO) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
        (qTot + qTot + 1) pack.S_R T0
        ansChal hNE hkRev hInvN hR1.2 hMemSnap (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR
        hnDhIO pack.hDelta_ge pack.hHmax_le hFuel0_ge
      obtain ⟨snapRev, hEvalRev, hInvRev, hMemRev⟩ := hSpecRev.2.2.2.1
      have hHRev' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hSpecRev.2.2.2.2.1
      obtain ⟨hFlat4, _⟩ := liftRegs4_phaseHaltsFlat_and_canon
        (snap_w := (proj8 snap : RAMSnapshot (numRegs + 4))) hHRev' hSpecRev.2.2.2.2.2.1 hSpecRev.2.2.2.2.2.2.1
        (hSpecRev.2.2.2.2.2.2.2 (flatR2QBufOK Pt ℓ nIO (fun _ => True) false))
      obtain ⟨cRev4, hLoadRev4, hRunRev4⟩ := hFlat4
      obtain ⟨c0', hLoad0', hRel0⟩ := (ramLoad_proj8 w snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))).2 cRev4 hLoadRev4
      have hC0Eq : c0' = c₀ := Option.some.inj (hLoad0'.symm.trans hLoad0)
      subst c0'
      have hcRevPc0 : cRev4.pc = 0 := by have h1 := hRel0.1; have h2 := hC0Props.1; omega
      have hcRevTime0 : cRev4.time = 0 := by have h1 := hRel0.2.2.1; have h2 := hC0Props.2.1; omega
      have hIsRevT : isRevDhBh (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) = true :=
        (isRevDhBh_eq_true_iff _).mpr rfl
      have hpcPRev : cP.pc = 12 + Rw0.handlePreP.length := by simpa [hIsRevT] using hpcP
      have hRelP : CfgLiftRel (12 + Rw0.handlePreP.length) stepsP cP cRev4 :=
        ⟨by rw [hpcPRev, hcRevPc0, Nat.zero_add], hProjP.trans hRel0.2.1,
          by rw [hTimeP, hcRevTime0, Nat.zero_add], by rw [hQP, ← hC0Props.2.2.1]; exact hRel0.2.2.2.1,
          hTchP.trans hRel0.2.2.2.2⟩
      have hSliceRev : ∀ j < (liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)).length,
          Rw.handlePreP[j + (12 + Rw0.handlePreP.length)]? =
            ((liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh))[j]?).map
              (shiftLiftInstr8 (12 + Rw0.handlePreP.length)) := by
        intro j _
        let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
        have hL : (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length)).length +
            (shiftLift8 12 Rw0.handlePreP).length = 12 + Rw0.handlePreP.length := by
          rw [hndlPrefixPrePrologue_length, shiftLift8_length]
        have hG := list_getElem?_append3_right
          (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))
          (shiftLift8 12 Rw0.handlePreP) (shiftLift8 (12 + Rw0.handlePreP.length) preRev) j
        rw [hL] at hG
        exact hG.trans List.getElem?_map
      have hTRev : T0 + stepsP ≤ Tstep := by rw [hStepEq]; omega
      have hEq12 : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (ShortAnsAt _ ansChal))
            (Prod.map id proj12 <$>
              evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP Tstep snap
                (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))) =
          pure (false :: @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), snapRev) := by
        have hEq8 := evalRAMPhase_shiftLift8_restrictAnsPred hSliceRev
          hTRev (fun _ _ h => h) hLoad0 hLoadRev4 eProl hRelP hRunRev4
        have hEq12' := map_proj12_eq (r := numRegs) (restrictAnsPred (ShortAnsAt _ ansChal)) _ _
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh) T0 (proj12 snap)
            (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)))
          hEq8
          (congrArg (simulateQ (restrictAnsPred (ShortAnsAt _ ansChal)))
            (evalRAMPhase_liftRegs4 w T0 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
              (proj8 snap) (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))))
        exact hEq12'.trans (by rw [hEvalRev, simulateQ_pure])
      obtain ⟨⟨out', snap'⟩, hEv', hProjEq⟩ :=
        map_simulateQ_restrictAnsPred_eq_pure (Prod.map id proj12) _ _ hEq12
      simp only [Prod.map, id_eq] at hProjEq
      rcases Prod.mk.inj hProjEq with ⟨rfl, hProjSnap⟩
      have hRun8 := ramRunHaltsFlat_shiftLift8_s7_ramDataFits hSliceRev hTRev T0 (Tstep - stepsP) 0 0 0
        (by omega) hRelP hDFP (ramRunHaltsFlat_mono_Q (Nat.zero_le Tstep) hRunRev4)
      have hFlat8 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePreP Tstep Tstep (bankSz w)
          ansChal (fun s => ∀ x ∈ s, x < bankSz w)
          (fun _ sn _ _ _ _ => RAMDataFits w sn.data ∧ sn.data.regs s7 = cP.data.regs s7)
          snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) := by
        refine ⟨c₀, hLoad0, ?_⟩
        have hR := pureExec_ramRunHaltsFlat eProl (by omega) hRun8
        rw [hfEq] at hR
        exact ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨h.2.2.1, h.2.2.2⟩) hR
      let snap'W : RAMSnapshot Rw.r := snap'
      have hEv'' : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP Tstep snap
          (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) =
          pure (false :: @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
            (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
            (extractDhSecretsResp S ℓ Pt nDh s), snap'W) := hEv'
      have hMemPure : (false :: @BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
            (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
            (extractDhSecretsResp S ℓ Pt nDh s), snap'W) ∈
          support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePreP Tstep snap
              (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)))) := by
        rw [hEv'', simulateQ_pure, support_pure]; exact Set.mem_singleton _
      obtain ⟨_, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub hFlat8 hMemPure
      exact ⟨snap'W, hEv'', hProjSnap.symm ▸ hEvalRev, hProjSnap.symm ▸ hInvRev,
        fun a ha => hMemRev a (hProjSnap ▸ ha), hDF', hs7'.trans hs7P⟩
    · -- 5b. general `gq ≠ .revealDhSecrets`
      intro hNeRev
      obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPre m (proj12 snap) s gq hm hI1 hR1 hMemSnap hLen
      have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
      obtain ⟨bTag, tl, hEncEq, hTightLe, _⟩ := bhGA_encode_cons S ℓ gq
      have hCoupPre := pack.hCoupPre m gq (proj12 snap) s hLen hm hI1 hR1
      generalize hT0_eq : stepFuel w R.tPre R.tPreK ws.game gq = T0 at hStepEq hQLe hH hH' hCnt hWds hCan hCoupPre ⊢
      obtain ⟨hFlat4, _, hEq4⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
        (snap_w := (proj8 snap : RAMSnapshot (R.r + 4)))
        (cap0 := 2 ^ 17 + 1) (cap1 := 18 * ℓ + 2 ^ 26 + 1)
        hw4 hCap217_1 hCapSm_1 hQLe (hEncEq ▸ hH') (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
      rw [← hEncEq] at hFlat4
      obtain ⟨cMid4, hLoadMid4, hRunMid4⟩ := hFlat4
      obtain ⟨c0', hLoad0', hRel0⟩ := (ramLoad_proj8 w snap (BitCodec.encode gq)).2 cMid4 hLoadMid4
      have hC0Eq : c0' = c₀ := Option.some.inj (hLoad0'.symm.trans hLoad0)
      subst c0'
      have hIsRevF : isRevDhBh gq = false := by
        cases hR : isRevDhBh gq with
        | false => rfl
        | true => exact absurd ((isRevDhBh_eq_true_iff gq).mp hR) hNeRev
      have hpcP12 : cP.pc = 12 := by simpa [hIsRevF] using hpcP
      have hcMidPc0 : cMid4.pc = 0 := by have h1 := hRel0.1; have h2 := hC0Props.1; omega
      have hcMidTime0 : cMid4.time = 0 := by have h1 := hRel0.2.2.1; have h2 := hC0Props.2.1; omega
      have hRelP : CfgLiftRel 12 stepsP cP cMid4 :=
        ⟨by rw [hpcP12, hcMidPc0, Nat.zero_add], hProjP.trans hRel0.2.1,
          by rw [hTimeP, hcMidTime0, Nat.zero_add], by rw [hQP, ← hC0Props.2.2.1]; exact hRel0.2.2.2.1,
          hTchP.trans hRel0.2.2.2.2⟩
      have hSliceMid : ∀ j < Rw0.handlePreP.length,
          Rw.handlePreP[j + 12]? = (Rw0.handlePreP[j]?).map (shiftLiftInstr8 12) := by
        intro j hj
        let preRev : RAMProgram Rw0.r := liftRegs4 (revDhPreProg S ℓ w Pt (compNatFB nIO) nDh)
        have hG := list_getElem?_append3_mid
          (hndlPrefixPrePrologue (r := Rw0.r) (12 + Rw0.handlePreP.length))
          (shiftLift8 12 Rw0.handlePreP) (shiftLift8 (12 + Rw0.handlePreP.length) preRev)
          j (by rw [shiftLift8_length]; exact hj)
        rw [hndlPrefixPrePrologue_length] at hG
        exact hG.trans List.getElem?_map
      have hTMid : T0 + 16 + stepsP ≤ Tstep := by rw [hStepEq]; omega
      have hEq8 := evalRAMPhase_shiftLift8_restrictAnsPred hSliceMid
        hTMid hHonSub hLoad0 hLoadMid4 eProl hRelP hRunMid4
      have hLenOK : ∀ pr ∈ support (simulateQ (restrictAnsPred P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
            T0 (proj12 snap) (bTag :: tl))),
          pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 + 1 else 2 ^ 17 + 1 := by
        intro pr hpr
        rw [← hEncEq] at hpr
        obtain ⟨v, _, _, hRel⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr hCoupPre pr hpr
        rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
        · obtain ⟨resp, hp1, hEnc, hDec, ⟨hSh, _⟩, _⟩ := hRel
          unfold ShortAnsAt at hSh
          rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hDec, ← hEnc] at hSh
          rw [hp1, List.length_cons]
          cases bTag <;> simp only [↓reduceIte, Bool.false_eq_true] at hTightLe ⊢ <;> omega
        · obtain ⟨_, chBits, hp1, _, hDec, _⟩ := hRel
          have hSupAt : pr ∈ supportAnsAt (spec := MPrimGA ℓ Pt + SessGA ℓ) ansChal
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
                T0 (proj12 snap) (BitCodec.encode gq)) :=
            support_restrictAnsPred_mono hHonSub _ pr hpr
          have hP := (post_of_stepAt_evalRAMPhase hH hSupAt).2
          rw [hp1] at hP ⊢
          simp only [List.length_cons, hP.2.1]
          cases bTag <;> simp
      have hEq4' := hEq4 P_hon hHonSub hLenOK
      rw [← hEncEq] at hEq4'
      refine ⟨map_proj12_eq (r := R.r) (restrictAnsPred P_hon) _ _ _ hEq8 hEq4', fun pr hpr => ?_⟩
      have hRun8 := ramRunHaltsFlat_shiftLift8_s7_ramDataFits hSliceMid hTMid (T0 + 16) (Tstep - stepsP) 0 0 0
        (by omega) hRelP hDFP (ramRunHaltsFlat_mono_Q (Q₂ := Tstep) (by omega) hRunMid4)
      have hFlat8 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePreP Tstep Tstep (bankSz w)
          ansChal (fun s => ∀ x ∈ s, x < bankSz w)
          (fun _ sn _ _ _ _ => RAMDataFits w sn.data ∧ sn.data.regs s7 = cP.data.regs s7)
          snap (BitCodec.encode gq) := by
        refine ⟨c₀, hLoad0, ?_⟩
        have hR := pureExec_ramRunHaltsFlat eProl (by omega) hRun8
        rw [hfEq] at hR
        exact ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨h.2.2.1, h.2.2.2⟩) hR
      obtain ⟨_, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub hFlat8 hpr
      exact ⟨hDF', hs7'.trans hs7P⟩
  · -- 6. handlePostP
    intro m snap s gq hm hI2 hR2 hMemSnap hLen hDF hs7Le tStep
    have hFuelPack := hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq
    have hStepRevLe : stepFuel w R.tPost R.tPostK ws.game gq + 16 ≤ tStep := hFuelPack.2.1
    have hStepTenLe : 10 * stepFuel w Rw0.tPost Rw0.tPostK ws.game gq + nIO + 120 ≤ tStep := hFuelPack.2.2 hLen
    have hBsLtSR : (BitCodec.encode gq).length + 1 < pack.S_R := by
      have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega
    have hFitBs : Fits w (BitCodec.encode gq).length := lt_trans (by omega) pack.hFitsSR
    have hWfLe : wordsFor w (BitCodec.encode gq).length ≤ (BitCodec.encode gq).length :=
      Computational.Proofs.WordRAM.Link.NativePhaseReloc.wordsFor_le_self w _
    have hLoadFit : Fits w (BitCodec.encode gq).length ∧ Fits w ((packBits w (BitCodec.encode gq)).length + 1) := by
      rw [packBits_length hw0]
      exact ⟨hFitBs, lt_trans (by omega : wordsFor w (BitCodec.encode gq).length + 1 < pack.S_R) pack.hFitsSR⟩
    have hLoadW : ∃ c₀, ramLoad w snap (BitCodec.encode gq) = some c₀ := by
      unfold ramLoad; dsimp only; simp only [hLoadFit, and_self, ↓reduceIte]; exact ⟨_, rfl⟩
    obtain ⟨c₀, hLoad0⟩ := hLoadW
    have hC0Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.queries = 0 ∧ (∀ a ∈ c₀.touched, a < pack.S_R) := by
      have hL := hLoad0
      unfold ramLoad at hL; dsimp only at hL; simp only [hLoadFit, and_self, ↓reduceIte, Option.some.injEq] at hL
      subst hL
      refine ⟨rfl, rfl, rfl, fun a ha => ?_⟩
      simp only [Finset.mem_union, Finset.mem_range] at ha
      rcases ha with h1 | h2
      · exact hMemSnap a h1
      · rw [packBits_length hw0] at h2; omega
    have hCard0 : c₀.touched.card ≤ bankSz w :=
      Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe.touched_card_le_of_lt
        (fun a ha => lt_of_lt_of_le (hC0Props.2.2.2 a ha) hSR_bank) le_rfl
    let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
    dsimp only [tStep] at hStepRevLe hStepTenLe ⊢
    generalize hTstep_eq : stepFuel w Rw.tPost Rw.tPostK ws.game gq = Tstep at hStepRevLe hStepTenLe ⊢
    have hFitNIO : Fits w nIO :=
      lt_trans (by have h1 := pack.hHB_le; change nIO + 756000016 ≤ pack.S_R at h1; omega) pack.hFitsSR
    refine ⟨?_, ?_⟩
    · -- 6a. `.revealDhSecrets`
      rintro rfl
      have hPostProlSlice : ∀ j < 13, Rw.handlePostP[j]? =
          (hndlPrefixPostPrologue (r := Rw0.r) (13 + Rw0.handlePostP.length))[j]? :=
        fun j hj => wrapSessFsGuardProg_getElem?_prol (w := w) Rw0.handlePostP postRev hj
      obtain ⟨stepsP, cP, hStepsP, eProl, hpcP, hTimeP, hQP, hTchP, hProjP, _, hs7P, hDFP⟩ :=
        hndlPrefixPostPrologue_dispatch (S := S) (ℓ := ℓ) (T := Tstep) (S_mem := bankSz w)
          (memOK := fun s => ∀ x ∈ s, x < bankSz w)
          hw64 hPostProlSlice hLoad0 hDF (by omega) hCard0
          (fun a ha => lt_of_lt_of_le (hC0Props.2.2.2 a ha) hSR_bank)
      have hfEq : stepsP + (Tstep - stepsP) = Tstep := Nat.add_sub_cancel' (by omega)
      have hkRev : m < qTot + qTot + 1 := by omega
      have hFuel0_ge : 120 * nIO + 10000000 ≤ stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)) :=
        pack.hFuelA2_ge
      generalize hT0_eq : stepFuel w R.tPost R.tPostK ws.game (.inl (.inl .revealDhSecrets)) = T0 at hStepRevLe hFuel0_ge
      have hSpecRev := revDhPostProg_spec (MPrimGA ℓ Pt + SessGA ℓ) hWin b qStart nIO
        (compNatFB nIO) (compNatHB nIO) (hndlPrefixDelta S ℓ MP qep w n hWin b qStart qs k)
        (qTot + qTot + 1) pack.S_R T0
        ansChal hNE hkRev hI2 hR2.2 hMemSnap (compNat_inOK hw0 hFitNIO hLen) hLay pack.hFitsSR
        hnDhIO pack.hDelta_ge pack.hHmax_le hFuel0_ge
      obtain ⟨snapRev, hEvalRev, hInvRev, hMemRev⟩ := hSpecRev.2.2.2.1
      have hHRev' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hSpecRev.2.2.2.2.1
      obtain ⟨hFlat4, _⟩ := liftRegs4_phaseHaltsFlat_and_canon
        (snap_w := (proj8 snap : RAMSnapshot (numRegs + 4))) hHRev' hSpecRev.2.2.2.2.2.1 hSpecRev.2.2.2.2.2.2.1
        (hSpecRev.2.2.2.2.2.2.2 (flatR2QBufOK Pt ℓ nIO (fun _ => True) true))
      obtain ⟨cRev4, hLoadRev4, hRunRev4⟩ := hFlat4
      obtain ⟨c0', hLoad0', hRel0⟩ := (ramLoad_proj8 w snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))).2 cRev4 hLoadRev4
      have hC0Eq : c0' = c₀ := Option.some.inj (hLoad0'.symm.trans hLoad0)
      subst c0'
      have hcRevPc0 : cRev4.pc = 0 := by have h1 := hRel0.1; have h2 := hC0Props.1; omega
      have hcRevTime0 : cRev4.time = 0 := by have h1 := hRel0.2.2.1; have h2 := hC0Props.2.1; omega
      have hIsRevT : isRevDhBh (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain) = true :=
        (isRevDhBh_eq_true_iff _).mpr rfl
      have hpcPRev : cP.pc = 13 + Rw0.handlePostP.length := by simpa [hIsRevT] using hpcP
      have hRelP : CfgLiftRel (13 + Rw0.handlePostP.length) stepsP cP cRev4 :=
        ⟨by rw [hpcPRev, hcRevPc0, Nat.zero_add], hProjP.trans hRel0.2.1,
          by rw [hTimeP, hcRevTime0, Nat.zero_add], by rw [hQP, ← hC0Props.2.2.1]; exact hRel0.2.2.2.1,
          hTchP.trans hRel0.2.2.2.2⟩
      have hSliceRev : ∀ j < postRev.length,
          Rw.handlePostP[j + (13 + Rw0.handlePostP.length)]? =
            (postRev[j]?).map (shiftLiftInstr8 (13 + Rw0.handlePostP.length)) := by
        intro j hj
        have hG := wrapSessFsGuardProg_getElem?_rev (w := w) Rw0.handlePostP postRev hj
        change (wrapSessFsGuardProg w Rw0.handlePostP postRev)[j + (13 + Rw0.handlePostP.length)]? = _
        rw [hG]
        unfold shiftLift8
        exact List.getElem?_map
      have hTRev : T0 + stepsP ≤ Tstep := by omega
      have hEq12 : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) (ShortAnsAt _ ansChal))
            (Prod.map id proj12 <$>
              evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP Tstep snap
                (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))) =
          pure (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
              (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
              (extractDhSecretsResp S ℓ Pt nDh s), snapRev) := by
        have hEq8 := evalRAMPhase_shiftLift8_restrictAnsPred hSliceRev
          hTRev (fun _ _ h => h) hLoad0 hLoadRev4 eProl hRelP hRunRev4
        have hEq12' := map_proj12_eq (r := numRegs) (restrictAnsPred (ShortAnsAt _ ansChal)) _ _
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh) T0 (proj12 snap)
            (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)))
          hEq8
          (congrArg (simulateQ (restrictAnsPred (ShortAnsAt _ ansChal)))
            (evalRAMPhase_liftRegs4 w T0 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
              (proj8 snap) (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain))))
        exact hEq12'.trans (by rw [hEvalRev, simulateQ_pure])
      obtain ⟨⟨out', snap'⟩, hEv', hProjEq⟩ :=
        map_simulateQ_restrictAnsPred_eq_pure (Prod.map id proj12) _ _ hEq12
      simp only [Prod.map, id_eq] at hProjEq
      rcases Prod.mk.inj hProjEq with ⟨rfl, hProjSnap⟩
      have hRun8 := ramRunHaltsFlat_shiftLift8_s7_ramDataFits hSliceRev hTRev T0 (Tstep - stepsP) 0 0 0
        (by omega) hRelP hDFP (ramRunHaltsFlat_mono_Q (Nat.zero_le Tstep) hRunRev4)
      have hFlat8 : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw.handlePostP Tstep Tstep (bankSz w)
          ansChal (fun s => ∀ x ∈ s, x < bankSz w)
          (fun _ sn _ _ _ _ => RAMDataFits w sn.data ∧ sn.data.regs s7 = cP.data.regs s7)
          snap (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) := by
        refine ⟨c₀, hLoad0, ?_⟩
        have hR := pureExec_ramRunHaltsFlat eProl (by omega) hRun8
        rw [hfEq] at hR
        exact ramRunHaltsFlat_mono (fun _ _ _ _ _ _ h => ⟨h.2.2.1, h.2.2.2⟩) hR
      let snap'W : RAMSnapshot Rw.r := snap'
      have hEv'' : evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP Tstep snap
          (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)) =
          pure (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
            (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
            (extractDhSecretsResp S ℓ Pt nDh s), snap'W) := hEv'
      have hMemPure : (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
            (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
            (extractDhSecretsResp S ℓ Pt nDh s), snap'W) ∈
          support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP Tstep snap
              (BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA S ℓ).Domain)))) := by
        rw [hEv'', simulateQ_pure, support_pure]; exact Set.mem_singleton _
      obtain ⟨_, _, _, _, hDF', hs7'⟩ := post_of_haltsFlat_evalRAMPhase hHonSub hFlat8 hMemPure
      exact ⟨snap'W, hEv'', hProjSnap.symm ▸ hEvalRev, hProjSnap.symm ▸ hInvRev,
        fun a ha => hMemRev a (hProjSnap ▸ ha), hDF', hs7'.trans hs7P⟩
    · -- 6b. general `gq ≠ .revealDhSecrets` (FS-guarded Stage 2!)
      intro hNeRev
      obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPost m (proj12 snap) s gq hm hI2 hR2 hMemSnap hLen
      have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
      obtain ⟨bTag, tl, hEncEq, hTightLe, _⟩ := bhGA_encode_cons S ℓ gq
      have hCoupPost := pack.hCoupPost m gq (proj12 snap) s hLen hm hI2 hR2
      have hQBR := r_handlePost_isQueryBoundP_sess1 S ℓ MP qep w n hWin hLaw hPtW hP hSpqr
        b qStart qs k pack m gq (proj12 snap) s hLen hm hI2 hR2
      dsimp only at hQBR
      have hRw0Step : stepFuel w Rw0.tPost Rw0.tPostK ws.game gq = stepFuel w R.tPost R.tPostK ws.game gq + 16 :=
        stepFuel_wrapHaltCap2_post ℓ w R ws.game gq
      rw [hRw0Step] at hStepTenLe
      generalize hT0_eq : stepFuel w R.tPost R.tPostK ws.game gq = T0 at hStepRevLe hStepTenLe hQLe hH hH' hCnt hWds hCan hCoupPost hQBR ⊢
      let snapW8 : RAMSnapshot (Rw0.r + 8) := snap
      let snapW4 : RAMSnapshot Rw0.r := proj8 snapW8
      let p4 : RAMSnapshot Rw0.r → RAMSnapshot R.r := proj4
      obtain ⟨hFlat4, hCan4, hEq4⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
        (snap_w := (snapW4 : RAMSnapshot (R.r + 4)))
        (cap0 := 2 ^ 17) (cap1 := 18 * ℓ + 2 ^ 26)
        hw4 hCap217 hCapSm hQLe (hEncEq ▸ hH') (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
      rw [← hEncEq] at hFlat4 hCan4
      have hLenOK : ∀ pr ∈ support (simulateQ (restrictAnsPred P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
            T0 (proj12 snap) (bTag :: tl))),
          pr.1.length ≤ if bTag then 18 * ℓ + 2 ^ 26 else 2 ^ 17 := by
        intro pr hpr
        rw [← hEncEq] at hpr
        obtain ⟨v, _, hvH, hEnc, hDec, _⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr hCoupPost pr hpr
        dsimp only at hDec
        have hSh := (pack.hPostHonAns m gq s hLen hm hR2 v hvH).1
        unfold ShortAnsAt at hSh
        rw [bhGA_encode_sigma_eq S ℓ gq _, List.length_append, ← hDec, ← hEnc] at hSh
        omega
      have hEq4' := hEq4 P_hon hHonSub hLenOK
      rw [← hEncEq] at hEq4'
      have hEq4'' : simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (Prod.map id p4 <$>
              evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw0.handlePostP
                (T0 + 16) snapW4 (BitCodec.encode gq)) =
          simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
              T0 (proj12 snap) (BitCodec.encode gq)) := hEq4'
      have hQBRw0 : (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw0.handlePostP
            (T0 + 16) snapW4 (BitCodec.encode gq))).IsQueryBoundP isSessDomain 1 := by
        have hQBR' : (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
            (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePostP
              T0 (proj12 snap) (BitCodec.encode gq))).IsQueryBoundP isSessDomain 1 := hQBR
        rw [← hEq4'', simulateQ_map, OracleComp.isQueryBoundP_map_iff] at hQBR'
        exact hQBR'
      obtain ⟨cMid, hLMid, hRMid⟩ := hFlat4
      have hFlat4Q : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw0.handlePostP (T0 + 16) Tstep (bankSz w)
          ansChal (fun s => ∀ x ∈ s, x < bankSz w) (fun _ _ _ _ _ _ => True) snapW4 (BitCodec.encode gq) :=
        ⟨cMid, hLMid, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ _ => trivial) (ramRunHaltsFlat_mono_Q (Q₂ := Tstep) (by omega) hRMid)⟩
      refine ⟨?_, ?_⟩
      · -- 6b(i). Support inclusion
        intro pr hpr
        let prW : List Bool × RAMSnapshot (Rw0.r + 8) := pr
        obtain ⟨snap8', hMem8, hData8, hTch8, hDF', hs7'⟩ :=
          wrapSessFsGuard_evalRAMPhase_honest_support (S := S) (Pt := Pt) (ℓ := ℓ) (nIO := nIO) (nAns := nAns)
            (T₀ := T0 + 16) (T := Tstep) (Q := Tstep) (S_mem := bankSz w)
            (p₀ := Rw0.handlePostP) (postRev := postRev)
            hw64 hw192 hnAns1 hLawM hLawS hNE hHonSub (by omega) hMemSub hDF hs7Le hNeRev
            hFlat4Q hCan4 hQBRw0 prW hpr
        refine ⟨p4 snap8', ?_, ?_, hTch8, hDF', hs7'⟩
        · rw [← hEq4'', simulateQ_map, support_map]
          exact ⟨(prW.1, snap8'), hMem8, rfl⟩
        · exact congrArg (proj4Data (r := R.r)) hData8
      · -- 6b(ii). Exact `s7`-tracked `trackCorrFlag` equality
        intro initCorr hs7Eq hNoNC
        have hNoNCRw0 : initCorr = false ∨
            (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon)
              (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw0.handlePostP
                (T0 + 16) snapW4 (BitCodec.encode gq))).IsQueryBoundP isNonCorrSessDomain 0 := by
          rcases hNoNC with rfl | hNC
          · exact Or.inl rfl
          · refine Or.inr ?_
            have hNC' := hNC
            rw [← hEq4'', simulateQ_map, OracleComp.isQueryBoundP_map_iff] at hNC'
            exact hNC'
        have hExact8 := wrapSessFsGuard_evalRAMPhase_honest_exact (S := S) (Pt := Pt) (ℓ := ℓ)
          (nIO := nIO) (nAns := nAns) (T₀ := T0 + 16) (T := Tstep) (Q := Tstep) (S_mem := bankSz w)
          (p₀ := Rw0.handlePostP) (postRev := postRev)
          hw64 hw192 hnAns1 hLawM hLawS hNE hHonSub (by omega) hMemSub initCorr hDF hs7Eq hNeRev
          hFlat4Q hCan4 hQBRw0 hNoNCRw0
        have hMap8 := congrArg (Prod.map (Prod.map id p4) id <$> ·) hExact8
        rw [← simulateQ_map (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon),
          Functor.map_map, ← trackCorrFlag_map,
          ← simulateQ_map (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ) P_hon), hEq4''] at hMap8
        exact hMap8

set_option maxHeartbeats 800000 in
/-- Construct `FlatModelNoAbortPred` for `Rw_hndl := hndlPrefixWrapTransducer ...` at
`ansPred := SessHonestAns ℓ` directly from `hndlPrefixWrap_spec_parts` + `hndlPrefixWrap_honest_phases`! -/
theorem hndlPrefixWrap_noAbortPred {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP_b : ModelPrimBundle ℓ Pt)
    (MP : ModelPrimArgs ℓ Pt) (hMP_eq : MP = Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.mpArgsOfBundle MP_b)
    (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) (flip : Bool)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qTot := b.q_total + qStart + qDR
    let counts := bhKindCounts b qStart qDR
    let nIO := sessionIOBound ℓ qep n
    let nAns := sessionGameAnsBound ℓ qep n
    FlatModelNoAbortPred MP_b w nIO bhQueryKind counts Rw ws flip qTot qTot
      (fun _ => nAns) (SessHonestAns ℓ)
      (hndlWrapInvPre pack) (hndlWrapInvPaused pack) (hndlWrapInvPost pack)
      (hndlWrapHPre pack) (hndlWrapHPaused pack) (hndlWrapHPost pack) := by
  subst hMP_eq
  intro Rw ws qDR qTot counts nIO nAns
  let R := hndlPrefixTransducer S ℓ _ qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨kw, hkw, hEq⟩ := hPtW; fun p => (hEq p).le.trans hkw
  have hLawM := lawful_mPrimG_domain ℓ Pt hLaw
  have hLawS := lawful_sessG_domain ℓ
  have hHonSub : ∀ q a, MPrimSessHonestBoth (Pt := Pt) ℓ q a →
      ShortAnsAt (MPrimGA ℓ Pt + SessGA ℓ) ansChal q a :=
    mprimSessHonestBoth_imp_short S
  have hParts := hndlPrefixWrap_spec_parts S ℓ _ qep w n hWin hLaw hPtW hP hSpqr hℓ b qStart qs k flip
    pack hSR_bank hNE hnDhIO
  have hHonPh := hndlPrefixWrap_honest_phases S ℓ _ qep w n hWin hLaw hPtW hP hSpqr hℓ b qStart qs k flip
    pack hSR_bank hNE hnDhIO
  have hR2Head : ∀ rl bs, flatR2QBufOK Pt ℓ nIO (fun _ => True) false rl bs → bs.head? = some false := by
    rintro rl bs (⟨pq, rfl⟩ | ⟨hF, _⟩)
    · rfl
    · cases hF
  let _ : ∀ t : (BhGA S ℓ).Domain, BitCodec ((BhGA S ℓ).Range t) := OracleRangeCodec.codec
  refine
    { hInitH := fun p hp => ?_
      hPreNoAbort := fun fuel rem tRem qPRem wPRem snap gq hInv hHPre hRemPos hLen p hp => ?_
      hResNoAbort := fun gq rem tRem qPRem wPRem snap hInv hHPau p hp => ?_
      hPostNoAbort := fun fuel rem tRem qPRem wPRem snap gq hInv hHPost hRemPos hLen p hp => ?_ }
  · -- hInitH
    have hpHon := evalRAMPhase_noInr_support_subset_honest MP_b hPtLe hP hSpqr hR2Head
      hParts.1.1 hParts.1.2 hLawM hLawS p hp
    obtain ⟨hDF', hs7'⟩ := hHonPh.1.2 p hpHon
    have hpR : (p.1, proj12 p.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.initP R.tInit
          (RAMSnapshot.empty R.r) [])) := by
      rw [← hHonPh.1.1, simulateQ_map, support_map]
      exact Set.mem_image_of_mem _ hpHon
    have hpAt := support_restrictAnsPred_mono hHonSub _ _ hpR
    obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hInit
    obtain ⟨hMem', hEx⟩ := post_of_stepAt_evalRAMPhase hH hpAt
    exact ⟨hMem', hDF', hs7', hEx⟩
  · -- hPreNoAbort
    have hFuelLe := hInv.1
    obtain ⟨hMemSnap, hDFSnap, hs7Snap, s, hI1, hR1⟩ := hHPre
    by_cases hRev : gq = .inl (.inl .revealDhSecrets)
    · obtain ⟨snap', hEv, _, hInv', hMem', hDF', hs7'⟩ :=
        (hHonPh.2.2.2.2.1 fuel snap s gq (by omega) hI1 hR1 hMemSnap hLen hDFSnap).1 hRev
      rw [hEv, simulateQ_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨hMem', hDF', hs7'.trans hs7Snap, s, hInv', hndlPrefixReach1_step_down hR1⟩
    · have hPreP := hParts.2.1 fuel rem tRem qPRem wPRem snap gq hInv hRemPos hLen
      have hpHon : p ∈ support (simulateQ (restrictAnsPred (spec := MPrimGA ℓ Pt + SessGA ℓ)
          (MPrimSessHonestBoth ℓ)) (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none
            Rw.handlePreP (stepFuel w Rw.tPre Rw.tPreK ws.game gq) snap (BitCodec.encode gq))) := by
        generalize hTstep_eq : stepFuel w Rw.tPre Rw.tPreK ws.game gq = Tstep at hPreP hp ⊢
        exact evalRAMPhase_noInr_support_subset_honest MP_b hPtLe hP hSpqr hR2Head
          hPreP.1 hPreP.2 hLawM hLawS p hp
      obtain ⟨hEqPre, hDFs7Pre⟩ :=
        (hHonPh.2.2.2.2.1 fuel snap s gq (by omega) hI1 hR1 hMemSnap hLen hDFSnap).2 hRev
      obtain ⟨hDF', hs7'⟩ := hDFs7Pre p hpHon
      have hpR : (p.1, proj12 p.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.handlePreP
            (stepFuel w R.tPre R.tPreK ws.game gq) (proj12 snap) (BitCodec.encode gq))) := by
        rw [← hEqPre, simulateQ_map, support_map]
        exact Set.mem_image_of_mem _ hpHon
      obtain ⟨v, hvG, _, hRel⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr
        (pack.hCoupPre fuel gq (proj12 snap) s hLen (by omega) hI1 hR1) _ hpR
      have hpAt := support_restrictAnsPred_mono hHonSub _ _ hpR
      obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hPre fuel (proj12 snap) s gq (by omega) hI1 hR1 hMemSnap hLen
      have hMem' : ∀ a ∈ p.2.touched, a < pack.S_R := (post_of_stepAt_evalRAMPhase hH hpAt).1
      rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
      · obtain ⟨resp, hp1, _, _, _, hI1'⟩ := hRel
        dsimp only at hp1 hI1'
        rw [hp1]
        exact ⟨hMem', hDF', hs7'.trans hs7Snap, s', hI1',
          (pack.hReach.2.1 fuel gq s hLen (by omega) hR1).1 r s' hvG⟩
      · obtain ⟨hPau, chBits, hp1, _, hIP'⟩ := hRel
        dsimp only at hp1 hIP'
        rw [hp1]
        exact ⟨hPau, hLen, hMem', hDF', hs7'.trans hs7Snap, pv, s', hIP',
          (pack.hReach.2.1 fuel gq s hLen (by omega) hR1).2 ch pv s' hvG⟩
  · -- hResNoAbort
    obtain ⟨hPau, hLen, hMemSnap, hDFSnap, hs7Snap, pv, s, hIP, hRP⟩ := hHPau
    have hpHon := support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP_b hPtLe hP hSpqr _ p hp
    obtain ⟨hEqRes, hDFs7Res⟩ := hHonPh.2.2.1 gq snap pv s hPau hLen hIP hRP hMemSnap
    obtain ⟨hDF', hs7'⟩ := hDFs7Res hDFSnap p hpHon
    have hpR : (p.1, proj12 p.2) ∈ support (simulateQ (restrictAnsPred (MPrimSessHonestBoth ℓ))
        (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none R.resumeP R.tRes
          (proj12 snap) [flip])) := by
      rw [← hEqRes, simulateQ_map, support_map]
      exact Set.mem_image_of_mem _ hpHon
    have hpAt := support_restrictAnsPred_mono hHonSub _ _ hpR
    obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hRes gq (proj12 snap) pv s flip hPau hLen hIP hRP hMemSnap
    obtain ⟨hMem', hEnc, _, s₂, hI2', hR2'⟩ := post_of_stepAt_evalRAMPhase hH hpAt
    have hNe : p.1 ≠ [] := by
      intro hNil; rw [hNil] at hEnc
      have hPos := encode_bhRange_pos S ℓ gq (ws.game.decR gq [])
      rw [← hEnc] at hPos; exact Nat.not_lt_zero 0 hPos
    exact ⟨hNe, hMem', hDF', by omega, s₂, hI2', hR2'⟩
  · -- hPostNoAbort
    obtain ⟨hFuelLe, _, _, _, _, _⟩ := hInv
    obtain ⟨hMemSnap, hDFSnap, hs7Snap, s, hI2, hR2⟩ := hHPost
    by_cases hRev : gq = .inl (.inl .revealDhSecrets)
    · obtain ⟨snap', hEv, _, hInv', hMem', hDF', hs7'⟩ :=
        (hHonPh.2.2.2.2.2 fuel snap s gq (by omega) hI2 hR2 hMemSnap hLen hDFSnap hs7Snap).1 hRev
      rw [hEv, simulateQ_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      have hPos := encode_bhRange_pos S ℓ (.inl (.inl .revealDhSecrets))
        (extractDhSecretsResp S ℓ Pt (min (min b.q_on b.q_total) S.N_dh) s)
      have hNe : (@BitCodec.encode ((BhG S ℓ).Range (.inl (.inl .revealDhSecrets)))
          (@OracleRangeCodec.codec _ (BhG S ℓ) _ (.inl (.inl .revealDhSecrets)))
          (extractDhSecretsResp S ℓ Pt (min (min b.q_on b.q_total) S.N_dh) s)) ≠ [] := by
        intro hNil; rw [hNil] at hPos; exact Nat.not_lt_zero 0 hPos
      exact ⟨hNe, hMem', hDF', hs7'.symm ▸ hs7Snap, s, hInv', hndlPrefixReach2_step_down hR2⟩
    · have hpHon := support_simMPrimAdv_restrictAnsPred_subset_supportHonest MP_b hPtLe hP hSpqr _ p hp
      obtain ⟨snap₀', hpR, hDataEq, hTchSub, hDF', hs7'⟩ :=
        (hHonPh.2.2.2.2.2 fuel snap s gq (by omega) hI2 hR2 hMemSnap hLen hDFSnap hs7Snap).2 hRev |>.1 p hpHon
      obtain ⟨v, hvG, _, hEnc, _, hI2'⟩ := support_evalRAMPhase_of_phaseOKG hWin hLaw hPtW hP hSpqr
        (pack.hCoupPost fuel gq (proj12 snap) s hLen (by omega) hI2 hR2) _ hpR
      have hpAt := support_restrictAnsPred_mono hHonSub _ _ hpR
      obtain ⟨⟨_, _, hH⟩, _, _, _⟩ := pack.hPost fuel (proj12 snap) s gq (by omega) hI2 hR2 hMemSnap hLen
      have hMem0 : ∀ a ∈ snap₀'.touched, a < pack.S_R := (post_of_stepAt_evalRAMPhase hH hpAt).1
      have hNe : p.1 ≠ [] := by
        intro hNil; rw [hNil] at hEnc
        have hPos := encode_bhRange_pos S ℓ gq (ws.game.decR gq [])
        rw [← hEnc] at hPos; exact Nat.not_lt_zero 0 hPos
      exact ⟨hNe, fun a ha => hMem0 a (hTchSub ha), hDF', hs7', v.2,
        invN_of_data_eq hDataEq hI2', pack.hReach.2.2.2.2 fuel gq s hLen (by omega) hR2 v hvG⟩

/-- Unconditional `SmFsGuardedShort` guarantee for `Rw.handlePostP` on EVERY query `gq` (used by
`MultiSessLift` to show `guardPostCorrSm (A_sm_ram o) ≡ A_sm_ram o` on `ShortAnsAt`). -/
theorem hndlPrefixWrap_handlePost_smFsGuardedShort {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ kw ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kw)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (pack : HndlPrefixCompiledPack S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k)
    (hSR_bank : pack.S_R ≤ bankSz w)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + SessGA ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : (SessGA ℓ).Domain => sessionGameAnsBound ℓ qep n)))
    (hnDhIO : 290 * min (min b.q_on b.q_total) S.N_dh ≤ sessionIOBound ℓ qep n)
    (m : ℕ) (snap : RAMSnapshot (hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k).r)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) (gq : (BhGA S ℓ).Domain) (corr : Bool)
    (hm : m < b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i)
    (hI2 : hndlPrefixInv2 S ℓ MP qep w n hWin b qStart qs k (m + 1) (proj12 snap) s)
    (hR2 : hndlPrefixReach2 S ℓ qep n b qStart qs (m + 1) s)
    (hMemSnap : ∀ a ∈ snap.touched, a < pack.S_R)
    (hLen : (BitCodec.encode gq).length ≤ sessionIOBound ℓ qep n)
    (hDF : RAMDataFits w snap.data)
    (hs7Eq : snap.data.regs s7 = if corr then 1 else 0) :
    let Rw := hndlPrefixWrapTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
    let ws := prefixWire S ℓ Pt
    let nAns := sessionGameAnsBound ℓ qep n
    SmFsGuardedShort (mprimAnsBudget (Pt := Pt) ℓ) nAns
      (fun pr corr' => pr.1 = [] ∨ (RAMDataFits w pr.2.data ∧ pr.2.data.regs s7 = if corr' then 1 else 0))
      corr
      (evalRAMPhase (spec := MPrimGA ℓ Pt + SessGA ℓ) w RAMMacros.none Rw.handlePostP
        (stepFuel w Rw.tPost Rw.tPostK ws.game gq) snap (BitCodec.encode gq)) := by
  intro Rw ws nAns
  let R := hndlPrefixTransducer S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k
  let Rw0 := wrapHaltCap2 ℓ R
  let nIO := sessionIOBound ℓ qep n
  let nDh := min (min b.q_on b.q_total) S.N_dh
  let ansChal := ansBudgetSum (mprimAnsBudget (Pt := Pt) ℓ) (fun _ : (SessGA ℓ).Domain => nAns)
  have hs7Le : snap.data.regs s7 ≤ 1 := by cases corr <;> simp at hs7Eq <;> omega
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · have hHonPh := hndlPrefixWrap_honest_phases S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hℓ
      b qStart qs k false pack hSR_bank hNE hnDhIO
    obtain ⟨snap', hEv, _, _, _, hDF', hs7'⟩ :=
      (hHonPh.2.2.2.2.2 m snap s gq hm hI2 hR2 hMemSnap hLen hDF hs7Le).1 hRev
    rw [hEv]
    exact smFsGuardedShort_pure (Or.inr ⟨hDF', hs7'.trans hs7Eq⟩)
  · have hw4 : 4 ≤ w := le_trans (by decide) hWin.1
    have hw64 : 64 ≤ w := hWin.1
    have hw192 : w ≤ 192 := hWin.2
    have hnAns1 : 1 ≤ nAns := by unfold nAns sessionGameAnsBound CryptoVerification.E2E.Abstract.sessionAnsSlack; omega
    have hLawM := lawful_mPrimG_domain ℓ Pt hLaw
    have hLawS := lawful_sessG_domain ℓ
    have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
    have hCap217 : Fits w (2 ^ 17) := lt_of_lt_of_le (by decide) hPow64
    have hCapSm : Fits w (18 * ℓ + 2 ^ 26) := lt_of_lt_of_le (by omega) hPow64
    have hMemImp : ∀ s : Finset ℕ, (∀ a ∈ s, a < pack.S_R) → (∀ x ∈ s, x < bankSz w) :=
      fun s hs x hx => lt_of_lt_of_le (hs x hx) hSR_bank
    have hMemSub : ∀ s₁ s₂ : Finset ℕ, s₁ ⊆ s₂ → (∀ x ∈ s₂, x < bankSz w) → ∀ x ∈ s₁, x < bankSz w :=
      fun _ _ hsub h2 x hx => h2 x (hsub hx)
    have hStepTenLe : 10 * stepFuel w Rw0.tPost Rw0.tPostK ws.game gq + nIO + 120 ≤
        stepFuel w Rw.tPost Rw.tPostK ws.game gq :=
      (hndlPrefixWrap_stepFuel S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qs k ws.game gq).2.2 hLen
    have hRw0Step : stepFuel w Rw0.tPost Rw0.tPostK ws.game gq = stepFuel w R.tPost R.tPostK ws.game gq + 16 :=
      stepFuel_wrapHaltCap2_post ℓ w R ws.game gq
    rw [hRw0Step] at hStepTenLe
    obtain ⟨⟨Q, hQLe, hH⟩, hCnt, hWds, hCan⟩ := pack.hPost m (proj12 snap) s gq hm hI2 hR2 hMemSnap hLen
    have hH' := ramPhaseHaltsStepAt_mono_S_mem hSR_bank hMemImp hH
    obtain ⟨bTag, tl, hEncEq, _, _⟩ := bhGA_encode_cons S ℓ gq
    generalize hTstep_eq : stepFuel w Rw.tPost Rw.tPostK ws.game gq = Tstep at hStepTenLe ⊢
    generalize hT0_eq : stepFuel w R.tPost R.tPostK ws.game gq = T0 at hStepTenLe hQLe hH' hCnt hWds hCan
    obtain ⟨hFlat4, hCan4, _⟩ := wrapHaltCapByTag_phaseHaltsFlat_and_honest
      (snap_w := (proj8 snap : RAMSnapshot (R.r + 4)))
      (cap0 := 2 ^ 17) (cap1 := 18 * ℓ + 2 ^ 26)
      hw4 hCap217 hCapSm hQLe (hEncEq ▸ hH') (hEncEq ▸ hCnt) (hEncEq ▸ hWds) (hEncEq ▸ hCan)
    rw [← hEncEq] at hFlat4 hCan4
    obtain ⟨cMid, hLMid, hRMid⟩ := hFlat4
    have hFlat4Q : RAMPhaseHaltsFlat (MPrimGA ℓ Pt + SessGA ℓ) w Rw0.handlePostP (T0 + 16) Tstep (bankSz w)
        ansChal (fun s => ∀ x ∈ s, x < bankSz w) (fun _ _ _ _ _ _ => True) (proj8 snap) (BitCodec.encode gq) :=
      ⟨cMid, hLMid, ramRunHaltsFlat_mono (fun _ _ _ _ _ _ _ => trivial) (ramRunHaltsFlat_mono_Q (by omega) hRMid)⟩
    let postRev : RAMProgram Rw0.r := liftRegs4 (revDhPostProg S ℓ w Pt (compNatFB nIO) nDh)
    exact wrapSessFsGuard_evalRAMPhase_smFsGuardedShort (S := S) (Pt := Pt) (ℓ := ℓ)
      (nIO := nIO) (nAns := nAns) (T₀ := T0 + 16) (T := Tstep) (Q := Tstep) (S_mem := bankSz w)
      (p₀ := Rw0.handlePostP) (postRev := postRev)
      hw64 hw192 hnAns1 hLawM hLawS hNE (by omega) hMemSub corr hDF hs7Eq hRev hFlat4Q hCan4

end HonestTransportAndNoAbort

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlPrefixWrapProg
