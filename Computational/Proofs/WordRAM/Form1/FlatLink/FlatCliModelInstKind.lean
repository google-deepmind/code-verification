/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore -- proof-setup: allow-public-import KiCaps, kiCap5InitCode, kiCap5GuardCode, kiKindEval, kiGameQueryGlue, kiPhaseOwnBudget, KiKindPhasePausedCtx, kiKindPhasePaused appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt -- proof-setup: allow-public-import bhKindGuardCode, abortExitCode appear in kindMkCode
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats -- proof-setup: allow-public-import haltedKindWideTransducer_relocBitsTight_le, relocTransducer1BitsTight appear in public signatures
public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds -- proof-setup: allow-public-import redsHalted appears in kiInner_haltedKind
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import AllBhKiQueriesFit, bhAnsBudgetTight, deqOnAnsPred appear in kiInner_haltedKind
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiInst
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep

/-!
# Flat-Link Stage-2 Composition `#66` (`kindRed`) Coroutine (`FlatCliModelInstKind`)

Untrusted, proofs only (`Computational/Proofs/`). Constructs the generic resumable Stage-2
`KiInnerSub` coroutine (`j → j + 1`, working uniformly for BOTH Model `j = 0` and CLI `j = 1`!)
wrapping any child `sub : KiInnerSub` over `BhGA S ℓ` with the concrete Composition `#66`
transducer `R_kind := haltedKindWideTransducer ...` (`BhGA S ℓ → keyIndSpec S`):

1. **Stage-2 Code Layout (`§1`, `kindMkCode`):**
   * Initializes `(sFuel1 j, sFuel2 j, sMode j, sBank j)` plus the 5 `kiCapReg j 0..4` registers
     via `kiCap5InitCode`.
   * Reuses `bhKindGuardCode` and `abortExitCode` from `FlatCliModelInstAdapt`, a 2-instruction
     `outBits = [] → abortExitOff` post-handle check, and `kiCap5GuardCode` on every `hd = true`
     router exit.
   * Tight description-bit bound `subBits + relocTransducer1BitsTight R + 150000`
     (`≤ subBits + 331,000,000` bits for `R_kind`).
2. **Generic Resumable Coroutine (`§2`, `kiInner_step1_kind`):**
   * Driven directly by `KindChainWithin`'s cumulative `(T_R, c_R, W_R)` triple and
     `FlatCliModelInstKindCore.{kiKindPhase_exec, kiKindPhase_resume}`, using induction on `fuel`
     for child game-query handling with zero intermediate `Option` re-wrapping and full
     cross-program `execResume`.
3. **Concrete `#66 kindRed` Instantiation (`§3`, `kiInner_haltedKind`):**
   * Closes `haltedKindWideTransducer` unconditionally using `kindP6Obligations_spec17`,
     `haltedKindResidualWide17_of_obligations{_rc}`, `haltedKindWideTransducer_bundle`, and
     `haltedKindWideTransducer_relocBitsTight_le` (`dfMax = 7`, `relocBits ≤ 330,452,040`).
   * Uses `clampBudget b_ki` so all 5 `kiCapReg` values satisfy `Fits w` unconditionally, while
     preserving full `QueryBounded B b_ki ∧ AllQueriesFit n B.run`, `c_R_exec ≤ modelStepCostMin`
     `MPrimGA` query bound, and exact `KeyInd1KeyRoAdvantage` equality to `Re.kindRed.eval`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKind

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits LawfulBitCodec OracleRAMTransducer RAMBinOp
  RAMCfg RAMCond RAMData RAMInstr RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt
  RAMProgram RAMSnapshot RAMStep RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum decodeOrDefault
  evalRAMPhase linkOverhead packBits ramInstrBits ramLoad ramRunHaltsAt ramTime ramTime0 ramTimeK
  ramQueryIOK restrictAnsAt specAnsAt stepFuel unpackWords wordsFor writeWords)
open _root_.MainSecurity.RAMBound (AllGameQueriesFit)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery KeyIndResponse
  Primitives QueryBudget QueryBounded Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded ramWireMin)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.CryptoGames.CKA (DHFun)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.E2E (Bytes bhKindCounts bhQueryKind keyIndReductionBudget)
open _root_.CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelStepCostMin mprimAnsBudget sessionIOBound simMPrimAdv)
open _root_.CryptoVerification.E2E.RAM (BhG bhGame kindWire modelRAMTime modelRAMTimeByKind
  modelWireMin)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (keyIndResponse_shortAns_of_nominal)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (AllBhKiQueriesFit
  BhAnsWordWFSat bhAnsBudgetTight deqOnAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst
  haltedKindWideBaseTransducer haltedKindWideTransducer haltedKindWideTransducer_bundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
  (haltedKindResidualWide17_of_obligations haltedKindResidualWide17_of_obligations_rc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed (kindP6Obligations_spec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HeadlineClose
  (kindChainWithin_to_modelAdvKLink kindObsChain_to_modelAdvKLink)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos zeroStepAtZero)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (mprim_shortAns_nonempty)
open Computational.Proofs.WordRAM.Form1.Composition.ModelAdvKLink (KindChainWithin KindLoopWithin
  KindObsChain)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker (bhQueryKind_mask_iff)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhGoodAns)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocCallUnit2_instrSum_le_sites_immCapC
  relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiInnerSub KiPrimEnv
  KiSavedAbove kiFold kiFold_bind kiFold_pure kiSavedAbove_embStage_self kiSavedAbove_mono
  kiSavedAbove_sBank kiSavedAbove_sFuel1 kiSavedMemAbove_stageBank_self
  ki_capReg_not_mem_loadGQRegs ki_capReg_not_mem_stageInRegs ki_fR_not_mem_loadGQRegs
  ki_fR_not_mem_stageInRegs ki_savedAbove_not_mem_loadGQRegs ki_savedAbove_not_mem_stageInRegs
  ki_savedBelow_not_mem_loadGQRegs ki_savedBelow_not_mem_stageInRegs ramPhaseToPair)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstStats
  (haltedKindWideTransducer_relocBitsTight_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstAdapt (abortExitCode
  abortExitCode_exec abortExitCode_length abortExitCode_progAllowed abortExitCode_progSmallC
  abortExit_couples bhKindGuardCode bhKindGuardCode_exec bhKindGuardCode_length
  bhKindGuardCode_progAllowed bhKindGuardCode_progSmallC extractLoadBool_exec
  isSavedMemAbove_succ_not_stageBank isSavedMemAbove_succ_not_stageScratchSlot kiSavedAbove_sFuel2
  kiSavedAbove_sMode memStart_writeWords_stageBank setCtrl4_exec stage1AbortCodeLen
  stage1AbortMkCode stage1AbortMkCode_instrBits_le stage1AbortMkCode_length
  stage1AbortMkCode_progAllowed stage1AbortMkCode_progs stage1AbortPhaseDispPCs
  stage1AbortPhaseDispPCs_bounds stage1AbortPhaseDispPCs_length stage1AbortRawBridgeOff
  stage1EntryStageIn_exec stage1FinExit_core stage1HandleEntry_fuel0_exec
  stage1HandleEntry_succ_exec stage1InitLocalPres)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiInst (KiExitHyp KiStepGameHyp
  embStage_fR_val embStage_val ki_capReg_ne_sys ki_savedAbove_ne_sBank ki_savedAbove_ne_sBit
  ki_savedAbove_ne_sFuel1 ki_savedAbove_ne_sFuel2 ki_savedAbove_ne_sMode ki_savedAbove_ne_sys
  ki_savedBelow_ne_sBank ki_savedBelow_ne_sFuel1 ki_savedBelow_ne_sFuel2 ki_savedBelow_ne_sMode
  ki_stepGame_pc_cast sBank_val sBit_val sFuel1_val sFuel2_val sMode_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore (KiCaps
  KiKindPhaseEnv KiKindPhasePausedCtx bhGame_decR_of_pair_encode isProtectedCapReg_kiCapReg isSavedBelow_kiCapReg
  isSavedBelow_ne_kiCapReg kiCap5GuardCode kiCap5GuardCode_length kiCap5GuardCode_progAllowed
  kiCap5GuardCode_progSmallC kiCap5InitCode kiCap5InitCode_exec kiCap5InitCode_length
  kiCap5InitCode_progAllowed kiCap5InitCode_progSmallC kiCapReg kiCapReg_ne_ctrl
  kiCapReg_ne_embStage kiCapReg_ne_sys kiCapReg_val kiFilterTree kiFilterTree_allGameQueriesShortWhere
  kiFilterTree_bind kiFilterTree_pure kiGameQueryGlue kiInitCaps kiInitCaps_le_q_total kiKindEval
  kiKindEval_adv_eq kiKindEval_allGameQueriesShortWhere kiKindEval_mprim_bound
  kiKindEval_queryBounded_and_fit kiKindPhasePaused kiKindPhasePaused_bRem_le kiKindPhasePaused_ext
  kiKindPhase_exec kiKindPhase_resume kiKindQBufOK kiPhaseOwnBudget kiSavedAbove_kiCapReg
  kiSavedAbove_succ_ne_kiCapReg kindUnfilteredEval kindUnfilteredLoop regSmall_kiCapReg)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred
  ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fR capReg_ne_sys exec_bin exec_branch_eq_false
  exec_branch_eq_true exec_const exec_jump fA fR fR_injective isProtectedCapReg linkRegs
  not_isProtectedCapReg_fR packBits_nil queryDispatchLen ramDataFits_empty regALen regAPtr regOne
  regOutLen regOutPtr regW regZero sysReg sysReg_ne sysReg_ne_fR unpackWords_length wordsFor_le_self
  wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (InstrAllowed ProgAllowed advDispFuel
  advQuerySitesAux progAllowed_append)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec extractBoolBitCode_length extractBoolBitCode_progAllowed
  shortAnsAt_sum_inl_iff shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx RegSmall)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  InstrSmallC IsSavedAbove IsSavedMemAbove ProgSmallC bankSz embStage
  extractBoolBitCode_progSmallC hrChain hubBuf1Addr hubBuf2Addr immCapC isSavedAbove_ne_low_fR
  isSavedAbove_ne_sys_work isSavedMemAbove_mono progSmallC_append rChain
  ramInstrBits_sum_le_of_progSmallC regSmall_fR_chain sBit sFuel1 sFuel2 sMode slotBase stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow StageInFits
  StageInMode isSavedBelow_mono isSavedBelow_ne_high_fR isSavedBelow_ne_sys isSavedMemBelow_mono
  isSavedMemBelow_not_highSlot isSavedMemBelow_not_stageBank stageInBits stageInCode
  stageInCode_exec stageInCode_progAllowed stageInCode_progSmallC stageInStepBound
  stageScratchSlot upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2 relocCallUnit2
  relocCallUnit2_progAllowed)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere
  loadBoolForStageCode loadBoolForStageCode_exec loadBoolForStageCode_length
  loadBoolForStageCode_progAllowed loadBoolForStageCode_progSmallC loadGQWordsAtStageBankCode
  loadGQWordsAtStageBankCode_exec loadGQWordsAtStageBankCode_length
  loadGQWordsAtStageBankCode_progAllowed loadGQWordsAtStageBankCode_progSmallC
  relocCallDispPC2_stage_bounds relocCallUnit2_stage_length sBank shortAnsAt_of_pair_encode_append
  stageInCodeLen stageInCode_length stagePhaseRouterCode stagePhaseRouterCode_length
  stagePhaseRouterCode_progAllowed stagePhaseRouterCode_progSmallC stageRawQBridgeAndRetCode
  stageRawQBridgeAndRetCode_length stageRawQBridgeAndRetCode_progAllowed
  stageRawQBridgeAndRetCode_progSmallC stageUnitLen2)

/-! ## §1. Stage-2 `R_kind` Code Layout (`kindMkCode`) -/

local macro "kik_val" : tactic =>
  `(tactic| (
    have _ : rChain = 2176 := rfl
    simp only [regZero, regOne, regW, regAPtr, regALen, regOutPtr, regOutLen,
      sFuel1_val, sFuel2_val, sMode_val, sBit_val, sBank_val, embStage_fR_val, embStage_val,
      kiCapReg_val, sysReg_val, capReg_val, fA_val, fR_val, Fin.val_mk]
    first | decide | omega))

section KindMkCode

abbrev kindMkCode {r_A : ℕ} (w slotWords : ℕ) (j : Fin 8)
    (subCodeLen subEntryOff subQRetOff subNumCallers : ℕ)
    (subMkCode : (basePC qUpPC hDonePC midPrimPC faultPC : ℕ) → RAMProgram (linkRegs rChain r_A))
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160) (qTot cnt0 cnt1 nMax : ℕ) (initCaps : KiCaps) :=
  stage1AbortMkCode w slotWords j subCodeLen subEntryOff subQRetOff subNumCallers subMkCode
    R (by omega : R.r ≤ 256) qTot cnt0 cnt1 (kiCap5InitCode j initCaps) 5
    (fun ab ret => [ .branch (.eq regALen regZero) ab, .jump ret ]) 2
    (kiCap5GuardCode j nMax) 28

abbrev kindRawBridgeOff (r_A : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160)
    (subCodeLen w : ℕ) : ℕ :=
  stage1AbortRawBridgeOff r_A j R (by omega : R.r ≤ 256) subCodeLen w 5 2 28

abbrev kindCodeLen (r_A : ℕ) (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160)
    (subCodeLen w : ℕ) : ℕ :=
  stage1AbortCodeLen r_A j R (by omega : R.r ≤ 256) subCodeLen w 5 2 28

abbrev kindPhaseDispPCs {r_A : ℕ} (j : Fin 8) (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160)
    (subCodeLen w basePC : ℕ) : List ℕ :=
  stage1AbortPhaseDispPCs (r_A := r_A) j R (by omega : R.r ≤ 256) subCodeLen w 5 2 basePC

end KindMkCode

/-! ## §2. Generic Stage-2 Resumable Coroutine (`kiInner_step1_kind`) -/

section GenericKindStep

private theorem ramRunHaltsAt_mono_sp_kind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q Sp₁ Sp₂ : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hSp : Sp₁ ≤ Sp₂) (hMem : ∀ s, memOK₁ s → memOK₂ s) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p T Q Sp₁ ansB memOK₁ post fuel c →
      ramRunHaltsAt spec w p T Q Sp₂ ansB memOK₂ post fuel c
  | 0, _, h => h
  | fuel + 1, c, ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, le_trans h3 hSp, hMem _ h4, by
        unfold _root_.MainSecurity.ramQueryPreOK at h5 ⊢
        cases hp : p[c.pc]? with
        | none => trivial
        | some ins =>
            rw [hp] at h5
            cases ins with
            | query _ _ _ _ => exact ⟨h5.1, le_trans h5.2.1 hSp, hMem _ h5.2.2⟩
            | _ => trivial,
        fun st hst => by
        have h' := h6 st hst
        cases st with
        | next c' => exact ramRunHaltsAt_mono_sp_kind hSp hMem h'
        | halt _ _ => exact ⟨h'.1, h'.2.1, le_trans h'.2.2.1 hSp, hMem _ h'.2.2.2.1, h'.2.2.2.2⟩
        | fault => exact h'⟩

private theorem ramPhaseHaltsStepAt_mono_sp_kind {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q Sp₁ Sp₂ : ℕ} {p : RAMProgram r} {ansB : spec.Domain → ℕ}
    {memOK₁ memOK₂ : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool}
    (hSp : Sp₁ ≤ Sp₂) (hMem : ∀ s, memOK₁ s → memOK₂ s)
    (hH : RAMPhaseHaltsStepAt spec w p T Q Sp₁ ansB memOK₁ post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q Sp₂ ansB memOK₂ post snap bs := by
  obtain ⟨c₀, hLd, hRun⟩ := hH
  exact ⟨c₀, hLd, ramRunHaltsAt_mono_sp_kind hSp hMem hRun⟩

/-- Cumulative remaining time budget for Stage-2 `R_kind` (excluding `caps_ki 0 * kiGameQueryGlue`
and child `sub` budget). -/
@[expose] def kindRemBudget (w subNumCallers dfMax nIO fuel T_rem c_rem w_rem : ℕ) : ℕ :=
  2 * T_rem + 34 * w_rem + c_rem * (170 + 2 * (subNumCallers + 6) + 2 * dfMax) +
  fuel * (nIO + 21 * w + 160) + 120

/-- Filtered Stage-2 loop + finish tree matching `kindMkCode` branch-for-branch. -/
@[expose] def kindLoopTree {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) (fuel c0 c1 : ℕ)
    (snap : RAMSnapshot R.r) (caps : KiCaps)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
  kiFilterTree nMax false (kindUnfilteredLoop w nIO R oa fuel c0 c1 snap) caps
    (fun res caps' =>
      match res with
      | none => pure false
      | some (bOut, snapF) =>
          kiFilterTree nMax false
            (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
              R.finishP R.tFin snapF [bOut])
            caps' (fun resF _ => pure (decodeOrDefault false resF.1)))

@[expose] def kindTailAfterInit {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    (List Bool × RAMSnapshot R.r) → KiCaps →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
  fun (_, snap₀) caps => kindLoopTree w nIO nMax R qTot cnt0 cnt1 snap₀ caps oa

@[expose] def kindTailAfterHandle {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) (fuel' c0' c1' : ℕ)
    (gq : (BhGA S ℓ).Domain)
    (mx : (BhGA S ℓ).Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    (List Bool × RAMSnapshot R.r) → KiCaps →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
  fun (outBits, snap') caps =>
    if outBits = [] then pure false
    else kindLoopTree w nIO nMax R fuel' c0' c1' snap' caps (mx ((bhGame S ℓ).decR gq outBits))

@[expose] def kindTailFin {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup} {r₀ : ℕ} :
    (List Bool × RAMSnapshot r₀) → KiCaps →
      OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool :=
  fun (outBits, _) _ => pure (decodeOrDefault false outBits)

private theorem kindLoopTree_short {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) (fuel c0 c1 : ℕ)
    (snap : RAMSnapshot R.r) (caps : KiCaps)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (fun _ => nMax)
      nMax (fun _ => True) (kindLoopTree w nIO nMax R fuel c0 c1 snap caps oa) := by
  refine kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ caps _ fun res caps' => ?_
  rcases res with _ | ⟨bOut, snapF⟩
  · simp [AllGameQueriesShortWhere]
  · exact kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ caps' _
      fun _ _ => by simp [AllGameQueriesShortWhere]

private theorem kiKindEval_eq_init {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ) (caps : KiCaps)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) :
    kiKindEval w nIO nMax R qTot cnt0 cnt1 caps oa =
      kiFilterTree nMax false
        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
          R.initP R.tInit (RAMSnapshot.empty R.r) [])
        caps (kindTailAfterInit w nIO nMax R qTot cnt0 cnt1 oa) := by
  unfold kiKindEval kindUnfilteredEval kindTailAfterInit kindLoopTree
  rw [kiFilterTree_bind]
  congr 1
  funext res₀ caps₀
  rw [kiFilterTree_bind]
  congr 1
  funext res caps'
  rcases res with _ | ⟨bOut, snapF⟩
  · exact kiFilterTree_pure ..
  · rw [kiFilterTree_bind]
    congr 1

/-- Specification bundle for wrapping a Stage-2 `R_kind` transducer satisfying `KindChainWithin`
around any child `sub : KiInnerSub` over `BhGA S ℓ` at stage `j : Fin 8`. -/
structure KiStep1KindSpec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ) (initCaps : KiCaps)
    (sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160) : Prop where
  hLawOut : LawfulBitCodec (KeyIndQuery S)
  hNE_mp : ∀ mpq : (MPrimGA ℓ Pt).Domain, ∃ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a
  hSubAInLen : sub.aInLen = 0
  hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
    initP0 m₁ r₁ →
    (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
    (∀ k, r₂ k = r₁ k) →
    initP0 m₂ r₂
  hChain : KindChainWithin (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 S_R T_R c_R W_R R
  hSRBank : S_R ≤ bankSz w
  hTRBank : T_R ≤ bankSz w
  hwTR : w * T_R < 2 ^ w
  hSitesInit : (advQuerySitesAux 0 R.initP).length < 2 ^ w
  hSitesHandle : (advQuerySitesAux 0 R.handleP).length < 2 ^ w
  hSitesFin : (advQuerySitesAux 0 R.finishP).length < 2 ^ w
  hDfInit : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ dfMax
  hDfHandle : advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ dfMax
  hDfFin : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ dfMax
  hSlotIn : wordsFor w nIO ≤ slotWords
  hFitIn : Fits w nIO
  hnMax20 : nMax ≤ 2 ^ 20
  hSlotOut : wordsFor w nMax ≤ slotWords
  hFitTotOut : Fits w (2 * nMax + 1)
  hBufOut : wordsFor w (2 * nMax) ≤ bankSz w
  hQFit : Fits w qTot
  hC0Fit : Fits w cnt0
  hC1Fit : Fits w cnt1
  hFitCaps : ∀ k : Fin 5, Fits w (initCaps k)

/-- Paused context for `kiInner_step1_kind`. -/
inductive KindPausedCtx {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup} (r₀ : ℕ) (SubCtx : Type) where
  | inInit (tI cI wI : ℕ) (pCtx : KiKindPhasePausedCtx r₀)
  | inHandle (fuel' c0' c1' T_rem c_rem W_rem tH cH wH : ℕ) (gq_in : (BhGA S ℓ).Domain)
      (subCont : (BhGA S ℓ).Range gq_in → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
      (subBRem : ℕ) (subCtx : SubCtx) (pCtx : KiKindPhasePausedCtx r₀)
  | inFin (tF cF wF : ℕ) (pCtx : KiKindPhasePausedCtx r₀)

/-- Paused invariant for `kiInner_step1_kind`. -/
@[expose] def kindPausedInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8)
    (nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ) (initCaps : KiCaps)
    (sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160)
    (kq : KeyIndQuery S)
    (cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
    (bRem : ℕ)
    (ctx : KindPausedCtx (ℓ := ℓ) (Pt := Pt) (S := S) R.r sub.PausedCtx)
    (c : RAMCfg (linkRegs rChain r_A)) : Prop :=
  match ctx with
  | .inInit tI cI wI pCtx =>
      tI ≤ R.tInit ∧ tI ≤ T_R ∧ cI ≤ c_R ∧ wI ≤ W_R ∧
      kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
        nMax w slotWords sub.numCallers dfMax 0 tI R.tInit tI (bankSz w) cI wI (initCaps 0)
        j hr₀ R.initP
        (fun (_ : List Bool) (snap₀ : RAMSnapshot R.r) =>
          KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R qTot cnt0 cnt1 (T_R - tI) (c_R - cI) (W_R - wI) snap₀)
        (1 + sub.timeBudget + kindRemBudget w sub.numCallers dfMax nIO qTot (T_R - tI) (c_R - cI) (W_R - wI))
        (fun c' => InitBelow w initP0 j.val c' ∧ c'.data.regs (sFuel1 j) = qTot ∧
          c'.data.regs (sFuel2 j) = cnt0 ∧ c'.data.regs (sMode j) = cnt1)
        (kindTailAfterInit w nIO nMax R qTot cnt0 cnt1 (sub.comp ()))
        kq cont bRem pCtx c
  | .inHandle fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx pCtx =>
      fuel' < qTot ∧ c0' ≤ cnt0 ∧ c1' ≤ cnt1 ∧
      T_rem ≤ T_R ∧ c_rem ≤ c_R ∧ W_rem ≤ W_R ∧
      tH ≤ stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq_in ∧
      tH ≤ T_rem ∧ cH ≤ c_rem ∧ wH ≤ W_rem ∧
      (BitCodec.encode gq_in).length ≤ nIO ∧
      kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
        nMax w slotWords sub.numCallers dfMax 1 tH (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq_in)
        tH (bankSz w) cH wH (initCaps 0)
        j hr₀ R.handleP
        (fun outBits snap' =>
          outBits ≠ [] →
            (∃ ans, BitCodec.encode (⟨gq_in, ans⟩ : Σ q', (BhGA S ℓ).Range q') =
              BitCodec.encode gq_in ++ outBits) ∧
            outBits.length ≤ bhAnsBudgetTight S ℓ gq_in ∧
            BhAnsWordWFSat w S ℓ gq_in ((bhGame S ℓ).decR gq_in outBits) ∧
            KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel' c0' c1' (T_rem - tH) (c_rem - cH) (W_rem - wH) snap')
        (5 + subBRem + kindRemBudget w sub.numCallers dfMax nIO fuel' (T_rem - tH) (c_rem - cH) (W_rem - wH))
        (fun c' => sub.pausedInv gq_in subCont subBRem subCtx c' ∧
          c'.data.regs (sFuel1 j) = fuel' ∧ c'.data.regs (sFuel2 j) = c0' ∧
          c'.data.regs (sMode j) = c1')
        (kindTailAfterHandle w nIO nMax R fuel' c0' c1' gq_in subCont)
        kq cont bRem pCtx c
  | .inFin tF cF wF pCtx =>
      tF ≤ R.tFin ∧ tF ≤ T_R ∧ cF ≤ c_R ∧ wF ≤ W_R ∧
      kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
        nMax w slotWords sub.numCallers dfMax 2 tF R.tFin tF (bankSz w) cF wF (initCaps 0)
        j hr₀ R.finishP (fun _ _ => True) 0 (fun _ => True)
        kindTailFin
        kq cont bRem pCtx c

/-- Child-side state threaded across `sub` inside `kiInner_step1_kind`. -/
abbrev KindSubState (r₀ : ℕ) (σ_ext : Type) : Type :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × KiCaps × RAMSnapshot r₀) × σ_ext

/-- Direct child step handler for `kiInner_step1_kind` (matches `kiKindPhase_exec` syntactically;
recursive child query handling is proved by induction on `fuel`!). -/
private def kindSubStepGame {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (w nIO nMax : ℕ) (R : OracleRAMTransducer)
    {σ_ext β : Type}
    (stepGame : (kq : KeyIndQuery S) →
      ((keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) →
      σ_ext →
      (({ a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :
    (gq : (BhGA S ℓ).Domain) →
      ((BhGA S ℓ).Range gq → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool) →
      KindSubState R.r σ_ext →
      (({ a : (BhGA S ℓ).Range gq // ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq a } →
          KindSubState R.r σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β) :=
  fun gq mx st _K_sub =>
    match st.1.1 with
    | 0 => K_halt false st.2
    | fuel' + 1 =>
        let c0 := st.1.2.1
        let c1 := st.1.2.2.1
        let caps := st.1.2.2.2.2.2.2.1
        let snap := st.1.2.2.2.2.2.2.2
        if (BitCodec.encode gq).length ≤ nIO then
          if (if bhQueryKind gq = 1 then c1 else c0) = 0 then K_halt false st.2
          else
            let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
            let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
            kiFold PE.simMPrim stepGame K_halt
              (kiFilterTree nMax false
                (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                  (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq))
                caps (kindTailAfterHandle w nIO nMax R fuel' c0' c1' gq mx))
              st.2
        else K_halt false st.2

/-- Exact `kiFold` commutation between `kindLoopTree` and `sub`'s `kiFold` with `kindSubStepGame`. -/
private theorem kiFold_kindLoop_eq {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    (w nIO nMax : ℕ) (R : OracleRAMTransducer)
    {σ_ext β : Type}
    (stepGame : (kq : KeyIndQuery S) →
      ((keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) →
      σ_ext →
      (({ a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
    (fuel c0 c1 T_rem c_rem W_rem : ℕ) (caps : KiCaps) (snap : RAMSnapshot R.r) (st : σ_ext) :
    kiFold PE.simMPrim stepGame K_halt (kindLoopTree w nIO nMax R fuel c0 c1 snap caps oa) st =
      kiFold PE.simMPrim
        (kindSubStepGame PE w nIO nMax R stepGame K_halt)
        (fun bOut st_sub =>
          kiFold PE.simMPrim stepGame K_halt
            (kiFilterTree nMax false
              (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                R.finishP R.tFin st_sub.1.2.2.2.2.2.2.2 [bOut])
              st_sub.1.2.2.2.2.2.2.1 kindTailFin)
            st_sub.2)
        oa ((fuel, c0, c1, T_rem, c_rem, W_rem, caps, snap), st) := by
  induction oa using OracleComp.inductionOn generalizing fuel c0 c1 T_rem c_rem W_rem caps snap st with
  | pure bOut => simp only [kindLoopTree, kindUnfilteredLoop, kiFold_pure]; rfl
  | query_bind q mx ih =>
      rcases q with u | (mpq | gq)
      · change ((liftM ((unifSpec + specAnsAt spec_out ansOut).query (.inl u)) : OracleComp _ _) >>=
            fun v => kiFold PE.simMPrim stepGame K_halt (kindLoopTree w nIO nMax R fuel c0 c1 snap caps (mx v)) st) = _
        exact bind_congr fun v => ih v fuel c0 c1 T_rem c_rem W_rem caps snap st
      · change PE.simMPrim mpq >>=
            (fun a => kiFold PE.simMPrim stepGame K_halt (kindLoopTree w nIO nMax R fuel c0 c1 snap caps (mx a.1)) st) = _
        exact bind_congr fun a => ih a.1 fuel c0 c1 T_rem c_rem W_rem caps snap st
      · cases fuel with
        | zero => simp only [kindLoopTree, kindUnfilteredLoop]; rfl
        | succ fuel' =>
            have hStepBind : ∀ c0' c1',
                kiFilterTree nMax false
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                    (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq) >>= fun res =>
                    if res.1 = [] then pure none
                    else kindUnfilteredLoop w nIO R (mx ((bhGame S ℓ).decR gq res.1)) fuel' c0' c1' res.2)
                  caps (fun res caps' => match res with
                    | none => pure false
                    | some (bOut, snapF) => kiFilterTree nMax false
                        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                          R.finishP R.tFin snapF [bOut]) caps' (fun resF _ => pure (decodeOrDefault false resF.1))) =
                kiFilterTree nMax false
                  (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                    (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq))
                  caps (kindTailAfterHandle w nIO nMax R fuel' c0' c1' gq mx) := fun c0' c1' => by
              rw [kiFilterTree_bind]; congr 1; funext res caps'
              by_cases hNil : res.1 = [] <;> simp only [hNil, ↓reduceIte, kindTailAfterHandle, kiFilterTree_pure, kindLoopTree]
            have hL0 : kindLoopTree w nIO nMax R (fuel' + 1) c0 c1 snap caps
                (liftM ((unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)).query (.inr (.inr gq))) >>= mx) =
                kiFilterTree nMax false
                  (if (BitCodec.encode gq).length ≤ nIO then
                    if bhQueryKind gq = 1 then
                      if c1 = 0 then pure none
                      else evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                        (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq) >>= fun res =>
                        if res.1 = [] then pure none
                        else kindUnfilteredLoop w nIO R (mx ((bhGame S ℓ).decR gq res.1)) fuel' c0 (c1 - 1) res.2
                    else
                      if c0 = 0 then pure none
                      else evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.handleP
                        (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap (BitCodec.encode gq) >>= fun res =>
                        if res.1 = [] then pure none
                        else kindUnfilteredLoop w nIO R (mx ((bhGame S ℓ).decR gq res.1)) fuel' (c0 - 1) c1 res.2
                  else pure none) caps
                  (fun res caps' => match res with
                    | none => pure false
                    | some (bOut, snapF) => kiFilterTree nMax false
                        (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                          R.finishP R.tFin snapF [bOut]) caps' (fun resF _ => pure (decodeOrDefault false resF.1))) := rfl
            rw [hL0]
            dsimp only [kiFold, OracleComp.construct_query_bind, kindSubStepGame]
            by_cases hLen : (BitCodec.encode gq).length ≤ nIO
            · by_cases hk : bhQueryKind gq = 1
              · by_cases hc : c1 = 0
                · simp only [hLen, hk, hc, ↓reduceIte, kiFilterTree_pure, OracleComp.construct_pure]
                · simp only [hLen, hk, hc, ↓reduceIte, hStepBind]
              · by_cases hc : c0 = 0
                · simp only [hLen, hk, hc, ↓reduceIte, kiFilterTree_pure, OracleComp.construct_pure]
                · simp only [hLen, hk, hc, ↓reduceIte, hStepBind]
            · simp only [hLen, ↓reduceIte, kiFilterTree_pure, OracleComp.construct_pure]

set_option maxHeartbeats 2400000 in
/-- Extracted `execStart ∧ execResume` coupling for `kiInner_step1_kind` (Rule A: kept strictly
outside the `KiInnerSub` `def` so kernel reduction never touches the proof term). -/
private theorem kiInner_step1_kind_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ) (initCaps : KiCaps)
    (sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160)
    (KS : KiStep1KindSpec PE j G_geom nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps
      sub R hr₀)
    {σ_ext β : Type}
    {maxTime abortPC dPC faultPC basePC qUpPC hDonePC : ℕ}
    {extraRets : List ℕ} {p : RAMProgram (linkRegs rChain r_A)}
    (hMode : ModeSpec mode spec_out w clsP)
    (H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      ((sub.mkRetTargets basePC ++
          kindPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC) ++ extraRets)
      faultPC p)
    (hCallerFit : Fits w ((sub.numCallers + 3) + extraRets.length))
    (hProg : ProgAt p basePC
      (kindMkCode w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode
        R hr₀ qTot cnt0 cnt1 nMax initCaps basePC qUpPC hDonePC
        (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC))
    (Rel_final : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → β → Prop)
    (parentReserve : σ_ext → ℕ)
    (parentInv : σ_ext → RAMCfg (linkRegs rChain r_A) → Prop)
    (hParentPres : ∀ {st : σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      parentInv st c₁ →
      (∀ rg, KiSavedAbove (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) →
      parentInv st c₂)
    (stepGame : (kq : KeyIndQuery S) →
      ((keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) →
      σ_ext →
      (({ a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a } → σ_ext →
          OracleComp (unifSpec + specAnsAt spec_out ansOut) β) →
        OracleComp (unifSpec + specAnsAt spec_out ansOut) β))
    (K_halt : Bool → σ_ext → OracleComp (unifSpec + specAnsAt spec_out ansOut) β)
    (hStepGame : KiStepGameHyp (ansOut := ansOut) (clsP := clsP) w slotWords maxTime qUpPC
      (basePC + (kindRawBridgeOff r_A j R hr₀ sub.codeLen w + 58)) (fun _ => nMax) nMax (fun _ => True)
      (j.val + 1) p Rel_final parentReserve parentInv
      (kindPausedInv j nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps sub R hr₀) stepGame)
    (hExit : KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime hDonePC (j.val + 1) p Rel_final
      parentReserve parentInv K_halt) :
    let timeB := sub.timeBudget +
      kindRemBudget w sub.numCallers dfMax nIO qTot T_R c_R W_R +
      initCaps 0 * kiGameQueryGlue w dfMax nMax + 150
    (∀ (a : Unit) (st₀ : σ_ext) (caps : Fin 4 → ℕ) (c_in : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_in → InitBelow w initP0 (j.val + 1) c_in → parentInv st₀ c_in →
      (∀ cls : Fin 4, c_in.data.regs (capReg cls) = caps cls) →
      c_in.pc = basePC + sub.codeLen →
      unpackWords w c_in.data.mem (upGQSlot w slotWords (j.val + 1)) 0 = BitCodec.encode a →
      c_in.time + timeB + parentReserve st₀ ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime c_in))
        (kiFold PE.simMPrim stepGame K_halt
          (kiKindEval w nIO nMax R qTot cnt0 cnt1 initCaps (sub.comp ())) st₀))
    ∧
    (∀ (kq : KeyIndQuery S)
      (cont : (keyIndSpec S).Range kq → OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (bRem : ℕ) (ctx : KindPausedCtx (ℓ := ℓ) (Pt := Pt) (S := S) R.r sub.PausedCtx)
      (ans : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a })
      (ansBits : List Bool) (st₀ : σ_ext) (caps : Fin 4 → ℕ)
      (cRet : RAMCfg (linkRegs rChain r_A)),
      BitCodec.encode (⟨kq, ans.1⟩ : Σ q', (keyIndSpec S).Range q') = BitCodec.encode kq ++ ansBits →
      ansBits.length ≤ nMax →
      GlobalStateInv w cRet → parentInv st₀ cRet →
      kindPausedInv j nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps sub R hr₀
        kq cont bRem ctx cRet →
      (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps cls) →
      cRet.pc = basePC + (kindRawBridgeOff r_A j R hr₀ sub.codeLen w + 58) →
      cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + (j.val + 1)) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      cRet.time + bRem + parentReserve st₀ ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut)
          (ramExec (spec := spec_out) w p maxTime cRet))
        (kiFold PE.simMPrim stepGame K_halt (cont ans.1) st₀)) := by
  let hr256 : R.r ≤ 256 := by omega
  let entryOff := sub.codeLen
  let initUnitOff := entryOff + 9 + stageInCodeLen w (.constBits [])
  let uInit := stageUnitLen2 r_A j hr256 R.initP
  let passAOff := initUnitOff + uInit
  let handleEntryOff := passAOff + 1
  let handleUnitOff := handleEntryOff + 51
  let uHandle := stageUnitLen2 r_A j hr256 R.handleP
  let postHandleOff := handleUnitOff + uHandle
  let childHaltOff := postHandleOff + 2
  let finUnitOff := childHaltOff + 9
  let uFin := stageUnitLen2 r_A j hr256 R.finishP
  let abortExitOff := finUnitOff + uFin
  let initRouterOff := abortExitOff + 3
  let handleRouterOff := initRouterOff + 6
  let finRouterOff := handleRouterOff + 6
  let cap5GuardOff := finRouterOff + 6
  let rawBridgeOff := cap5GuardOff + 28
  have hj8 := j.isLt
  have hw64 := G_geom.hw_lo
  have hw12 : 12 ≤ w := by omega
  have hPow := G_geom.pow_eq
  have hBankEnd12 : stageBank w j + bankSz w ≤ 12 * bankSz w := by
    unfold stageBank
    have : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hRawBrEq : basePC + rawBridgeOff + 58 =
      basePC + (kindRawBridgeOff r_A j R hr₀ sub.codeLen w + 58) := by
    dsimp [rawBridgeOff, cap5GuardOff, finRouterOff, handleRouterOff, initRouterOff, abortExitOff,
      finUnitOff, childHaltOff, postHandleOff, handleUnitOff, handleEntryOff, passAOff,
      initUnitOff, entryOff, kindRawBridgeOff, stage1AbortRawBridgeOff]; omega
  obtain ⟨pSub, ⟨pSetCtrl, pCap5Init, pStgIn⟩, pInitU, pPassA, pHandleE, pHandleU, pPostH, pChildH,
    pFinU, pAbEx, ⟨pR0, pR1, pR2⟩, pCap5, pRawBr⟩ :=
    stage1AbortMkCode_progs w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode sub.hCodeLen R hr256 qTot cnt0 cnt1 (kiCap5InitCode j initCaps) 5
      (kiCap5InitCode_length j initCaps) (fun ab ret => [ .branch (.eq regALen regZero) ab, .jump ret ]) 2
      (fun _ _ => rfl) (kiCap5GuardCode j nMax) 28 (fun _ _ _ => kiCap5GuardCode_length j nMax _ _ _)
      basePC qUpPC hDonePC (PE.midPrimHubPC (dPC + queryDispatchLen mode)) faultPC hProg
  have H_sub : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
      (sub.mkRetTargets basePC ++ (kindPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC ++ extraRets))
      faultPC p := by simpa [List.append_assoc] using H
  have hCallerFitSub : Fits w (sub.numCallers +
      (kindPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC ++ extraRets).length) := by
    rw [List.length_append, stage1AbortPhaseDispPCs_length]; unfold Fits at hCallerFit ⊢; omega
  have hAbort := abortExit_couples (ansOut := ansOut) (clsP := clsP) j G_geom pAbEx Rel_final parentReserve parentInv hParentPres K_halt hExit
  let mkParentReserve_sub : KindSubState R.r σ_ext → ℕ :=
    fun ((fuel, _, _, T_rem, c_rem, W_rem, caps_ki, _), st_e) =>
      kindRemBudget w sub.numCallers dfMax nIO fuel T_rem c_rem W_rem +
      caps_ki 0 * kiGameQueryGlue w dfMax nMax + parentReserve st_e
  let mkParentInv_sub (maxFuel : ℕ) : KindSubState R.r σ_ext → RAMCfg (linkRegs rChain r_A) → Prop :=
    fun ((fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap), st_e) c =>
      fuel ≤ maxFuel ∧ parentInv st_e c ∧ fuel ≤ qTot ∧ c0 ≤ cnt0 ∧ c1 ≤ cnt1 ∧
      T_rem ≤ T_R ∧ c_rem ≤ c_R ∧ W_rem ≤ W_R ∧ caps_ki 0 ≤ initCaps 0 ∧
      (∀ k : Fin 5, Fits w (caps_ki k)) ∧ RAMDataFits w snap.data ∧
      KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel c0 c1 T_rem c_rem W_rem snap ∧
      c.data.regs (sFuel1 j) = fuel ∧ c.data.regs (sFuel2 j) = c0 ∧ c.data.regs (sMode j) = c1 ∧
      c.data.regs (sBank j) = stageBank w j ∧ (∀ k : Fin 5, c.data.regs (kiCapReg j k) = caps_ki k) ∧
      (∀ idx : Fin R.r, c.data.regs (fR (embStage j hr256 idx)) = snap.data.regs idx) ∧
      (∀ u < bankSz w, c.data.mem (stageBank w j + u) = snap.data.mem u)
  have hSubParentPres : ∀ (maxFuel : ℕ) {st : KindSubState R.r σ_ext} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      mkParentInv_sub maxFuel st c₁ →
      (∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      mkParentInv_sub maxFuel st c₂ := by
    rintro maxFuel ⟨⟨fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap⟩, st_e⟩ c₁ c₂
      ⟨hFM, hP1, hFLe, hC0Le, hC1Le, hTRLe, hCRLe, hWRLe, hQKiLe, hFitKi, hFit, hLoop,
       hQF, hC0, hC1, hBk, hKiR, hRg, hBm⟩ hR hM
    exact ⟨hFM, hParentPres hP1 (fun rg hS => hR rg (kiSavedAbove_mono (Nat.le_succ _) hS))
        (fun addr hMA => hM addr (isSavedMemAbove_mono (Nat.le_succ _) hMA)),
      hFLe, hC0Le, hC1Le, hTRLe, hCRLe, hWRLe, hQKiLe, hFitKi, hFit, hLoop,
      (hR _ (kiSavedAbove_sFuel1 j)).trans hQF, (hR _ (kiSavedAbove_sFuel2 j)).trans hC0,
      (hR _ (kiSavedAbove_sMode j)).trans hC1, (hR _ (kiSavedAbove_sBank j)).trans hBk,
      fun k => (hR _ (kiSavedAbove_kiCapReg j k)).trans (hKiR k),
      fun idx => (hR _ (kiSavedAbove_embStage_self j hr256 idx)).trans (hRg idx),
      fun u hu => (hM _ (kiSavedMemAbove_stageBank_self j hu)).trans (hBm u hu)⟩
  have hFinExit : ∀ (out₀ : List Bool) (snap' : RAMSnapshot R.r) (caps_ki' : KiCaps)
      (st' : σ_ext) (caps' : Fin 4 → ℕ) (c_ex : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w snap'.data → True → GlobalStateInv w c_ex → parentInv st' c_ex → True →
      (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
      (∀ k : Fin 5, c_ex.data.regs (kiCapReg j k) = caps_ki' k) →
      (∀ k : Fin 5, Fits w (caps_ki' k)) → caps_ki' 0 ≤ initCaps 0 →
      c_ex.data.regs (sBank j) = stageBank w j → c_ex.pc = hDonePC →
      (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
      stageBank w j ≤ c_ex.data.regs regAPtr →
      c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
      unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
      (∀ idx : Fin R.r, c_ex.data.regs (fR (embStage j hr256 idx)) = snap'.data.regs idx) →
      (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
      c_ex.time + caps_ki' 0 * kiGameQueryGlue w dfMax nMax + 0 + parentReserve st' ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
        (kiFold PE.simMPrim stepGame K_halt (kindTailFin (out₀, snap') caps_ki') st') := by
    intro out₀ _ _ st' caps' c_ex _ _ hGEx hPEx _ hCapsEx _ _ _ _ hpcEx ⟨hALEx, _⟩ _ hAPHiEx hUnpEx _ _ hTimeEx
    obtain ⟨hF, hIco, hDec⟩ := stage1FinExit_core j G_geom out₀ c_ex hALEx hAPHiEx hUnpEx
    dsimp only [kindTailFin]; rw [kiFold_pure]
    exact hExit (decodeOrDefault false out₀) st' caps' c_ex hGEx hPEx hCapsEx hpcEx hF hIco hDec (by omega)
  have hStepGameK := ki_stepGame_pc_cast hRawBrEq.symm hStepGame
  let mkFinEnv (tF cF wF : ℕ) (htFLe : tF ≤ R.tFin) (htFRem : tF ≤ T_R) (hcFRem : cF ≤ c_R) (hwFRem : wF ≤ W_R) :
      KiKindPhaseEnv PE (r₀ := R.r) (r_A := r_A) (w := w) (slotWords := slotWords)
        (maxTime := maxTime) (σ_ext := σ_ext) (β := β) :=
    { hLawOut := KS.hLawOut, hNE_mp := KS.hNE_mp, abortPC := abortPC, dPC := dPC, faultPC := faultPC
      unitPC := basePC + finUnitOff, routerPC := basePC + finRouterOff, cap5GuardPC := basePC + cap5GuardOff
      stageAbortPC := basePC + abortExitOff, rawBridgePC := basePC + rawBridgeOff, qUpPC := qUpPC
      exitPC := hDonePC, subNumCallers := sub.numCallers, dfMax := dfMax, phIdx := 2, nMax := nMax
      T_act := tF, T_decl := R.tFin, Q₀ := tF, Sp₀ := bankSz w, c_act := cF, w_act := wF, qKi₀ := initCaps 0
      phaseDispPCs := kindPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC
      subRets := sub.mkRetTargets basePC, extraRets := extraRets, p := p, j := j, hr₀ := hr₀, p₀ := R.finishP
      post₀ := fun _ _ => True, G_geom := G_geom, hMode := hMode, hSubRetsLen := sub.hRetLen basePC
      hPhLt := by rw [stage1AbortPhaseDispPCs_length]; omega, hPhLe6 := by rw [stage1AbortPhaseDispPCs_length]; omega
      hPhDisp := rfl, H := H, hCallerFit := by rw [stage1AbortPhaseDispPCs_length]; exact hCallerFit
      hSitesLt := KS.hSitesFin, hDf := KS.hDfFin, hT₀Bank := le_trans htFRem KS.hTRBank
      hwT₀ := lt_of_le_of_lt (Nat.mul_le_mul_left w htFRem) KS.hwTR, hTLe := htFLe
      hSlotOut := KS.hSlotOut, hFitTotOut := KS.hFitTotOut, hBufOut := KS.hBufOut
      hProgUnit := pFinU, hProgRouter := pR2, hProgCap5 := pCap5, hProgRawBr := pRawBr
      Rel_final := Rel_final, parentReserve := parentReserve, parentInv := parentInv, hParentPres := hParentPres
      localInv := fun _ => True, hLocalPres := fun _ _ _ _ _ _ _ => trivial
      K_tree := kindTailFin, postReserve := 0, stepGame := stepGame, K_final := K_halt
      hAbort := fun st' caps' c_ab hGAb hPAb hCapsAb hpcAb hTAb => hAbort st' caps' c_ab hGAb hPAb hCapsAb hpcAb (by omega)
      hStepGame := fun kq cont st' caps' bRem pCtx c_up' K_after hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGameK kq cont st' caps' bRem (.inFin tF cF wF pCtx) c_up' K_after trivial hLen hGU hPU
          ⟨htFLe, htFRem, hcFRem, hwFRem, hPauU⟩ hCU hpcU hOPU hOLU hUnpU hTU hCont
      hExit := hFinExit }
  -- Child normal-halt handler (independent of `maxFuel`)
  have hHaltAll : ∀ (maxFuel : ℕ),
      KiExitHyp (ansOut := ansOut) (clsP := clsP) w maxTime (basePC + childHaltOff) j.val p Rel_final
        mkParentReserve_sub (mkParentInv_sub maxFuel)
        (fun b st => kiFold PE.simMPrim stepGame K_halt
          (kiFilterTree nMax false (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
            R.finishP R.tFin st.1.2.2.2.2.2.2.2 [b]) st.1.2.2.2.2.2.2.1 kindTailFin) st.2) := by
    intro maxFuel b ⟨⟨fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap₁⟩, st_e⟩ caps c_done
      hGDone ⟨_, hPDone, _, _, _, hTRLe, hCRLe, hWRLe, hQKiLe, hFitKi, hFits₁, hLoop₁,
       _, _, _, hBank₁, hKi₁, hRegs₁, hMem₁⟩ hCapsDone hpcDone _ hIcoDone hDecDone hTimeDone
    dsimp only [mkParentReserve_sub] at hTimeDone ⊢
    obtain ⟨c_fu, hsEL, hGFu, hpcFu, hMemInFu, hMemOutFu, htFu, hFrFu⟩ :=
      extractLoadBool_exec (spec_out := spec_out) (maxTime := maxTime) j G_geom pChildH snap₁ b
        c_done hpcDone hGDone hIcoDone hDecDone hMem₁ (by unfold kindRemBudget at hTimeDone; omega)
    obtain ⟨tF, cF, wF, htFLe, htFRem, hcFRem, hwFRem, hFH, hCF, hCntF, hWF⟩ :=
      match fuel, hLoop₁ with | 0, h => h b | _ + 1, h => h.1 b
    have hFHBank := ramPhaseHaltsStepAt_mono_sp_kind KS.hSRBank (fun s hs x hx => lt_of_lt_of_le (hs x hx) KS.hSRBank) hFH
    have hCMulLe : cF * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) ≤
        c_rem * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) := Nat.mul_le_mul_right _ hcFRem
    rw [hsEL]
    exact kiKindPhase_exec (mkFinEnv tF cF wF htFLe (le_trans htFRem hTRLe) (le_trans hcFRem hCRLe) (le_trans hwFRem hWRLe))
      KS.hnMax20 hFits₁ hFHBank hCF hCntF hWF hQKiLe hFitKi hGFu
      (hParentPres hPDone (fun rg hS => hFrFu rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
          (ki_savedAbove_ne_sys hS (by decide) (by decide)) (ki_savedAbove_ne_sBit hS))
        (fun addr hM => hMemOutFu addr (isSavedMemAbove_succ_not_stageBank j hM)))
      trivial
      (fun cls => (hFrFu (capReg cls) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val))).trans (hCapsDone cls))
      (fun k => (hFrFu (kiCapReg j k) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val))).trans (hKi₁ k))
      ((hFrFu (sBank j) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val))).trans hBank₁)
      (by omega)
      (fun idx => by
        have := idx.isLt
        exact (hFrFu (fR (embStage j hr256 idx)) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val))).trans (hRegs₁ idx))
      hMemInFu
      (by dsimp only [mkFinEnv]; unfold kindRemBudget at hTimeDone; unfold kiPhaseOwnBudget; clear * - hTimeDone htFu htFRem hwFRem hCMulLe; omega)
  -- Shared post-handle exit (used in BOTH `hStepByFuel` AND `execResume | inHandle`)
  have hPostHandleExit : ∀ (maxFuel' fuel' c0' c1' T_rem c_rem W_rem tH cH wH : ℕ)
      (gq_in : (BhGA S ℓ).Domain)
      (subCont : (BhGA S ℓ).Range gq_in → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
      (subBRem : ℕ) (subCtx : sub.PausedCtx),
      fuel' ≤ maxFuel' → fuel' ≤ qTot → c0' ≤ cnt0 → c1' ≤ cnt1 →
      T_rem ≤ T_R → c_rem ≤ c_R → W_rem ≤ W_R →
      KiStepGameHyp (ansOut := ansOut) (clsP := clsP) w slotWords maxTime (basePC + handleEntryOff)
        (basePC + sub.qRetOff) (bhAnsBudgetTight S ℓ) nIO (fun _ => True) j.val p Rel_final
        mkParentReserve_sub (mkParentInv_sub maxFuel') sub.pausedInv
        (kindSubStepGame PE w nIO nMax R stepGame K_halt) →
      ∀ (outBits : List Bool) (snap' : RAMSnapshot R.r) (caps_ki' : KiCaps) (st' : σ_ext) (caps' : Fin 4 → ℕ)
        (c_ex : RAMCfg (linkRegs rChain r_A)),
        RAMDataFits w snap'.data →
        (outBits ≠ [] → (∃ ans, BitCodec.encode (⟨gq_in, ans⟩ : Σ q', (BhGA S ℓ).Range q') = BitCodec.encode gq_in ++ outBits) ∧
          outBits.length ≤ bhAnsBudgetTight S ℓ gq_in ∧ BhAnsWordWFSat w S ℓ gq_in ((bhGame S ℓ).decR gq_in outBits) ∧
          KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel' c0' c1' (T_rem - tH) (c_rem - cH) (W_rem - wH) snap') →
        GlobalStateInv w c_ex → parentInv st' c_ex →
        (sub.pausedInv gq_in subCont subBRem subCtx c_ex ∧
          c_ex.data.regs (sFuel1 j) = fuel' ∧ c_ex.data.regs (sFuel2 j) = c0' ∧ c_ex.data.regs (sMode j) = c1') →
        (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
        (∀ k : Fin 5, c_ex.data.regs (kiCapReg j k) = caps_ki' k) →
        (∀ k : Fin 5, Fits w (caps_ki' k)) → caps_ki' 0 ≤ initCaps 0 →
        c_ex.data.regs (sBank j) = stageBank w j → c_ex.pc = basePC + postHandleOff →
        (c_ex.data.regs regALen = outBits.length ∧ Fits w outBits.length) →
        stageBank w j ≤ c_ex.data.regs regAPtr →
        c_ex.data.regs regAPtr + wordsFor w outBits.length ≤ stageBank w j + bankSz w →
        unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) outBits.length = outBits →
        (∀ idx : Fin R.r, c_ex.data.regs (fR (embStage j hr256 idx)) = snap'.data.regs idx) →
        (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
        c_ex.time + caps_ki' 0 * kiGameQueryGlue w dfMax nMax +
          (5 + subBRem + kindRemBudget w sub.numCallers dfMax nIO fuel' (T_rem - tH) (c_rem - cH) (W_rem - wH)) +
          parentReserve st' ≤ maxTime →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_ex))
          (kiFold PE.simMPrim stepGame K_halt
            (kindTailAfterHandle w nIO nMax R fuel' c0' c1' gq_in subCont (outBits, snap') caps_ki') st') := by
    intro maxFuel' fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx
      hFuel'Le hFLe hC0'Le hC1'Le hTRLe hCRLe hWRLe hStepNext
      outBits snap' caps_ki' st' caps' c_ex hFits' hPost' hGEx hPEx hLEx hCapsEx hKiEx
      hFitKi' hQKi' hBkEx hpcEx hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemEx hTimeEx
    rcases hLEx with ⟨hSubPauEx, hQFEx, hC0Ex, hC1Ex⟩
    dsimp only [kindTailAfterHandle]
    by_cases hNil : outBits = []
    · simp only [hNil, ↓reduceIte, kiFold_pure]
      have hsBr := AutoFlatlinkStep.dnq_branch_eq_true (w := w) (maxTime := maxTime) c_ex
        (by rw [hpcEx]; exact pPostH 0 (by simp)) (by rw [hALEx.1, hNil, List.length_nil, hGEx.hZero]) (by omega)
      rw [hsBr.ramExec_eq]
      exact hAbort st' caps' _ ⟨hGEx.hZero, hGEx.hOne, hGEx.hW, hGEx.hMemFits, hGEx.hTouched, hGEx.hCapsFit⟩
        (hParentPres hPEx (fun _ _ => rfl) (fun _ _ => rfl)) hCapsEx rfl (by dsimp; omega)
    · simp only [hNil, ↓reduceIte]
      obtain ⟨⟨ansIn, hPairEncIn⟩, hOutLen, _, hLoop'⟩ := hPost' hNil
      have hPairEncIn' : BitCodec.encode (⟨gq_in, (bhGame S ℓ).decR gq_in outBits⟩ : Σ q', (BhGA S ℓ).Range q') =
          BitCodec.encode gq_in ++ outBits := by rw [bhGame_decR_of_pair_encode hPairEncIn]; exact hPairEncIn
      have hSh : ShortAnsAt (BhGA S ℓ) (bhAnsBudgetTight S ℓ) gq_in ((bhGame S ℓ).decR gq_in outBits) :=
        shortAnsAt_of_pair_encode_append (ansG := bhAnsBudgetTight S ℓ) hOutLen hPairEncIn'
      have hsBr := AutoFlatlinkStep.dnq_branch_eq_false (w := w) (maxTime := maxTime) c_ex
        (by rw [hpcEx]; exact pPostH 0 (by simp))
        (by rw [hALEx.1, hGEx.hZero]; exact fun h0 => hNil (List.eq_nil_of_length_eq_zero h0)) (by omega)
      have hsJmp := AutoFlatlinkStep.dnq_jump (w := w) (maxTime := maxTime)
        ⟨c_ex.pc + 1, c_ex.data, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
        (by dsimp; rw [hpcEx]; exact pPostH 1 (by simp)) (by dsimp; omega)
      rw [(hsBr.trans hsJmp).ramExec_eq, kiFold_kindLoop_eq PE w nIO nMax R stepGame K_halt
        (subCont ((bhGame S ℓ).decR gq_in outBits)) fuel' c0' c1' (T_rem - tH) (c_rem - cH) (W_rem - wH) caps_ki' snap' st']
      exact sub.execResume hMode H_sub hCallerFitSub pSub Rel_final
        mkParentReserve_sub (mkParentInv_sub maxFuel') (hSubParentPres maxFuel')
        (kindSubStepGame PE w nIO nMax R stepGame K_halt) _ hStepNext (hHaltAll maxFuel')
        gq_in subCont subBRem subCtx ⟨(bhGame S ℓ).decR gq_in outBits, hSh⟩ outBits
        ((fuel', c0', c1', T_rem - tH, c_rem - cH, W_rem - wH, caps_ki', snap'), st') caps' _
        hPairEncIn' hOutLen
        ⟨hGEx.hZero, hGEx.hOne, hGEx.hW, hGEx.hMemFits, hGEx.hTouched, hGEx.hCapsFit⟩
        ⟨hFuel'Le, hParentPres hPEx (fun _ _ => rfl) (fun _ _ => rfl), hFLe, hC0'Le, hC1'Le,
          by omega, by omega, by omega, hQKi', hFitKi', hFits', hLoop',
          hQFEx, hC0Ex, hC1Ex, hBkEx, hKiEx, hRegsEx, hMemEx⟩
        (sub.pausedInv_ext hSubPauEx (fun _ _ => rfl) (fun _ _ => rfl))
        hCapsEx rfl hALEx.1 hUnpEx (by unfold stageBank at hAPLoEx; exact hAPLoEx)
        (Or.inl (le_trans hAPHiEx hBankEnd12)) (by dsimp [mkParentReserve_sub]; omega)
  let mkHandleEnv (maxFuel' fuel' c0' c1' T_rem c_rem W_rem tH cH wH : ℕ)
      (gq_in : (BhGA S ℓ).Domain)
      (subCont : (BhGA S ℓ).Range gq_in → OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
      (subBRem : ℕ) (subCtx : sub.PausedCtx)
      (hFuel'Le : fuel' ≤ maxFuel') (hFLt : fuel' < qTot) (hC0'Le : c0' ≤ cnt0) (hC1'Le : c1' ≤ cnt1)
      (hTRLe : T_rem ≤ T_R) (hCRLe : c_rem ≤ c_R) (hWRLe : W_rem ≤ W_R)
      (htHLe : tH ≤ stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq_in)
      (htHRem : tH ≤ T_rem) (hcHRem : cH ≤ c_rem) (hwHRem : wH ≤ W_rem)
      (hGQLen : (BitCodec.encode gq_in).length ≤ nIO)
      (hStepNext : KiStepGameHyp (ansOut := ansOut) (clsP := clsP) w slotWords maxTime (basePC + handleEntryOff)
        (basePC + sub.qRetOff) (bhAnsBudgetTight S ℓ) nIO (fun _ => True) j.val p Rel_final
        mkParentReserve_sub (mkParentInv_sub maxFuel') sub.pausedInv
        (kindSubStepGame PE w nIO nMax R stepGame K_halt)) :
      KiKindPhaseEnv PE (r₀ := R.r) (r_A := r_A) (w := w) (slotWords := slotWords)
        (maxTime := maxTime) (σ_ext := σ_ext) (β := β) :=
    { hLawOut := KS.hLawOut, hNE_mp := KS.hNE_mp, abortPC := abortPC, dPC := dPC, faultPC := faultPC
      unitPC := basePC + handleUnitOff, routerPC := basePC + handleRouterOff, cap5GuardPC := basePC + cap5GuardOff
      stageAbortPC := basePC + abortExitOff, rawBridgePC := basePC + rawBridgeOff, qUpPC := qUpPC
      exitPC := basePC + postHandleOff, subNumCallers := sub.numCallers, dfMax := dfMax, phIdx := 1, nMax := nMax
      T_act := tH, T_decl := stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq_in, Q₀ := tH, Sp₀ := bankSz w
      c_act := cH, w_act := wH, qKi₀ := initCaps 0
      phaseDispPCs := kindPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC
      subRets := sub.mkRetTargets basePC, extraRets := extraRets, p := p, j := j, hr₀ := hr₀, p₀ := R.handleP
      post₀ := fun outBits snap' => outBits ≠ [] →
        (∃ ans, BitCodec.encode (⟨gq_in, ans⟩ : Σ q', (BhGA S ℓ).Range q') = BitCodec.encode gq_in ++ outBits) ∧
        outBits.length ≤ bhAnsBudgetTight S ℓ gq_in ∧ BhAnsWordWFSat w S ℓ gq_in ((bhGame S ℓ).decR gq_in outBits) ∧
        KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel' c0' c1' (T_rem - tH) (c_rem - cH) (W_rem - wH) snap'
      G_geom := G_geom, hMode := hMode, hSubRetsLen := sub.hRetLen basePC
      hPhLt := by rw [stage1AbortPhaseDispPCs_length]; omega, hPhLe6 := by rw [stage1AbortPhaseDispPCs_length]; omega
      hPhDisp := rfl, H := H, hCallerFit := by rw [stage1AbortPhaseDispPCs_length]; exact hCallerFit
      hSitesLt := KS.hSitesHandle, hDf := KS.hDfHandle, hT₀Bank := le_trans htHRem (le_trans hTRLe KS.hTRBank)
      hwT₀ := lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans htHRem hTRLe)) KS.hwTR, hTLe := htHLe
      hSlotOut := KS.hSlotOut, hFitTotOut := KS.hFitTotOut, hBufOut := KS.hBufOut
      hProgUnit := pHandleU, hProgRouter := pR1, hProgCap5 := pCap5, hProgRawBr := pRawBr
      Rel_final := Rel_final, parentReserve := parentReserve, parentInv := parentInv, hParentPres := hParentPres
      localInv := fun c' => sub.pausedInv gq_in subCont subBRem subCtx c' ∧
        c'.data.regs (sFuel1 j) = fuel' ∧ c'.data.regs (sFuel2 j) = c0' ∧ c'.data.regs (sMode j) = c1'
      hLocalPres := fun ⟨hSP, hQF, hC0, hC1⟩ hR hM hF1 hF2 hMd _ =>
        ⟨sub.pausedInv_ext hSP hR hM, hF1.trans hQF, hF2.trans hC0, hMd.trans hC1⟩
      K_tree := kindTailAfterHandle w nIO nMax R fuel' c0' c1' gq_in subCont
      postReserve := 5 + subBRem + kindRemBudget w sub.numCallers dfMax nIO fuel' (T_rem - tH) (c_rem - cH) (W_rem - wH)
      stepGame := stepGame, K_final := K_halt
      hAbort := fun st' caps' c_ab hGAb hPAb hCapsAb hpcAb hTAb => hAbort st' caps' c_ab hGAb hPAb hCapsAb hpcAb (by omega)
      hStepGame := fun kq' cont' st' caps' bRem' pCtx' c_up' K_after hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGameK kq' cont' st' caps' bRem'
          (.inHandle fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx pCtx')
          c_up' K_after trivial hLen hGU hPU
          ⟨hFLt, hC0'Le, hC1'Le, hTRLe, hCRLe, hWRLe, htHLe, htHRem, hcHRem, hwHRem, hGQLen, hPauU⟩
          hCU hpcU hOPU hOLU hUnpU hTU hCont
      hExit := hPostHandleExit maxFuel' fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx
        hFuel'Le (by omega) hC0'Le hC1'Le hTRLe hCRLe hWRLe hStepNext }
  -- Child game-query handler by induction on `maxFuel`
  have hStepByFuel : ∀ maxFuel : ℕ,
      KiStepGameHyp (ansOut := ansOut) (clsP := clsP) w slotWords maxTime (basePC + handleEntryOff)
        (basePC + sub.qRetOff) (bhAnsBudgetTight S ℓ) nIO (fun _ => True) j.val p Rel_final
        mkParentReserve_sub (mkParentInv_sub maxFuel) sub.pausedInv
        (kindSubStepGame PE w nIO nMax R stepGame K_halt) := by
    have hFuel0 : ∀ {st_e : σ_ext} {caps : Fin 4 → ℕ} {c_up : RAMCfg (linkRegs rChain r_A)},
        GlobalStateInv w c_up → parentInv st_e c_up →
        (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) →
        c_up.pc = basePC + handleEntryOff → c_up.data.regs (sFuel1 j) = 0 →
        c_up.time + 22 + parentReserve st_e ≤ maxTime →
        CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
          (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_up))
          (K_halt false st_e) := by
      intro st_e caps c_up hGUp hPUp hCapsUp hpcUp hQFUp hT
      obtain ⟨c_ab, hsAb, hGAb, hpcAb, hDataAb, htAb⟩ :=
        stage1HandleEntry_fuel0_exec (spec := spec_out) (maxTime := maxTime) j pHandleE c_up hpcUp hGUp hQFUp (by omega)
      rw [hsAb]
      exact hAbort st_e caps c_ab hGAb (hParentPres hPUp (fun _ _ => by rw [hDataAb]) (fun _ _ => by rw [hDataAb]))
        (fun cls => by rw [hDataAb]; exact hCapsUp cls) hpcAb (by omega)
    intro maxFuel
    induction maxFuel with
    | zero =>
        intro gq subCont ⟨⟨fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap⟩, st_e⟩ caps
          subBRem subCtx c_up K_sub _ _ hGUp ⟨hF0, hPUp, _, _, _, _, _, _, _, _, _, _, hQFUp, _, _, _, _, _, _⟩
          _ hCapsUp hpcUp _ _ _ hTimeUp _
        obtain rfl : fuel = 0 := by omega
        dsimp only [mkParentReserve_sub, kindSubStepGame] at hTimeUp ⊢
        exact hFuel0 hGUp hPUp hCapsUp hpcUp hQFUp (by unfold kindRemBudget at hTimeUp; omega)
    | succ maxFuel' ih =>
        intro gq subCont ⟨⟨fuel, c0, c1, T_rem, c_rem, W_rem, caps_ki, snap⟩, st_e⟩ caps
          subBRem subCtx c_up K_sub _ hGQLen hGUp
          ⟨hFMax, hPUp, hFLe, hC0Le, hC1Le, hTRLe, hCRLe, hWRLe, hQKiLe, hFitKi, hFitsS, hLoop,
           hQFUp, hC0Up, hC1Up, hBkUp, hKiUp, hRegsUp, hMemUp⟩
          hSubPau hCapsUp hpcUp hOPUp hOLUp hUnpUp hTimeUp _
        dsimp only [mkParentReserve_sub] at hTimeUp
        cases fuel with
        | zero =>
            dsimp only [kindSubStepGame]
            exact hFuel0 hGUp hPUp hCapsUp hpcUp hQFUp (by unfold kindRemBudget at hTimeUp; omega)
        | succ fuel' =>
            have hHE := stage1HandleEntry_succ_exec (spec := spec_out) (maxTime := maxTime) (fuel' := fuel')
              (c0 := c0) (c1 := c1) j G_geom pHandleE (decide (bhQueryKind gq = 1)) (BitCodec.encode gq)
              c_up hpcUp hGUp hQFUp hC0Up hC1Up
              (by have h := KS.hQFit; unfold Fits at h ⊢; omega)
              (by have h := KS.hC0Fit; unfold Fits at h ⊢; omega)
              (by have h := KS.hC1Fit; unfold Fits at h ⊢; omega)
              hOPUp hOLUp hUnpUp (by rw [decide_eq_true_iff]; exact bhQueryKind_mask_iff hw12 gq hUnpUp)
              (by have h := KS.hFitIn; unfold Fits at h ⊢; omega) (le_trans (wordsFor_mono w hGQLen) KS.hSlotIn)
              (by have hF1 : nIO + 21 * w + 160 ≤ (fuel' + 1) * (nIO + 21 * w + 160) := by rw [Nat.add_mul, Nat.one_mul]; omega
                  unfold kindRemBudget at hTimeUp; clear * - hTimeUp hGQLen hF1; omega)
            dsimp only [kindSubStepGame]; simp only [hGQLen, ↓reduceIte]
            by_cases hCntZ : (if bhQueryKind gq = 1 then c1 else c0) = 0
            · have hOkF : (if decide (bhQueryKind gq = 1) then decide (0 < c1) else decide (0 < c0)) = false := by
                by_cases hk : bhQueryKind gq = 1 <;> simp [hk] at hCntZ ⊢ <;> omega
              simp only [hOkF, Bool.false_eq_true, ↓reduceIte] at hHE
              obtain ⟨c_ab, hsAb, hGAb, hpcAb, hMemAb, htAb, hAboveAb, hCapsAb⟩ := hHE
              simp only [hCntZ, ↓reduceIte]; rw [hsAb]
              exact hAbort st_e caps c_ab hGAb (hParentPres hPUp hAboveAb (fun _ _ => by rw [hMemAb]))
                (fun cls => (hCapsAb cls).trans (hCapsUp cls)) hpcAb (by unfold kindRemBudget at hTimeUp; omega)
            · have hOkT : (if decide (bhQueryKind gq = 1) then decide (0 < c1) else decide (0 < c0)) = true := by
                by_cases hk : bhQueryKind gq = 1 <;> simp [hk] at hCntZ ⊢ <;> omega
              simp only [hOkT, ↓reduceIte] at hHE
              obtain ⟨c_hl, hsHL, hGHL, hpcHL, hQFHL, hC0HL, hC1HL, htHL, hMemInHL, hMemOutHL,
                hAboveHL, hBelowHL, hCapsHL, hFRHL⟩ := hHE
              simp only [hCntZ, ↓reduceIte]
              have hPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0 := by
                by_cases hk : bhQueryKind gq = 1 <;> simp [hk] at hCntZ ⊢ <;> omega
              obtain ⟨tH, cH, wH, htHLe, htHRem, hcHRem, hwHRem, hHH, hCH, hCntH, hWH⟩ := hLoop.2 gq hGQLen hPos
              let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
              let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
              have hC0'Le : c0' ≤ cnt0 := by dsimp [c0']; split_ifs <;> omega
              have hC1'Le : c1' ≤ cnt1 := by dsimp [c1']; split_ifs <;> omega
              have hHBank := ramPhaseHaltsStepAt_mono_sp_kind KS.hSRBank (fun s hs x hx => lt_of_lt_of_le (hs x hx) KS.hSRBank) hHH
              have hTSplit : 2 * tH + 2 * (T_rem - tH) = 2 * T_rem := by omega
              have hWSplit : 34 * wH + 34 * (W_rem - wH) = 34 * W_rem := by omega
              have hCSplit : cH * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) +
                  (c_rem - cH) * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) =
                  c_rem * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) := by rw [← Nat.add_mul, Nat.add_sub_cancel' hcHRem]
              have hFuelSplit : (fuel' + 1) * (nIO + 21 * w + 160) = fuel' * (nIO + 21 * w + 160) + (nIO + 21 * w + 160) := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [hsHL]
              refine kiKindPhase_exec
                (mkHandleEnv maxFuel' fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq subCont subBRem subCtx
                  (by omega) (by omega) hC0'Le hC1'Le hTRLe hCRLe hWRLe htHLe htHRem hcHRem hwHRem hGQLen ih)
                KS.hnMax20 hFitsS hHBank hCH hCntH hWH hQKiLe hFitKi hGHL
                (hParentPres hPUp hAboveHL (fun addr hM => hMemOutHL addr (isSavedMemAbove_succ_not_stageBank j hM)))
                ⟨sub.pausedInv_ext hSubPau hBelowHL (fun addr hM => hMemOutHL addr (isSavedMemBelow_not_stageBank j le_rfl hM)),
                  hQFHL, by rw [hC0HL]; by_cases hk : bhQueryKind gq = 1 <;> simp [c0', hk],
                  by rw [hC1HL]; by_cases hk : bhQueryKind gq = 1 <;> simp [c1', hk]⟩
                (fun cls => (hCapsHL cls).trans (hCapsUp cls))
                (fun k => (hFRHL ⟨128 + 256 * j.val + 200 + k.val, by unfold rChain; omega⟩
                    (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val))).trans (hKiUp k))
                ((hFRHL ⟨16 + 12 * j.val + 8, by unfold rChain; omega⟩
                    (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val))).trans hBkUp)
                (by dsimp only [mkHandleEnv]; omega)
                (fun idx => by
                  have := idx.isLt
                  exact (hFRHL (embStage j hr256 idx)
                    (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val))).trans (hRegsUp idx))
                (memStart_writeWords_stageBank j _ hMemInHL hMemUp)
                (by dsimp only [mkHandleEnv] at ⊢; unfold kindRemBudget at hTimeUp ⊢; unfold kiPhaseOwnBudget
                    clear * - hTimeUp htHL hGQLen hTSplit hWSplit hCSplit hFuelSplit; omega)
  have hAfterInit : ∀ (tI cI wI : ℕ) (aBits : List Bool) (snap₀ : RAMSnapshot R.r) (caps_ki₀ : KiCaps)
      (st₁ : σ_ext) (caps : Fin 4 → ℕ) (c_pa : RAMCfg (linkRegs rChain r_A)),
      RAMDataFits w snap₀.data →
      KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R qTot cnt0 cnt1 (T_R - tI) (c_R - cI) (W_R - wI) snap₀ →
      GlobalStateInv w c_pa → parentInv st₁ c_pa →
      (InitBelow w initP0 j.val c_pa ∧ c_pa.data.regs (sFuel1 j) = qTot ∧
        c_pa.data.regs (sFuel2 j) = cnt0 ∧ c_pa.data.regs (sMode j) = cnt1) →
      (∀ cls : Fin 4, c_pa.data.regs (capReg cls) = caps cls) →
      (∀ k : Fin 5, c_pa.data.regs (kiCapReg j k) = caps_ki₀ k) →
      (∀ k : Fin 5, Fits w (caps_ki₀ k)) → caps_ki₀ 0 ≤ initCaps 0 →
      c_pa.data.regs (sBank j) = stageBank w j → c_pa.pc = basePC + passAOff →
      (∀ idx : Fin R.r, c_pa.data.regs (fR (embStage j hr256 idx)) = snap₀.data.regs idx) →
      (∀ u < bankSz w, c_pa.data.mem (stageBank w j + u) = snap₀.data.mem u) →
      c_pa.time + caps_ki₀ 0 * kiGameQueryGlue w dfMax nMax +
        (1 + sub.timeBudget + kindRemBudget w sub.numCallers dfMax nIO qTot (T_R - tI) (c_R - cI) (W_R - wI)) +
        parentReserve st₁ ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
        (simulateQ (restrictAnsAt (spec := spec_out) ansOut) (ramExec (spec := spec_out) w p maxTime c_pa))
        (kiFold PE.simMPrim stepGame K_halt
          (kindTailAfterInit w nIO nMax R qTot cnt0 cnt1 (sub.comp ()) (aBits, snap₀) caps_ki₀) st₁) := by
    intro tI cI wI aBits snap₀ caps_ki₀ st₁ caps c_pa hFits₀ hLoop₀ hGPa hPPa ⟨hInitPa, hQFPa, hC0Pa, hC1Pa⟩
      hCapsPa hKiPa hFitKi₀ hQKi₀ hBankPa hpcPa hRegsPa hMemPa hTimePa
    have hsJmp := AutoFlatlinkStep.dnq_jump (w := w) (maxTime := maxTime) c_pa (by rw [hpcPa]; exact pPassA 0 (by simp)) (by omega)
    dsimp only [kindTailAfterInit]
    rw [hsJmp.ramExec_eq, kiFold_kindLoop_eq PE w nIO nMax R stepGame K_halt (sub.comp ()) qTot cnt0 cnt1
      (T_R - tI) (c_R - cI) (W_R - wI) caps_ki₀ snap₀ st₁]
    exact sub.execStart hMode H_sub hCallerFitSub pSub Rel_final
      mkParentReserve_sub (mkParentInv_sub qTot) (hSubParentPres qTot)
      (kindSubStepGame PE w nIO nMax R stepGame K_halt) _ (hStepByFuel qTot) (hHaltAll qTot)
      () ((qTot, cnt0, cnt1, T_R - tI, c_R - cI, W_R - wI, caps_ki₀, snap₀), st₁) caps _
      ⟨hGPa.hZero, hGPa.hOne, hGPa.hW, hGPa.hMemFits, hGPa.hTouched, hGPa.hCapsFit⟩
      hInitPa ⟨le_rfl, hParentPres hPPa (fun _ _ => rfl) (fun _ _ => rfl), le_rfl, le_rfl, le_rfl,
        Nat.sub_le _ _, Nat.sub_le _ _, Nat.sub_le _ _, hQKi₀, hFitKi₀, hFits₀, hLoop₀,
        hQFPa, hC0Pa, hC1Pa, hBankPa, hKiPa, hRegsPa, hMemPa⟩
      hCapsPa rfl (by rw [KS.hSubAInLen]; simp [unpackWords, BitCodec.encode]) (by dsimp [mkParentReserve_sub]; omega)
  let mkInitEnv (tI cI wI : ℕ) (htILe : tI ≤ R.tInit) (htIRem : tI ≤ T_R) (hcIRem : cI ≤ c_R) (hwIRem : wI ≤ W_R) :
      KiKindPhaseEnv PE (r₀ := R.r) (r_A := r_A) (w := w) (slotWords := slotWords)
        (maxTime := maxTime) (σ_ext := σ_ext) (β := β) :=
    { hLawOut := KS.hLawOut, hNE_mp := KS.hNE_mp, abortPC := abortPC, dPC := dPC, faultPC := faultPC
      unitPC := basePC + initUnitOff, routerPC := basePC + initRouterOff, cap5GuardPC := basePC + cap5GuardOff
      stageAbortPC := basePC + abortExitOff, rawBridgePC := basePC + rawBridgeOff, qUpPC := qUpPC
      exitPC := basePC + passAOff, subNumCallers := sub.numCallers, dfMax := dfMax, phIdx := 0, nMax := nMax
      T_act := tI, T_decl := R.tInit, Q₀ := tI, Sp₀ := bankSz w, c_act := cI, w_act := wI, qKi₀ := initCaps 0
      phaseDispPCs := kindPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC
      subRets := sub.mkRetTargets basePC, extraRets := extraRets, p := p, j := j, hr₀ := hr₀, p₀ := R.initP
      post₀ := fun _ snap₀ => KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R qTot cnt0 cnt1 (T_R - tI) (c_R - cI) (W_R - wI) snap₀
      G_geom := G_geom, hMode := hMode, hSubRetsLen := sub.hRetLen basePC
      hPhLt := by rw [stage1AbortPhaseDispPCs_length]; omega, hPhLe6 := by rw [stage1AbortPhaseDispPCs_length]; omega
      hPhDisp := rfl, H := H, hCallerFit := by rw [stage1AbortPhaseDispPCs_length]; exact hCallerFit
      hSitesLt := KS.hSitesInit, hDf := KS.hDfInit, hT₀Bank := le_trans htIRem KS.hTRBank
      hwT₀ := lt_of_le_of_lt (Nat.mul_le_mul_left w htIRem) KS.hwTR, hTLe := htILe
      hSlotOut := KS.hSlotOut, hFitTotOut := KS.hFitTotOut, hBufOut := KS.hBufOut
      hProgUnit := pInitU, hProgRouter := pR0, hProgCap5 := pCap5, hProgRawBr := pRawBr
      Rel_final := Rel_final, parentReserve := parentReserve, parentInv := parentInv, hParentPres := hParentPres
      localInv := fun c' => InitBelow w initP0 j.val c' ∧ c'.data.regs (sFuel1 j) = qTot ∧
        c'.data.regs (sFuel2 j) = cnt0 ∧ c'.data.regs (sMode j) = cnt1
      hLocalPres := stage1InitLocalPres j KS.hInitP0Pres
      K_tree := kindTailAfterInit w nIO nMax R qTot cnt0 cnt1 (sub.comp ())
      postReserve := 1 + sub.timeBudget + kindRemBudget w sub.numCallers dfMax nIO qTot (T_R - tI) (c_R - cI) (W_R - wI)
      stepGame := stepGame, K_final := K_halt
      hAbort := fun st' caps' c_ab hGAb hPAb hCapsAb hpcAb hTAb => hAbort st' caps' c_ab hGAb hPAb hCapsAb hpcAb (by omega)
      hStepGame := fun kq' cont' st' caps' bRem' pCtx' c_up K_after hLen hGU hPU hPauU hCU hpcU hOPU hOLU hUnpU hTU hCont =>
        hStepGameK kq' cont' st' caps' bRem' (.inInit tI cI wI pCtx') c_up K_after trivial hLen hGU hPU
          ⟨htILe, htIRem, hcIRem, hwIRem, hPauU⟩ hCU hpcU hOPU hOLU hUnpU hTU hCont
      hExit := fun aBits snap₀ caps_ki₀ st₁ caps' c_pa hF0 hLoop₀ hGPa hPPa hLPa hCPa hKiPa hFitKi₀ hQKi₀ hBkPa hpcPa _ _ _ _ hRegsPa hMemPa hTimePa =>
        hAfterInit tI cI wI aBits snap₀ caps_ki₀ st₁ caps' c_pa hF0 hLoop₀ hGPa hPPa hLPa hCPa hKiPa hFitKi₀ hQKi₀ hBkPa hpcPa hRegsPa hMemPa hTimePa }
  refine ⟨fun _ st₀ caps c_in hGIn hInitBelow hPIn hCapsIn hpcIn _ hTimeIn => ?_,
          fun kq cont bRem ctx ans ansBits st₀ caps cRet hPairEnc hAnsBitsLe hGRet hPRet hPaused
            hCapsRet hpcRet hALRet hUnpRet _ hAnsLoc hTimeRet => ?_⟩
  · have hBankFit : Fits w (stageBank w j) := by
      unfold Fits stageBank
      have : (4 + j.val) * bankSz w < 16 * bankSz w := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos (w - 4))
      omega
    obtain ⟨c4, hs4, hG4, hpc4, hMem4, _, ht4, hQF4, hC04, hC14, hBk4, hFr4⟩ :=
      setCtrl4_exec (spec := spec_out) (maxTime := maxTime) j pSetCtrl c_in hpcIn hGIn
        KS.hQFit KS.hC0Fit KS.hC1Fit hBankFit (by omega)
    obtain ⟨c_ki, hsKI, hGKI, hpcKI, hKiInit, hMemKI, _, htKI, hFrKI⟩ :=
      kiCap5InitCode_exec (spec := spec_out) (maxTime := maxTime) j initCaps KS.hFitCaps pCap5Init c4 hpc4 hG4 (by omega)
    have hSB : stageInStepBound w (.constBits []) = 4 := by simp [stageInStepBound, packBits_nil]
    obtain ⟨c_si, hsSI, hGSi, hpcSi, htSi, hAboveSi, hMemAboveSi, hLocSi, hCapsSi, hBkSi, hFRSi, hMemBankSi⟩ :=
      stage1EntryStageIn_exec (spec := spec_out) (maxTime := maxTime) j G_geom KS.hInitP0Pres
        (by convert pStgIn using 1) c_in c_ki (by omega) hGKI hInitBelow (by rw [hMemKI, hMem4])
        ((hFrKI (sFuel1 j) (fun k => reg_ne_of_val (by kik_val))).trans hQF4)
        ((hFrKI (sFuel2 j) (fun k => reg_ne_of_val (by kik_val))).trans hC04)
        ((hFrKI (sMode j) (fun k => reg_ne_of_val (by kik_val))).trans hC14)
        ((hFrKI (sBank j) (fun k => reg_ne_of_val (by kik_val))).trans hBk4)
        (fun rg hS => (hFrKI rg (fun k => kiSavedAbove_succ_ne_kiCapReg j k hS)).trans
          (hFr4 rg (ki_savedAbove_ne_sFuel1 hS) (ki_savedAbove_ne_sFuel2 hS) (ki_savedAbove_ne_sMode hS) (ki_savedAbove_ne_sBank hS)))
        (fun rg hB => (hFrKI rg (fun k => isSavedBelow_ne_kiCapReg j k hB)).trans
          (hFr4 rg (ki_savedBelow_ne_sFuel1 hB) (ki_savedBelow_ne_sFuel2 hB) (ki_savedBelow_ne_sMode hB) (ki_savedBelow_ne_sBank hB)))
        (fun cls => (hFrKI (capReg cls) (fun _ => capReg_ne_fR cls _)).trans
          (hFr4 (capReg cls) (capReg_ne_fR cls _) (capReg_ne_fR cls _) (capReg_ne_fR cls _) (capReg_ne_fR cls _)))
        (by rw [hSB]; omega)
    obtain ⟨tI, cI, wI, htILe, htIRem, hcIRem, hwIRem, hHI, hCI, hCntI, hWI⟩ := KS.hChain
    have hEncU : BitCodec.encode () = [] := rfl
    rw [hEncU] at hHI hCI hCntI hWI
    have hHIBank := ramPhaseHaltsStepAt_mono_sp_kind KS.hSRBank (fun s hs x hx => lt_of_lt_of_le (hs x hx) KS.hSRBank) hHI
    have hTSplit : 2 * tI + 2 * (T_R - tI) = 2 * T_R := by omega
    have hWSplit : 34 * wI + 34 * (W_R - wI) = 34 * W_R := by omega
    have hCSplit : cI * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) +
        (c_R - cI) * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) =
        c_R * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) := by rw [← Nat.add_mul, Nat.add_sub_cancel' hcIRem]
    rw [hs4, hsKI, hsSI, kiKindEval_eq_init]
    exact kiKindPhase_exec (mkInitEnv tI cI wI htILe htIRem hcIRem hwIRem) KS.hnMax20
      (ramDataFits_empty w R.r) hHIBank hCI hCntI hWI le_rfl KS.hFitCaps hGSi
      (hParentPres hPIn hAboveSi hMemAboveSi) hLocSi (fun cls => (hCapsSi cls).trans (hCapsIn cls))
      (fun k => (hFRSi ⟨128 + 256 * j.val + 200 + k.val, by unfold rChain; omega⟩).trans (hKiInit k))
      hBkSi (by dsimp only [mkInitEnv]; omega)
      (fun idx => by
        have := idx.isLt
        exact (hFRSi (embStage j hr256 idx)).trans
          ((hFrKI (fR (embStage j hr256 idx)) (fun k => (kiCapReg_ne_embStage j hr₀ k idx).symm)).trans
            ((hFr4 (fR (embStage j hr256 idx)) (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val))
              (reg_ne_of_val (by kik_val)) (reg_ne_of_val (by kik_val))).trans
              (hInitBelow.2.2 (embStage j hr256 idx) (by dsimp [embStage]; omega) (by dsimp [embStage]; omega)))))
      hMemBankSi
      (by dsimp only [mkInitEnv]; rw [hSB] at htSi; unfold kindRemBudget at hTimeIn ⊢; unfold kiPhaseOwnBudget
          clear * - hTimeIn ht4 htKI htSi hTSplit hWSplit hCSplit; omega)
  · cases ctx with
    | inInit tI cI wI pCtx =>
        obtain ⟨htILe, htIRem, hcIRem, hwIRem, hP'⟩ := hPaused
        exact kiKindPhase_resume (mkInitEnv tI cI wI htILe htIRem hcIRem hwIRem)
          hPairEnc hAnsBitsLe hGRet hPRet hP' hCapsRet (by dsimp only [mkInitEnv]; omega) hALRet hUnpRet hAnsLoc hTimeRet
    | inHandle fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx pCtx =>
        obtain ⟨hFLt, hC0Le, hC1Le, hTRLe, hCRLe, hWRLe, htHLe, htHRem, hcHRem, hwHRem, hGQLen, hP'⟩ := hPaused
        exact kiKindPhase_resume
          (mkHandleEnv fuel' fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx
            le_rfl hFLt hC0Le hC1Le hTRLe hCRLe hWRLe htHLe htHRem hcHRem hwHRem hGQLen (hStepByFuel fuel'))
          hPairEnc hAnsBitsLe hGRet hPRet hP' hCapsRet (by dsimp only [mkHandleEnv]; omega) hALRet hUnpRet hAnsLoc hTimeRet
    | inFin tF cF wF pCtx =>
        obtain ⟨htFLe, htFRem, hcFRem, hwFRem, hP'⟩ := hPaused
        exact kiKindPhase_resume (mkFinEnv tF cF wF htFLe htFRem hcFRem hwFRem)
          hPairEnc hAnsBitsLe hGRet hPRet hP' hCapsRet (by dsimp only [mkFinEnv]; omega) hALRet hUnpRet hAnsLoc hTimeRet

set_option maxHeartbeats 500000 in
/-- **Stage-2 `R_kind` Resumable Coroutine (`kiInner_step1_kind`):**
wraps any Stage-2 transducer `R` (`R.r ≤ 160`, `KindChainWithin`) around child `sub : KiInnerSub`
at stage `j : Fin 8` with 5-cap + `nMax` enforcement, tight `relocTransducer1BitsTight` description
bound, cumulative `(T_R, c_R, W_R)` time budget, and full cross-program `execResume`. -/
private def kiInner_step1_kind {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
    {r_A w slotWords : ℕ} {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (j : Fin 8) (G_geom : BankGeom w slotWords)
    (nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ) (initCaps : KiCaps)
    (sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) nIO (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160)
    (KS : KiStep1KindSpec PE j G_geom nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps
      sub R hr₀) :
    KiInnerSub (G := keyIndSpec S) PE (fun _ => nMax) nMax (fun _ => True) Unit r_A w slotWords
      initP0 (j.val + 1) :=
  { aInLen := 0
    comp := fun _ => kiKindEval w nIO nMax R qTot cnt0 cnt1 initCaps (sub.comp ())
    hShort := fun _ => kiKindEval_allGameQueriesShortWhere (fun _ => nMax) w nIO nMax R qTot cnt0
      cnt1 initCaps (sub.comp ())
    numCallers := sub.numCallers + 3
    mkRetTargets := fun basePC =>
      sub.mkRetTargets basePC ++ kindPhaseDispPCs (r_A := r_A) j R hr₀ sub.codeLen w basePC
    hRetLen := fun basePC => by simp [sub.hRetLen basePC]
    codeLen := kindCodeLen r_A j R hr₀ sub.codeLen w
    entryOff := sub.codeLen
    qRetOff := kindRawBridgeOff r_A j R hr₀ sub.codeLen w + 58
    hEntryOff := by dsimp only [kindCodeLen, kindRawBridgeOff]; unfold stage1AbortCodeLen stage1AbortRawBridgeOff; omega
    hQRetOff := by dsimp only [kindCodeLen, kindRawBridgeOff]; unfold stage1AbortCodeLen; omega
    mkCode := kindMkCode w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode R hr₀ qTot cnt0 cnt1 nMax initCaps
    hCodeLen := fun b q h m f =>
      stage1AbortMkCode_length w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.mkCode sub.hCodeLen R (by omega) qTot cnt0 cnt1 (kiCap5InitCode j initCaps) 5
        (kiCap5InitCode_length j initCaps) (fun ab ret => [ .branch (.eq regALen regZero) ab, .jump ret ]) 2
        (fun _ _ => rfl) (kiCap5GuardCode j nMax) 28 (fun _ _ _ => kiCap5GuardCode_length j nMax _ _ _) b q h m f
    hRetBounds := fun basePC t ht => by
      rcases List.mem_append.1 ht with htS | htD
      · obtain ⟨h1, h2⟩ := sub.hRetBounds basePC t htS
        exact ⟨h1, le_trans h2 (by dsimp only [kindCodeLen, kindRawBridgeOff]; unfold stage1AbortCodeLen stage1AbortRawBridgeOff; omega)⟩
      · exact stage1AbortPhaseDispPCs_bounds j R (by omega) sub.codeLen w 5 2 28 basePC t htD
    hProgAllowed := fun {tgtOK} basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe =>
      stage1AbortMkCode_progAllowed w slotWords j sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
        sub.mkCode (fun b q h m f h1 h2 h3 h4 h5 => sub.hProgAllowed b q h m f h1 h2 h3 h4 h5)
        R (by omega) qTot cnt0 cnt1 (kiCap5InitCode j initCaps) 5 (kiCap5InitCode_progAllowed j initCaps)
        (fun ab ret => [ .branch (.eq regALen regZero) ab, .jump ret ]) 2
        (fun _ _ hAb hRet => by simp [ProgAllowed, InstrAllowed, hAb, hRet])
        (kiCap5GuardCode j nMax) 28
        (fun _ _ _ hG hAb hRb => kiCap5GuardCode_progAllowed j nMax _ _ _ hAb hRb
          (hG _ (by omega)) (hG _ (by omega)) (hG _ (by omega)))
        basePC qUpPC hDonePC midPrimPC faultPC hQUp hHD hMid hFlt hGe
    instrBitsBound := sub.instrBitsBound + relocTransducer1BitsTight R + 150000
    hInstrBits := fun basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt => by
      have hPow195 : 2 ^ w < immCapC := by
        have h1 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) G_geom.hw_hi
        unfold immCapC; omega
      have hNMaxSm : nMax + 1 < immCapC :=
        lt_trans (by have h := KS.hFitTotOut; unfold Fits at h; omega) hPow195
      have hR0 : RegSmall (regZero (r_R := rChain) (r_A := r_A)) = true := rfl
      have hR11 : RegSmall (regALen (r_R := rChain) (r_A := r_A)) = true := rfl
      exact le_trans
        (stage1AbortMkCode_instrBits_le j G_geom sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
          sub.instrBitsBound sub.mkCode sub.hEntryOff sub.hQRetOff hSubCallers sub.hInstrBits
          R (by omega) qTot cnt0 cnt1 (lt_trans KS.hQFit hPow195) (lt_trans KS.hC0Fit hPow195) (lt_trans KS.hC1Fit hPow195)
          (kiCap5InitCode j initCaps) 5 (kiCap5InitCode_length j initCaps)
          (kiCap5InitCode_progSmallC j initCaps (fun k => lt_trans (KS.hFitCaps k) hPow195))
          (fun ab ret => [ .branch (.eq regALen regZero) ab, .jump ret ]) 2 (fun _ _ => rfl)
          (fun _ _ hAb hRet => by simp [ProgSmallC, InstrSmallC, hAb, hRet, hR0, hR11])
          (kiCap5GuardCode j nMax) 28 (fun _ _ _ => kiCap5GuardCode_length j nMax _ _ _)
          (fun _ _ _ hG hAb hRb => kiCap5GuardCode_progSmallC j nMax _ _ _ hNMaxSm hG hAb hRb)
          basePC qUpPC hDonePC midPrimPC faultPC hEnd hQUp hHD hMid hFlt)
        (by omega)
    timeBudget := sub.timeBudget +
      kindRemBudget w sub.numCallers dfMax nIO qTot T_R c_R W_R +
      initCaps 0 * kiGameQueryGlue w dfMax nMax + 150
    PausedCtx := KindPausedCtx (ℓ := ℓ) (Pt := Pt) (S := S) R.r sub.PausedCtx
    pausedInv := kindPausedInv j nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps sub R hr₀
    pausedInv_ext := fun {kq cont bRem ctx c₁ c₂} hP hReg hMem => by
      dsimp only [kindPausedInv] at hP ⊢
      cases ctx with
      | inInit tI cI wI pCtx =>
          obtain ⟨h1, h2, h3, h4, hP'⟩ := hP
          exact ⟨h1, h2, h3, h4, kiKindPhasePaused_ext KS.hSlotOut (stage1InitLocalPres j KS.hInitP0Pres) hP' hReg hMem⟩
      | inHandle fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx pCtx =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hP'⟩ := hP
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, kiKindPhasePaused_ext KS.hSlotOut
            (fun ⟨hSP, hQF, hC0, hC1⟩ hR hM hF1 hF2 hMd _ =>
              ⟨sub.pausedInv_ext hSP hR hM, hF1.trans hQF, hF2.trans hC0, hMd.trans hC1⟩)
            hP' hReg hMem⟩
      | inFin tF cF wF pCtx =>
          obtain ⟨h1, h2, h3, h4, hP'⟩ := hP
          exact ⟨h1, h2, h3, h4, kiKindPhasePaused_ext KS.hSlotOut (fun _ _ _ _ _ _ _ => trivial) hP' hReg hMem⟩
    pausedBRem_le := fun {kq cont bRem ctx c} hP => by
      dsimp only [kindPausedInv] at hP
      cases ctx with
      | inInit tI cI wI pCtx =>
          obtain ⟨_, htI, hcI, hwI, hP'⟩ := hP
          have hLe := kiKindPhasePaused_bRem_le hP'
          have hCSplit : cI * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) +
              (c_R - cI) * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) =
              c_R * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hcI]
          unfold kiPhaseOwnBudget kindRemBudget at hLe
          unfold kindRemBudget
          omega
      | inHandle fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx pCtx =>
          obtain ⟨hFLt, _, _, hTRLe, hCRLe, hWRLe, _, htH, hcH, hwH, _, hP'⟩ := hP
          have hLe := kiKindPhasePaused_bRem_le hP'
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLoc, _⟩ := hP'
          have hSubLe : subBRem ≤ sub.timeBudget := sub.pausedBRem_le hLoc.1
          have hCSplit : cH * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) +
              (c_rem - cH) * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) ≤
              c_R * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hcH]
            exact Nat.mul_le_mul_right _ hCRLe
          have hFLe : (fuel' + 1) * (nIO + 21 * w + 160) ≤ qTot * (nIO + 21 * w + 160) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hFLe
          unfold kiPhaseOwnBudget kindRemBudget at hLe
          unfold kindRemBudget
          omega
      | inFin tF cF wF pCtx =>
          obtain ⟨_, htF, hcF, hwF, hP'⟩ := hP
          have hLe := kiKindPhasePaused_bRem_le hP'
          have hCLe : cF * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) ≤
              c_R * (170 + 2 * (sub.numCallers + 6) + 2 * dfMax) :=
            Nat.mul_le_mul_right _ hcF
          unfold kiPhaseOwnBudget at hLe
          unfold kindRemBudget
          omega
    pausedContShort := fun {kq cont bRem ctx c} hP a ha => by
      dsimp only [kindPausedInv] at hP
      cases ctx with
      | inInit tI cI wI pCtx =>
          obtain ⟨_, _, _, _, hP'⟩ := hP
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP'
          obtain ⟨_, _, _, _, hContEq⟩ := hAnsAll ⟨a, ha⟩
          rw [hContEq]
          exact kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ pCtx.capsKi _
            fun _ caps' => kindLoopTree_short w nIO nMax R qTot cnt0 cnt1 _ caps' (sub.comp ())
      | inHandle fuel' c0' c1' T_rem c_rem W_rem tH cH wH gq_in subCont subBRem subCtx pCtx =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hP'⟩ := hP
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP'
          obtain ⟨_, _, _, _, hContEq⟩ := hAnsAll ⟨a, ha⟩
          rw [hContEq]
          refine kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ pCtx.capsKi _
            fun o caps' => ?_
          dsimp only [kindTailAfterHandle]
          split_ifs
          · simp [AllGameQueriesShortWhere]
          · exact kindLoopTree_short w nIO nMax R fuel' c0' c1' _ caps' _
      | inFin tF cF wF pCtx =>
          obtain ⟨_, _, _, _, hP'⟩ := hP
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hAnsAll, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hP'
          obtain ⟨_, _, _, _, hContEq⟩ := hAnsAll ⟨a, ha⟩
          rw [hContEq]
          exact kiFilterTree_allGameQueriesShortWhere (fun _ => nMax) nMax false _ pCtx.capsKi _
            fun _ _ => by simp [kindTailFin, AllGameQueriesShortWhere]
    execStart := fun hMode H hCF hProg Rel pR pI hPP sG Kh hSG hE =>
      (kiInner_step1_kind_exec j G_geom nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps
        sub R hr₀ KS hMode H hCF hProg Rel pR pI hPP sG Kh hSG hE).1
    execResume := fun hMode H hCF hProg Rel pR pI hPP sG Kh hSG hE =>
      (kiInner_step1_kind_exec j G_geom nIO nMax dfMax qTot cnt0 cnt1 S_R T_R c_R W_R initCaps
        sub R hr₀ KS hMode H hCF hProg Rel pR pI hPP sG Kh hSG hE).2 }

end GenericKindStep

/-! ## §3. Concrete Composition `#66` (`haltedKindWideTransducer`) Instantiation -/

section ConcreteHaltedKind

private theorem shortAnsNonemptyAt_mprim_keyInd_of_ge {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {n : ℕ} (hnMin : ramWireMin ≤ n)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n)) := by
  intro q
  rcases q with mpq | kq
  · obtain ⟨a, ha⟩ := mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr mpq
    exact ⟨a, (shortAnsAt_sum_inl_iff (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n) mpq a).2 ha⟩
  · refine ⟨KeyIndResponse.noneResp,
      (shortAnsAt_sum_inr_iff (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n) kq _).2 ?_⟩
    exact (keyIndResponse_shortAns_of_nominal S hnMin kq .noneResp trivial).1

private theorem ramTime_mono_c {c₁ c₂ q n : ℕ} (hc : c₁ ≤ c₂) :
    ramTime c₁ q n ≤ ramTime c₂ q n := by
  unfold ramTime ramTimeK ramQueryIOK ramTime0; omega

/-- Abstract-`R` assembly helper (Rule B: zero concrete DSL terms in context during arithmetic!). -/
private theorem haltedKind_of_bundle {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {ℓ : ℕ} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (_hS : SetupFits32 S)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    {w n : ℕ} (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n) (hnMax : n ≤ 2 ^ 20)
    {ιOut : Type} {spec_out : OracleSpec ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    {r_A slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n)
      (fun _ => True) Unit r_A w slotWords initP0 j.val)
    (hSubAIn : sub.aInLen = 0)
    (hSubCallers : sub.numCallers + 3 < immCapC)
    (hSubCallLe3 : sub.numCallers ≤ 3)
    (hZeroSub : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) (sub.comp ()))
      (fun q => q matches .inr (.inl _)) 0)
    (hSlotIO : wordsFor w (sessionIOBound ℓ qep n) ≤ slotWords)
    (hFitIO : Fits w (sessionIOBound ℓ qep n))
    (hFitN2 : Fits w (2 * n + 1))
    (hBufN2 : wordsFor w (2 * n) ≤ bankSz w)
    (hFitQTot : Fits w (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k))
    (hFitKiQTot : Fits w (keyIndReductionBudget S qStart b).q_total)
    (R : OracleRAMTransducer) (hr₀ : R.r ≤ 160)
    (S_R T_R_exec c_R_exec W_R_exec : ℕ)
    (hSRBank : S_R ≤ bankSz w)
    (hTRBank : T_R_exec ≤ bankSz w)
    (hwTR : w * T_R_exec < 2 ^ w)
    (_hcExec : c_R_exec ≤ modelStepCostMin S ℓ qep b qStart qs)
    (hBudExec : 2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤
      4 * ramTime (modelStepCostMin S ℓ qep b qStart qs)
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
      2 ^ 17 * modelStepCostMin S ℓ qep b qStart qs)
    (hRelocBits : relocTransducer1BitsTight R ≤ 330452040)
    (hLenTot : R.initP.length + R.handleP.length + R.finishP.length ≤ 600203)
    (hQSI : (advQuerySitesAux 0 R.initP).length ≤ 83)
    (hQSH : (advQuerySitesAux 0 R.handleP).length ≤ 83)
    (hQSF : (advQuerySitesAux 0 R.finishP).length ≤ 83)
    (hDfI : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ 7)
    (hDfH : advDispFuel (advQuerySitesAux 0 R.handleP).length ≤ 7)
    (hDfF : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ 7)
    (hChain : KindChainWithin (Pt := Pt) S ℓ w (sessionIOBound ℓ qep n)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 0)
      (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 1)
      S_R T_R_exec c_R_exec W_R_exec R)
    (hObs : KindObsChain S ℓ MP w (sessionIOBound ℓ qep n)
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 0)
      (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 1) R)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFitIOBA : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hDeqBA : deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
      B_A (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (sub.comp ())))
    (oa_resamp oa_re : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hQB_res : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) (keyIndReductionBudget S qStart b))
    (hFit_res : AllGameQueriesFit n oa_resamp)
    (hEq_res : _root_.MainSecurity.eqOnAnsAt (spec := keyIndSpec S)
      (_root_.SignalPqxdh.Security.Abstract.keyIndAnsBudget S) oa_resamp
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (R.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) ()
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k))))
    (hDeqRe : Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.deqOnAnsAt
      (spec := keyIndSpec S) (_root_.SignalPqxdh.Security.Abstract.keyIndAnsBudget S)
      oa_re oa_resamp) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let b_ki := keyIndReductionBudget S qStart b
    ∃ sub_kind : KiInnerSub (G := keyIndSpec S) PE (fun _ => n) n (fun _ => True)
        Unit r_A w slotWords initP0 (j.val + 1),
      sub_kind.comp () = kiKindEval w nIO n R qTot
        (bhKindCounts b qStart qDR 0) (bhKindCounts b qStart qDR 1) (kiInitCaps S b_ki) (sub.comp ()) ∧
      sub_kind.aInLen = 0 ∧
      sub_kind.numCallers = sub.numCallers + 3 ∧
      sub_kind.codeLen ≤ sub.codeLen + 14500000 ∧
      sub_kind.instrBitsBound ≤ sub.instrBitsBound + 331000000 ∧
      sub_kind.timeBudget ≤
        sub.timeBudget +
        3 * (4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min) +
        qTot * (nIO + 21 * w + 160) +
        b_ki.q_total * kiGameQueryGlue w 7 n + 300 ∧
      QueryBounded (⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (sub_kind.comp ())⟩ :
        KeyIndAdversary S) b_ki ∧
      AllQueriesFit n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (sub_kind.comp ())) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n)))
          (sub_kind.comp ()))
        (fun q => q matches .inr (.inl _)) c_R_exec ∧
      _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P
          ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (sub_kind.comp ())⟩ =
        _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P ⟨oa_re⟩ := by
  intro nIO qDR qTot c_min b_ki
  let cnt := bhKindCounts b qStart qDR
  let initCaps := kiInitCaps S b_ki
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hNLeIO : n ≤ nIO := by dsimp [nIO, sessionIOBound]; omega
  have hSlotN : wordsFor w n ≤ slotWords := le_trans (wordsFor_mono w hNLeIO) hSlotIO
  have hFitCnt0 : Fits w (cnt 0) := by
    have : cnt 0 ≤ qTot := by dsimp [cnt, bhKindCounts, qTot, qDR]; omega
    unfold Fits at hFitQTot ⊢; omega
  have hFitCnt1 : Fits w (cnt 1) := by
    have : cnt 1 ≤ qTot := by dsimp [cnt, bhKindCounts, qTot, qDR]; omega
    unfold Fits at hFitQTot ⊢; omega
  have hFitCaps : ∀ k : Fin 5, Fits w (initCaps k) := fun k =>
    lt_of_le_of_lt (kiInitCaps_le_q_total S b_ki k) hFitKiQTot
  have hKS : KiStep1KindSpec PE j G_geom nIO n 7 qTot (cnt 0) (cnt 1) S_R T_R_exec c_R_exec W_R_exec
      initCaps sub R hr₀ :=
    { hLawOut := lawful_keyIndQuery S
      hNE_mp := mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr
      hSubAInLen := hSubAIn
      hInitP0Pres := hInitP0Pres
      hChain := hChain
      hSRBank := hSRBank
      hTRBank := hTRBank
      hwTR := hwTR
      hSitesInit := lt_of_le_of_lt hQSI (lt_of_lt_of_le (by decide) hPow64)
      hSitesHandle := lt_of_le_of_lt hQSH (lt_of_lt_of_le (by decide) hPow64)
      hSitesFin := lt_of_le_of_lt hQSF (lt_of_lt_of_le (by decide) hPow64)
      hDfInit := hDfI
      hDfHandle := hDfH
      hDfFin := hDfF
      hSlotIn := hSlotIO
      hFitIn := hFitIO
      hnMax20 := hnMax
      hSlotOut := hSlotN
      hFitTotOut := hFitN2
      hBufOut := hBufN2
      hQFit := hFitQTot
      hC0Fit := hFitCnt0
      hC1Fit := hFitCnt1
      hFitCaps := hFitCaps }
  let sub_kind := kiInner_step1_kind j G_geom nIO n 7 qTot (cnt 0) (cnt 1) S_R T_R_exec c_R_exec
    W_R_exec initCaps sub hSubCallers R hr₀ hKS
  have hStageInLen : stageInCodeLen w (.constBits []) = 4 := by
    simp [stageInCodeLen, packBits_nil]
  have hUnitLe : ∀ p₀ : RAMProgram R.r,
      stageUnitLen2 r_A j (by omega : R.r ≤ 256) p₀ ≤ 24 * p₀.length + 2 := by
    intro p₀
    rw [← relocCallUnit2_stage_length]
    exact Computational.Proofs.WordRAM.Link.RelocCallUnit2.relocCallUnit2_length_le_linear
      (r_A := r_A) (embStage j (by omega : R.r ≤ 256)) (sBank j) (stageBank w j) (bankSz w)
      0 0 0 0 p₀
  have hCodeBnd : sub_kind.codeLen ≤ sub.codeLen + 14500000 := by
    change kindCodeLen r_A j R hr₀ sub.codeLen w ≤ sub.codeLen + 14500000
    dsimp only [kindCodeLen, kindRawBridgeOff]
    unfold stage1AbortCodeLen stage1AbortRawBridgeOff
    rw [hStageInLen]
    have hU1 := hUnitLe R.initP
    have hU2 := hUnitLe R.handleP
    have hU3 := hUnitLe R.finishP
    omega
  have hBitsBnd : sub_kind.instrBitsBound ≤ sub.instrBitsBound + 331000000 := by
    change sub.instrBitsBound + relocTransducer1BitsTight R + 150000 ≤ sub.instrBitsBound + 331000000
    omega
  have hTimeBnd : sub_kind.timeBudget ≤
      sub.timeBudget +
      3 * (4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min) +
      qTot * (nIO + 21 * w + 160) +
      b_ki.q_total * kiGameQueryGlue w 7 n + 300 := by
    change sub.timeBudget +
        kindRemBudget w sub.numCallers 7 nIO qTot T_R_exec c_R_exec W_R_exec +
        initCaps 0 * kiGameQueryGlue w 7 n + 150 ≤ _
    have hInit0 : initCaps 0 = b_ki.q_total := rfl
    rw [hInit0]
    unfold kindRemBudget
    have hCoeff : c_R_exec * (170 + 2 * (sub.numCallers + 6) + 2 * 7) ≤ 202 * c_R_exec := by
      have : 170 + 2 * (sub.numCallers + 6) + 2 * 7 ≤ 202 := by omega
      calc c_R_exec * (170 + 2 * (sub.numCallers + 6) + 2 * 7)
          ≤ c_R_exec * 202 := Nat.mul_le_mul_left _ this
        _ = 202 * c_R_exec := Nat.mul_comm _ _
    have hBud' : 2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤
        4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := hBudExec
    clear * - hBud' hCoeff
    omega
  have hQBFit := kiKindEval_queryBounded_and_fit MP b_ki w nIO n R qTot (cnt 0) (cnt 1) (sub.comp ())
  have hMPrimQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n)))
        (sub_kind.comp ()))
      (fun q => q matches .inr (.inl _)) c_R_exec :=
    AutoFlatlinkQuery.aflIsQueryBoundP_mono_pred
      (fun q hq => by rcases q with _ | (_ | _) <;> exact hq) _
      (kiKindEval_mprim_bound (nMax := n) (fun _ => hnMax)
        (shortAnsNonemptyAt_mprim_keyInd_of_ge (by unfold modelWireMin at hnMin; unfold ramWireMin; omega)
          hPt MP hP hSpqr)
        hChain initCaps (sub.comp ())
        (AutoFlatlinkQuery.aflIsQueryBoundP_mono_pred
          (fun q hq => by rcases q with _ | (_ | _) <;> exact hq) _ hZeroSub))
  have hAdvEq : _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P
      ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (sub_kind.comp ())⟩ =
      _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P ⟨oa_re⟩ :=
    kiKindEval_adv_eq MP hP b_ki hObs (sub.comp ())
      (AutoFlatlinkQuery.aflIsQueryBoundP_mono_pred
        (fun q hq => by rcases q with _ | (_ | _) <;> exact hq) _ hZeroSub)
      B_A hBh hFitIOBA hDeqBA oa_resamp oa_re hQB_res hFit_res hEq_res hDeqRe
  exact ⟨sub_kind, rfl, rfl, rfl, hCodeBnd, hBitsBnd, hTimeBnd, hQBFit.1, hQBFit.2, hMPrimQB, hAdvEq⟩

private theorem zeroStepAtZero_r_local (qTot : ℕ) (R : OracleRAMTransducer) :
    (zeroStepAtZero qTot R).r = R.r := by
  unfold zeroStepAtZero; split <;> rfl

private theorem ramWidthOK_lt_two_pow_local {w M nIO : ℕ} (hW : RAMWidthOK w M nIO) :
    (M + nIO + 1) * (w + 1) < 2 ^ w :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)

set_option maxRecDepth 2048 in
/-- **Concrete Stage-2 Composition `#66` (`kindRed`) Coroutine (`kiInner_haltedKind`):**
works uniformly at ANY stage `j : Fin 8` (`j = 0` for Model 2-stage flat linking, `j = 1` for
CLI 3-stage flat linking!), wrapping child `sub` with `haltedKindWideTransducer` to produce a
depth-`j + 1` `KiInnerSub` over `keyIndSpec S` with:
* `instrBitsBound ≤ sub.instrBitsBound + 331,000,000` bits (`≤ 39.5 MiB` additive overhead),
* `codeLen ≤ sub.codeLen + 14,500,000`, `numCallers = sub.numCallers + 3`, `aInLen = 0`,
* `QueryBounded B b_ki ∧ AllQueriesFit n B.run` unconditionally,
* `c_R_exec ≤ modelStepCostMin` `MPrimGA` queries under `restrictAnsAt`, and
* exact `KeyInd1KeyRoAdvantage` equality to `Re.kindRed.eval (fun _ => B_A) ()`. -/
theorem kiInner_haltedKind {Pt : Type} [DecidableEq Pt] [Zero Pt]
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
    (hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hqs : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (w n : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n) (hnMax : n ≤ 2 ^ 20)
    (hW : RAMWidthOK w
      (16 * (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
        sessionIOBound ℓ qep n + 2 +
        (keyIndReductionBudget S qStart b).q_total))
      (sessionIOBound ℓ qep n))
    {r_A slotWords : ℕ} (j : Fin 8) (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0Pres : ∀ {m₁ m₂ : ℕ → ℕ} {r₁ r₂ : Fin r_A → ℕ},
      initP0 m₁ r₁ →
      (∀ a, IsSavedMemBelow w slotWords 0 a → m₂ a = m₁ a) →
      (∀ k, r₂ k = r₁ k) → initP0 m₂ r₂)
    (g_sub : OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) Bool)
    (subCodeB subBitsB subTimeB subCallB : ℕ) (hSubCallLe3 : subCallB ≤ 3)
    (hSubOf : ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP),
      ∃ sub : KiInnerSub (G := BhGA S ℓ) PE (bhAnsBudgetTight S ℓ) (sessionIOBound ℓ qep n)
          (fun _ => True) Unit r_A w slotWords initP0 j.val,
        sub.comp () = g_sub ∧ sub.aInLen = 0 ∧ sub.numCallers = subCallB ∧
        sub.codeLen ≤ subCodeB ∧ sub.instrBitsBound ≤ subBitsB ∧ sub.timeBudget ≤ subTimeB)
    (hZeroSub : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) g_sub)
      (fun q => q matches .inr (.inl _)) 0)
    (hSlotIO : wordsFor w (sessionIOBound ℓ qep n) ≤ slotWords)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFitIOBA : AllGameQueriesFit (sessionIOBound ℓ qep n) B_A)
    (hFitKiBA : AllBhKiQueriesFit S ℓ n B_A)
    (hDeqBA : deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
      B_A (simulateQ (simMPrimAdv ℓ Pt ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ (BhGA S ℓ)) g_sub)) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    ∃ (c_R_exec : ℕ)
      (g_kind : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool),
      c_R_exec ≤ c_min ∧
      QueryBounded (⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ :
        KeyIndAdversary S) b_ki ∧
      AllQueriesFit n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind) ∧
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n))) g_kind)
        (fun q => q matches .inr (.inl _)) c_R_exec ∧
      _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P
          ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ =
        _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ ∧
      ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
        [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
        {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
        (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP),
        ∃ sub_kind : KiInnerSub (G := keyIndSpec S) PE (fun _ => n) n (fun _ => True)
            Unit r_A w slotWords initP0 (j.val + 1),
          sub_kind.comp () = g_kind ∧
          sub_kind.aInLen = 0 ∧
          sub_kind.numCallers = subCallB + 3 ∧
          sub_kind.codeLen ≤ subCodeB + 14500000 ∧
          sub_kind.instrBitsBound ≤ subBitsB + 331000000 ∧
          sub_kind.timeBudget ≤
            subTimeB +
            3 * (4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min) +
            qTot * (nIO + 21 * w + 160) +
            b_ki.q_total * kiGameQueryGlue w 7 n + 300 := by
  intro nIO qDR qInst qTot c_min MP b_ki Re
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtWidth; intro p; rw [hEq p]; exact hk
  -- Extract width inequalities from `hW`
  let M_addr := 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
    modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 + b_ki.q_total
  have hWVal : (16 * M_addr + nIO + 1) * (w + 1) < 2 ^ w :=
    ramWidthOK_lt_two_pow_local hW
  have hW_bundle : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO)) nIO := by
    have hMono := Nat.log_mono_right (b := 2)
      (Nat.mul_le_mul_right (w + 1) (show
        2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1 ≤
        16 * M_addr + nIO + 1 by dsimp [M_addr]; omega))
    exact le_trans (Nat.add_le_add_right hMono 1) hW
  have hPow := G_geom.pow_eq
  have hPow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hWin.1
  have hMAddrBank : M_addr ≤ bankSz w := by
    have : 16 * M_addr < (16 * M_addr + nIO + 1) * (w + 1) :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hWMAddr : w * M_addr < 2 ^ w := by
    have : w * M_addr < (16 * M_addr + nIO + 1) * (w + 1) := by
      calc w * M_addr ≤ M_addr * (w + 1) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
        _ < (16 * M_addr + nIO + 1) * (w + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hFitIO : Fits w nIO := by unfold Fits; dsimp [M_addr] at hMAddrBank; omega
  have hFitN2 : Fits w (2 * n + 1) := by unfold Fits; omega
  have hBufN2 : wordsFor w (2 * n) ≤ bankSz w := by
    have h1 := wordsFor_le_self w (2 * n)
    have h64 : 2 * 2 ^ 20 ≤ bankSz w := by
      have : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by have := hWin.1; omega)
      omega
    omega
  have hFitKiQTot : Fits w b_ki.q_total := by unfold Fits; dsimp [M_addr] at hMAddrBank; omega
  have hFitQTot : Fits w qTot := by
    have hMinLe : ramTime c_min qTot nIO ≤ modelRAMTime S ℓ qep b qStart qs nIO :=
      ramTime_mono_c (Nat.min_le_left _ _)
    have hQTotLe : qTot ≤ ramTime c_min qTot nIO := by
      have h1 : qTot + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (by omega)
      unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
    unfold Fits; dsimp [M_addr] at hMAddrBank; omega
  -- Instantiate `haltedKindWideTransducer` via `kindP6Obligations_spec17`
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtWidth
  have hObl := @kindP6Obligations_spec17 Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs
    hLaw hPtWidth hS hW_bundle hSess.plain_bound
  let res := haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtWidth hS hW_bundle hObl
  have hrc := haltedKindResidualWide17_of_obligations_rc S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtWidth hS hW_bundle hObl
  obtain ⟨S_R, T_R_exec, c_R_exec, W_R_exec, _, hSR, hcExec, hBudExec, hChain0, hObs0, hB⟩ :=
    haltedKindWideTransducer_bundle S ℓ hLaw hPtWidth hS P C K qep decT encT Dh encPt δ_dh
      hP hSpqr hSess b qStart qs hqs w n hWin hnMin hW_bundle qcs res
  obtain ⟨hRelocBits, hLenTot, hQSI, hQSH, hQSF, hDfI, hDfH, hDfF⟩ :=
    haltedKindWideTransducer_relocBitsTight_le S ℓ MP qep w n hWin hLaw hPtWidth b qStart qs
      hW_bundle res hrc
  let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res
  have hr160 : R_kind.r ≤ 160 := by
    have h1 : R_kind.r = (haltedKindWideBaseTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res).r := by
      unfold R_kind haltedKindWideTransducer
      exact zeroStepAtZero_r_local _ _
    rw [h1]
    change numRegs ≤ 160
    decide
  have hSRBank : S_R ≤ bankSz w := le_trans hSR (by dsimp only [M_addr, nIO] at hMAddrBank ⊢; omega)
  have hTExecLeM : T_R_exec ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
      modelRAMTimeByKind S ℓ qep b qStart qs nIO) := by
    have hMinLe : ramTime c_min qTot nIO ≤ modelRAMTime S ℓ qep b qStart qs nIO :=
      ramTime_mono_c (Nat.min_le_left _ _)
    have hMinLe2 : ramTime c_min qTot nIO ≤ modelRAMTimeByKind S ℓ qep b qStart qs nIO :=
      ramTime_mono_c (Nat.min_le_right _ _)
    have hCLeRam : 2 ^ 16 * c_min ≤ ramTime c_min qTot nIO := by
      unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
    have hBud' : 2 * T_R_exec + 12 * W_R_exec + 128 * c_R_exec ≤
        4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := hBudExec
    clear * - hBud' hMinLe hMinLe2 hCLeRam
    omega
  have hTRBank : T_R_exec ≤ bankSz w := le_trans hTExecLeM (by dsimp [M_addr] at hMAddrBank; omega)
  have hwTR : w * T_R_exec < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left w (le_trans hTExecLeM (by dsimp [M_addr]; omega))) hWMAddr
  obtain ⟨oa_resamp, hQB_res, hFit_res, hEq_res, hDeqRe⟩ := hB B_A hBh hFitIOBA hFitKiBA
  let g_kind := kiKindEval w nIO n R_kind qTot
    (bhKindCounts b qStart qDR 0) (bhKindCounts b qStart qDR 1) (kiInitCaps S b_ki) g_sub
  have hMkForPE : ∀ {ιOut : Type} {spec_out : OracleSpec ιOut}
      [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
      {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
      (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP),
      ∃ sub_kind : KiInnerSub (G := keyIndSpec S) PE (fun _ => n) n (fun _ => True)
          Unit r_A w slotWords initP0 (j.val + 1),
        sub_kind.comp () = g_kind ∧
        sub_kind.aInLen = 0 ∧
        sub_kind.numCallers = subCallB + 3 ∧
        sub_kind.codeLen ≤ subCodeB + 14500000 ∧
        sub_kind.instrBitsBound ≤ subBitsB + 331000000 ∧
        sub_kind.timeBudget ≤
          subTimeB +
          3 * (4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min) +
          qTot * (nIO + 21 * w + 160) +
          b_ki.q_total * kiGameQueryGlue w 7 n + 300 ∧
        QueryBounded (⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ :
          KeyIndAdversary S) b_ki ∧
        AllQueriesFit n (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind) ∧
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => n))) g_kind)
          (fun q => q matches .inr (.inl _)) c_R_exec ∧
        _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P
            ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_kind⟩ =
          _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩ := by
    intro ιOut spec_out _ _ ansOut mode clsP PE
    obtain ⟨sub, hSubComp, hSubAIn, hSubNum, hSubCode, hSubBits, hSubTime⟩ := hSubOf PE
    have hSubCallImm : sub.numCallers + 3 < immCapC := by unfold immCapC; omega
    obtain ⟨sub_kind, hComp, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      haltedKind_of_bundle hPt hS hP hSpqr hWin hnMin hnMax PE j G_geom hInitP0Pres sub hSubAIn
        hSubCallImm (by omega) (by rw [hSubComp]; exact hZeroSub) hSlotIO hFitIO hFitN2 hBufN2
        hFitQTot hFitKiQTot
        R_kind hr160 S_R T_R_exec c_R_exec W_R_exec hSRBank hTRBank hwTR hcExec hBudExec
        hRelocBits hLenTot hQSI hQSH hQSF hDfI hDfH hDfF
        (kindChainWithin_to_modelAdvKLink hChain0) (kindObsChain_to_modelAdvKLink hObs0)
        B_A hBh hFitIOBA (by rw [hSubComp]; exact hDeqBA) oa_resamp (Re.kindRed.eval (fun _ => B_A) ())
        hQB_res hFit_res hEq_res hDeqRe
    have hCompEq : sub_kind.comp () = g_kind := by rw [hComp, hSubComp]
    rw [hCompEq] at h6 h7 h8 h9
    have hTimeOut : sub_kind.timeBudget ≤
        subTimeB +
        3 * (4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min) +
        qTot * (nIO + 21 * w + 160) +
        b_ki.q_total * kiGameQueryGlue w 7 n + 300 := by
      dsimp only [nIO, qDR, qTot, c_min, b_ki] at h5 ⊢
      clear * - h5 hSubTime
      omega
    exact ⟨sub_kind, hCompEq, h1, by omega, by omega, by omega, hTimeOut, h6, h7, h8, h9⟩
  obtain ⟨_, _, _, _, _, _, _, hQB, hFit, hMP, hAdv⟩ :=
    hMkForPE (Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore.kiPrimEnv_sigDdh ℓ Pt)
  exact ⟨c_R_exec, g_kind, hcExec, hQB, hFit, hMP, hAdv,
    fun PE => let ⟨sk, h1, h2, h3, h4, h5, h6, _, _, _, _⟩ := hMkForPE PE; ⟨sk, h1, h2, h3, h4, h5, h6⟩⟩

end ConcreteHaltedKind

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKind
