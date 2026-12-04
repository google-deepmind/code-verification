/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2 -- proof-setup: allow-public-import kiClose2Prog1, kiClose2Prog2, Ki2MidAbort, mprimStage1Abort, mprimStage2Abort appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Exec -- proof-setup: allow-public-import ki2Phase_exec and gadget exec theorems support public execution coupling
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiInnerSub, kiPrimEnv_shcr appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer2BitsTight appears in public description bounds
public import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly -- proof-setup: allow-public-import RAMRed2ForAbstract, KeyIndAdvOK appear in public theorem signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Link.BankedChainExec
import Computational.Proofs.WordRAM.Link.BankedChainLink
import Computational.Proofs.WordRAM.Link.BankedChainLinkers
import Computational.Proofs.WordRAM.Link.BankedChainStages
import Computational.Proofs.WordRAM.Link.BankedChainStep
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.NativeRelocCap
import Computational.Proofs.WordRAM.Link.RelocCallUnit2
import Computational.Proofs.WordRAM.Link.TransducerCompose
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Mathlib.Tactic.Ring

/-!
# Flat Multi-Stage 2-Stage `KemShCr` KeyInd Closer Assembly (`FlatKeyIndClose2Link`)

Untrusted, proofs only (`0` `ReductionDsl` imports, `0` `sorry`, `std3` axioms only).
Combines `FlatKeyIndClose2` (programs, query caps, tight bit bounds, semantic abort) and
`FlatKeyIndClose2Exec` (gadget & 3-phase execution engine) into:
* `kiClose2_stage1_exec`: complete Stage-1 execution coupling for `kiClose2Prog1` into `Ki2SnapInv`.
* `kiClose2_stage2_exec`: complete Stage-2 execution coupling for `kiClose2Prog2` from `Ki2SnapInv`.
* `ki2Stage1TimeReq4_le_pqxdhTimeH`, `ki2Stage2TimeReq4_le_pqxdhTimeH`: unconditional `df ≤ 6`
  time fits inside `pqxdhTimeH` per stage (`T₁ + T₂ = 2 * pqxdhTimeH`).
* `flatLink_kemShCr_mprim` & `flatLink_kemShCr_mprim_at_pqxdhTimeH`: top-level flat multi-stage
  `KemShCrMPrimRAMWithin` closer with exponent `1` on `ramLinkFactor` and additive description size
  `2 * natFieldBits r_A + 2 * sub.instrBitsBound + relocTransducer2BitsTight R_shcr +
   2000 * sub.numCallers + 900000`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllQueriesFit BitCodec Fits GameWireCodec LawfulBitCodec RAMBinOp
  RAMCfg RAMCond RAMData RAMInstr RAMKindBudget2 RAMMacros RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMStep RAMTransducerMid RAMTwoStageTotalTime RAMWordWindow ShortAnsAt
  TargetRAMWithin2 TwoStageRAMTransducer TwoStageWireSpec WireCodec ansBudgetSum decodeOrDefault
  eqOnAnsAt evalRAMPhase linkOverhead natFieldBits nativeGameCodec packBits ramInstrPreCost
  ramKindIO ramLoad ramProgramBits ramQueryIOK ramRunHaltsAt ramRunPhase ramRunWithin ramStep
  ramStepWithin ramTime ramTime0 ramTimeK restrictAnsAt runnerIOK specAnsAt stepFuel supportAnsAt
  unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KemShCr KemShCrAdv
  KeyIndAdversary KeyIndQuery PrimBaseSpec PrimQuery QueryBudget Setup isPrimQuery₀ keyIndSpec
  primSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind stepCostBudgetRAM
  stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded pqxdhTimeH primAnsBudget ramWireMin)
open _root_.SessionPrim (sessPrimSpec)
open _root_.CryptoVerification.E2E.Abstract (KemShCrMPrimRAMWithin MPrimGA ModelPrimBundle
  SessPrimBundle mprimAnsBudget routeMPrimToPrimBase sessPrimAnsBudget simMPrimAdv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  PrimAnsHonest RAMPhaseHaltsAt RAMRed2ForAbstract RAMStage1ChainHaltsByKind
  RAMStage1ChainHonestResp RAMStage1LoopHaltsByKind RAMStage2DoneHaltsByKind
  RAMStage2PausedHaltsByKind RAMStage2PostLoopHaltsByKind ShcrIn₁Honest ShcrIn₂Honest
  isQueryBoundP_add_of_or isQueryBoundP_mono_pred keyIndBoundedAdv_advGameBounded keyIndNIO
  pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Composition.KeyIndMPrimRouting (MPrimAnsHonest
  coupPure_simulateQ isQueryBoundP_routeMPrimToPrimBase_prim_of kemShCr_adv_le_of_mprimStage12
  mprimStage1 mprimStage2 mprim_shortAns_nonempty simulateQ_restrictAnsToHonest_restrictAnsAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred
  ramExec ramExec_det_halt ramRunPhase_eq_ramExec ramRunWithin_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_injective capReg_ne_fA capReg_ne_fR capReg_ne_sys clsPredTwoSum
  constBootHeader exec_bin exec_branch_eq_false exec_branch_eq_true exec_branch_lt_false
  exec_branch_lt_true exec_const exec_jump exec_store fA fA_injective fR fR_injective fR_ne_fA
  linkRegs modeSpec_twoSum packBits_length queryDispatchCode queryDispatchLen ramDataFits_empty
  ramRunHaltsAt_of_supportAnsAt regALen regAOut regAPtr regBank regCur regOne regOutLen regOutPtr
  regPaused regRetIdx regSrcB regTmp1 regTmp2 regTmp3 regW regZero supportAnsAt_subset_support
  sysReg sysReg_ne sysReg_ne_fA sysReg_ne_fR unpackWords_congr unpackWords_getElem
  unpackWords_length unpackWords_zero wordsFor_ge wordsFor_le_self wordsFor_mono wordsFor_succ
  writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (card_le_of_forall_lt restrictHonest)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure advDispFuel advQuerySitesAux
  np_ramRunHaltsAt_iff)
open Computational.Proofs.WordRAM.Link.TransducerCompose (extractBoolBitCode
  extractBoolBitCode_exec hubStripFalseEntryPC primHubTailCode shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InitBelow
  IsSavedMemAbove bankSz embStage hrChain hubBuf1Addr hubBuf2Addr immCapC rChain sBit slotBase
  stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isSavedMemBelow_not_hub isSavedMemBelow_not_stageBank upGQSlot)
open Computational.Proofs.WordRAM.Link.BankedChainStages (loadBoolForStageCode
  loadBoolForStageCode_exec loadGQWordsAtStageBankCode loadGQWordsAtStageBankCode_exec
  stageUnitLen2 stepFuel_le_tStep)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val reg_ne_of_val
  reg_not_mem_of_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkKiClose (coupPure_trans
  isQueryBoundP_bind_fst isQueryBoundP_map_of isSavedBelow_ne_cap isSavedBelow_ne_emb
  isSavedBelow_ne_sys kiClose_checkLenJump_exec kiClose_doneExit_exec kiClose_fR_of_phase
  kiClose_fuel0_exec kiClose_haltRegAPtr_exec kiClose_handlePrefix_exec
  kiClose_honest_eq_of_coup_some kiClose_hubCtx_mk kiClose_loadBoolAndSetPh2_exec kiClose_potDrop
  kiClose_saved_of_phase kiClose_stageMem_write kiClose_stageMem_writeAt mkLoad_of_le_ramWireMin
  pqPrimAnsBudget_eq_primAnsBudget ramExec_time_le_maxTime ramPhaseHaltsStepAt_of_coup_noQ
  restrictHonest_eq_unbounded stepFuel_le_perKind2 update_sub1_le)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer2BitsTight)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiInnerSub
  KiSavedAbove kiFold kiPrimEnv_shcr)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCloseCommon (evalPhaseAbort
  kiAbortCode kiAbortCode_exec kiAbortSlot kiBank0BakSlot kiInSlot kiKindGuardCode
  kiKindGuardCode_exec kiReg_kiSavedAbove kiReg_ne_embStage kiReg_ne_isSavedBelow kiReg_ne_of_ne
  mkGInv_frame_caps regKi3 regKiFuel regKiMask regKiMode regKiPrimRem regKiRem0 regKiRem1
  regKiSaveOut regKiSavePh regKiWSub1 shortAnsAt_keyInd_of_enc)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2 (Ki2LoopState Ki2MidAbort
  Ki2MidEqAt Ki2MidHonest KiClose2Layout1 KiClose2Layout2 isQueryBoundP_mprimStage1Abort
  isQueryBoundP_mprimStage2Abort ki2ChDoneAbort ki2FinishAbort ki2PostStepAbort ki2PreStepAbort
  ki2SimSrc ki2SrcCls kiClose2Prog1 kiClose2Prog12_ramProgramBits_le kiClose2Prog1_queryBound
  kiClose2Prog1_segments kiClose2Prog2 kiClose2Prog2_queryBound kiClose2Prog2_segments
  mprimStage1Abort mprimStage1Abort_coup_eqOnAnsAt mprimStage1Abort_honest_coup mprimStage2Abort
  mprimStage2Abort_congr_mid mprimStage2Abort_honest_eq restrictAnsToHonestMPrim)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Exec (ki2Boot1_exec ki2Boot2_exec
  ki2LoadFin_exec ki2Phase_exec ki2PreExit_exec)

/-! ## §1. Halting-from-Coupling & Support-Preservation Helpers -/

section SupportHelpers

/-- Support tracking for `evalPhaseAbort ki2SrcCls`: every non-abort continuation preserves
`rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0` and monotonically decreases `rCaps 0`. -/
private theorem evalPhaseAbort_ki2_support {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {α β : Type} {qPrimR : ℕ}
    (simSrc : (q : (specAnsAt primSpec primAnsBudget).Domain) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        ((specAnsAt primSpec primAnsBudget).Range q))
    (K_ab : OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (K_res : α → (Fin 4 → ℕ) →
      OracleComp (unifSpec + specAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)) β)
    (m : OracleComp (unifSpec + specAnsAt primSpec primAnsBudget) α) :
    ∀ (rCaps₀ : Fin 4 → ℕ),
      rCaps₀ 0 ≤ qPrimR → rCaps₀ 1 = 0 → rCaps₀ 2 = 0 → rCaps₀ 3 = 0 →
      ∀ o ∈ support (evalPhaseAbort ki2SrcCls simSrc K_ab K_res m rCaps₀),
        o ∈ support K_ab ∨
        ∃ res rCaps', rCaps' 0 ≤ qPrimR ∧ rCaps' 1 = 0 ∧ rCaps' 2 = 0 ∧ rCaps' 3 = 0 ∧
          o ∈ support (K_res res rCaps') := by
  induction m using OracleComp.inductionOn with
  | pure a =>
      intro rCaps₀ h0 h1 h2 h3 o ho
      exact Or.inr ⟨a, rCaps₀, h0, h1, h2, h3, ho⟩
  | query_bind t mx ih =>
      intro rCaps₀ h0 h1 h2 h3 o ho
      rcases t with u | q
      · dsimp only [evalPhaseAbort, OracleComp.construct_query_bind] at ho
        rw [mem_support_bind_iff] at ho
        obtain ⟨v, _, hv⟩ := ho
        exact ih v rCaps₀ h0 h1 h2 h3 o hv
      · dsimp only [evalPhaseAbort, OracleComp.construct_query_bind, ki2SrcCls] at ho
        split_ifs at ho with hz
        · exact Or.inl ho
        · rw [mem_support_bind_iff] at ho
          obtain ⟨a, _, ha⟩ := ho
          exact ih a (Function.update rCaps₀ 0 (rCaps₀ 0 - 1))
            (by rw [Function.update_self]; omega)
            (by rw [Function.update_of_ne (by decide)]; exact h1)
            (by rw [Function.update_of_ne (by decide)]; exact h2)
            (by rw [Function.update_of_ne (by decide)]; exact h3) o ha

/-- Support invariant for `mprimStage1Abort`: every reachable mid-state satisfies
`rCaps 0 ≤ qPrimR ∧ rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0`, and every paused continuation
`cont a` satisfies `IsQueryBoundP (simulateQ (restrictAnsAt ...) (cont a)) (MPrimGA) cExec`! -/
private theorem mprimStage1Abort_support_props {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (R : TwoStageRAMTransducer) (w n qFuel₁ cExec qPrimR : ℕ) (counts : Fin 2 → ℕ)
    (oa : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool) (x₁ : Bytes × Bytes)
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa)
      (fun q => q matches .inr (.inl _)) cExec) :
    ∀ o ∈ support (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] oa x₁),
      match o.2 with
      | .aborted => True
      | .done _ _ rCaps _ => rCaps 0 ≤ qPrimR ∧ rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0
      | .paused kq cont _ rCaps _ =>
          (rCaps 0 ≤ qPrimR ∧ rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0) ∧
          ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
            IsQueryBoundP
              (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
                  (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (cont a.1))
              (fun q => q matches .inr (.inl _)) cExec := by
  let PropMid (o : Option Bytes × Ki2MidAbort ℓ Pt S R.r) : Prop :=
    match o.2 with
    | .aborted => True
    | .done _ _ rCaps _ => rCaps 0 ≤ qPrimR ∧ rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0
    | .paused kq cont _ rCaps _ =>
        (rCaps 0 ≤ qPrimR ∧ rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0) ∧
        ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
          IsQueryBoundP
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
                (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (cont a.1))
            (fun q => q matches .inr (.inl _)) cExec
  have hCD : ∀ (b : Bool) (st : Ki2LoopState R.r),
      st.2.2.1 0 ≤ qPrimR → st.2.2.1 1 = 0 → st.2.2.1 2 = 0 → st.2.2.1 3 = 0 →
      ∀ o ∈ support (ki2ChDoneAbort ℓ Pt R w (S := S) b st), PropMid o := by
    intro b ⟨fl, rem, rCaps, snap⟩ h0 h1 h2 h3 o ho
    dsimp only [ki2ChDoneAbort] at ho
    rcases evalPhaseAbort_ki2_support _ _ _ _ rCaps h0 h1 h2 h3 o ho with hAb | ⟨res, rCaps', h0', h1', h2', h3', hRes⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hAb; subst hAb; trivial
    · rcases res with _ | ⟨chBits, c_end⟩
      · simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes; trivial
      · simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes
        exact ⟨h0', h1', h2', h3'⟩
  have hLoop : ∀ (oa' : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool)
      (st : Ki2LoopState R.r) (cRem : ℕ),
      cRem ≤ cExec →
      st.2.2.1 0 ≤ qPrimR → st.2.2.1 1 = 0 → st.2.2.1 2 = 0 → st.2.2.1 3 = 0 →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
            (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) oa')
        (fun q => q matches .inr (.inl _)) cRem →
      ∀ o ∈ support (kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PreStepAbort ℓ Pt R w n)
        (ki2ChDoneAbort ℓ Pt R w) oa' st), PropMid o := by
    intro oa'
    induction oa' using OracleComp.inductionOn with
    | pure b =>
        intro st _ _ h0 h1 h2 h3 _ o ho
        exact hCD b st h0 h1 h2 h3 o ho
    | query_bind t mx ih =>
        intro ⟨fl, rem, rCaps, snap⟩ cRem hcLe h0 h1 h2 h3 hQB o ho
        rcases t with u | (mpq | kq)
        · rw [simulateQ_bind, simulateQ_spec_query] at hQB
          dsimp only [restrictAnsAt] at hQB
          have hStep := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2
          dsimp only [kiFold, OracleComp.construct_query_bind] at ho
          rw [mem_support_bind_iff] at ho
          obtain ⟨v, _, hv⟩ := ho
          exact ih v (fl, rem, rCaps, snap) cRem hcLe h0 h1 h2 h3 (by simpa using hStep v) o hv
        · rw [simulateQ_bind, simulateQ_spec_query] at hQB
          dsimp only [restrictAnsAt] at hQB
          rw [map_eq_bind_pure_comp, bind_assoc] at hQB
          simp only [Function.comp_apply, pure_bind] at hQB
          have hStep := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2
          dsimp only [kiFold, OracleComp.construct_query_bind] at ho
          rw [mem_support_bind_iff] at ho
          obtain ⟨a, _, ha⟩ := ho
          exact ih a.1 (fl, rem, rCaps, snap) (cRem - 1) (by omega) h0 h1 h2 h3
            (by simpa using hStep ⟨a.1, (shortAnsAt_sum_inl_iff ..).2 a.2⟩) o ha
        · rw [simulateQ_bind, simulateQ_spec_query] at hQB
          dsimp only [restrictAnsAt] at hQB
          rw [map_eq_bind_pure_comp, bind_assoc] at hQB
          simp only [Function.comp_apply, pure_bind] at hQB
          have hStep : ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
              IsQueryBoundP
                (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
                    (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (mx a.1))
                (fun q => q matches .inr (.inl _)) cRem := by
            intro a
            have hA := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hQB).2
              ⟨a.1, (shortAnsAt_sum_inr_iff ..).2 a.2⟩
            exact hA
          dsimp only [kiFold, OracleComp.construct_query_bind, ki2PreStepAbort] at ho
          cases fl with
          | zero => exact hCD false (0, rem, rCaps, snap) h0 h1 h2 h3 o ho
          | succ fl' =>
              split_ifs at ho with hKZ
              · simp only [support_pure, Set.mem_singleton_iff] at ho; subst ho; trivial
              · rcases evalPhaseAbort_ki2_support _ _ _ _ rCaps h0 h1 h2 h3 o ho with
                    hAb | ⟨res, rCaps', h0', h1', h2', h3', hRes⟩
                · simp only [support_pure, Set.mem_singleton_iff] at hAb; subst hAb; trivial
                · rcases res with _ | ⟨outBits, c_end⟩
                  · simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes; trivial
                  · cases outBits with
                    | nil => simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes; trivial
                    | cons hd tl =>
                        cases hd with
                        | true =>
                            simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes
                            exact ⟨⟨h0', h1', h2', h3'⟩, fun a => isQueryBoundP_mono_nat (hStep a) hcLe⟩
                        | false =>
                            dsimp only at hRes
                            split_ifs at hRes with hLen hCan
                            · exact ih ((keyIndGame S).decR kq tl)
                                (fl', Function.update rem (keyIndQueryKind kq) (rem (keyIndQueryKind kq) - 1),
                                  rCaps', ⟨c_end.data, c_end.touched⟩)
                                cRem hcLe h0' h1' h2' h3'
                                (hStep ⟨(keyIndGame S).decR kq tl, shortAnsAt_keyInd_of_enc hLen hCan⟩)
                                o hRes
                            · simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes; trivial
                            · simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes; trivial
  intro o ho
  unfold mprimStage1Abort at ho
  rcases evalPhaseAbort_ki2_support _ _ _ _ ![qPrimR, 0, 0, 0] (le_refl _) rfl rfl rfl o ho with
      hAb | ⟨res, rCaps₁, h0₁, h1₁, h2₁, h3₁, hRes⟩
  · simp only [support_pure, Set.mem_singleton_iff] at hAb; subst hAb; trivial
  · rcases res with _ | ⟨_, c_i⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hRes; subst hRes; trivial
    · exact hLoop oa (qFuel₁, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) cExec (le_refl _)
        h0₁ h1₁ h2₁ h3₁ hSubQB o hRes

end SupportHelpers

/-! ## §2. Snapshot Invariant (`Ki2SnapInv`) & Stage-1/2 Time Formulas -/

section SnapInvAndTime

/-- Per-step uniform 4× potential budget for Stage-1 `handlePreP`. -/
@[expose] def ki2PerPreUnif4 (w n df tPre qk0 qk1 : ℕ) : ℕ :=
  5 * (n + 21 * w + 60) + 39 * tPre + (270 + 8 * df) * max qk0 qk1

/-- Per-kind 4× potential budget for Stage-1 `handlePreP`. -/
@[expose] def ki2PerPreK4 (w n df : ℕ) (R : TwoStageRAMTransducer) (qPreK : Fin 2 → ℕ) (k : Fin 2) : ℕ :=
  5 * (n + 21 * w + 60) + 39 * (R.tPreK.getD k.val 0 + ramKindIO w n) + (270 + 8 * df) * qPreK k

/-- Parametric 4× total time requirement for Stage-1 `kiClose2Prog1` (`≤ 4 * T₁`). -/
@[expose] def ki2Stage1TimeReq4 (w n df qFuel₁ : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) (qInit qCD : ℕ) (qPreK : Fin 2 → ℕ) (subTimeBudget : ℕ) : ℕ :=
  4 * (11 * wordsFor w ramWireMin + 40) + 39 * R.tInit + (270 + 8 * df) * qInit +
    4 * subTimeBudget +
    min (qFuel₁ * ki2PerPreUnif4 w n df R.tPre (qPreK 0) (qPreK 1))
      (counts 0 * ki2PerPreK4 w n df R qPreK 0 + counts 1 * ki2PerPreK4 w n df R qPreK 1) +
    39 * R.tCD + (270 + 8 * df) * qCD + 28 * wordsFor w ramWireMin + 560

/-- Per-step uniform 4× potential budget for Stage-2 `handlePostP`. -/
@[expose] def ki2PerPostUnif4 (w n df tPost qk0 qk1 : ℕ) : ℕ :=
  4 * (n + 21 * w + 60) + 39 * tPost + (270 + 8 * df) * max qk0 qk1

/-- Per-kind 4× potential budget for Stage-2 `handlePostP`. -/
@[expose] def ki2PerPostK4 (w n df : ℕ) (R : TwoStageRAMTransducer) (qPostK : Fin 2 → ℕ) (k : Fin 2) : ℕ :=
  4 * (n + 21 * w + 60) + 39 * (R.tPostK.getD k.val 0 + ramKindIO w n) + (270 + 8 * df) * qPostK k

/-- Parametric 4× total time requirement for Stage-2 `kiClose2Prog2` (`≤ 4 * T₂`). -/
@[expose] def ki2Stage2TimeReq4 (w n df qFuel₂ : ℕ) (counts : Fin 2 → ℕ)
    (R : TwoStageRAMTransducer) (qRes qFin : ℕ) (qPostK : Fin 2 → ℕ) (subTimeBudget : ℕ) : ℕ :=
  4 * (21 * wordsFor w ramWireMin + 64) + 39 * R.tRes + (270 + 8 * df) * qRes +
    4 * subTimeBudget +
    min (qFuel₂ * ki2PerPostUnif4 w n df R.tPost (qPostK 0) (qPostK 1))
      (counts 0 * ki2PerPostK4 w n df R qPostK 0 + counts 1 * ki2PerPostK4 w n df R qPostK 1) +
    34 * wordsFor w ramWireMin + 39 * R.tFin + (270 + 8 * df) * qFin + 700

/-- Raw snapshot invariant produced directly by `kiClose2_stage1_exec` before attaching the
semantic `rCaps 1..3 = 0` and paused-continuation `IsQueryBoundP` support properties. -/
@[expose] def Ki2SnapInvRaw {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {r_A w slotWords : ℕ} (j : Fin 8)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (n qFuel₂ qPrimR qRes qFin Sp₀ : ℕ) (counts qPostK : Fin 2 → ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (sub : KiInnerSub (G := keyIndSpec S) (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (mid : Ki2MidAbort ℓ Pt S R.r) (snap : RAMSnapshot (linkRegs rChain r_A)) : Prop :=
  match mid with
  | .aborted =>
      snap.data.regs regKiMode = 2 ∧
      (∀ a, snap.data.mem a < 2 ^ w) ∧
      (∀ a ∈ snap.touched, a < 15 * bankSz w)
  | .done b _ rCaps snapR =>
      snap.data.regs regKiMode = 0 ∧
      snap.data.regs (sBit j) = (if b then 1 else 0) ∧
      snap.data.regs regKiPrimRem = rCaps 0 ∧
      rCaps 0 ≤ qPrimR ∧
      (∀ i : Fin R.r, snap.data.regs (fR (embStage j hr₀ i)) = snapR.data.regs i) ∧
      (∀ u < bankSz w, snap.data.mem (stageBank w j + u) = snapR.data.mem u) ∧
      RAMDataFits w snapR.data ∧
      (∀ a ∈ snapR.touched, a < bankSz w) ∧
      (∀ a, snap.data.mem a < 2 ^ w) ∧
      (∀ a ∈ snap.touched, a < 15 * bankSz w) ∧
      RAMStage2DoneHaltsByKind ws R w RAMMacros.none qFin (keyIndNIO n) Sp₀ primAnsBudget b snapR
  | .paused kq cont kRem rCaps snapR =>
      snap.data.regs regKiMode = 1 ∧
      snap.data.regs regKiRem0 = kRem 0 ∧
      snap.data.regs regKiRem1 = kRem 1 ∧
      snap.data.regs regKiPrimRem = rCaps 0 ∧
      kRem 0 ≤ counts 0 ∧ kRem 1 ≤ counts 1 ∧ rCaps 0 ≤ qPrimR ∧
      (∀ i : Fin R.r, snap.data.regs (fR (embStage j hr₀ i)) = snapR.data.regs i) ∧
      (∀ u < bankSz w, snap.data.mem (stageBank w j + u) = snapR.data.mem u) ∧
      RAMDataFits w snapR.data ∧
      (∀ a ∈ snapR.touched, a < bankSz w) ∧
      (∀ a, snap.data.mem a < 2 ^ w) ∧
      (∀ a ∈ snap.touched, a < 15 * bankSz w) ∧
      RAMStage2PausedHaltsByKind ws R w RAMMacros.none 2 qFuel₂ kRem qRes qPostK qFin n
        (keyIndNIO n) Sp₀ primAnsBudget kq snapR ∧
      ∃ (bRem : ℕ) (ctx : sub.PausedCtx) (c_up : RAMCfg (linkRegs rChain r_A)),
        sub.pausedInv kq cont bRem ctx c_up ∧
        (∀ rg, IsSavedBelow j.val rg → snap.data.regs rg = c_up.data.regs rg) ∧
        (∀ u < 1 + wordsFor w ramWireMin,
          snap.data.mem (kiBank0BakSlot w slotWords + u) = c_up.data.mem u) ∧
        (∀ a, 1 + wordsFor w ramWireMin ≤ a → IsSavedMemBelow w slotWords j.val a →
          snap.data.mem a = c_up.data.mem a)

/-- Complete Stage-1 → Stage-2 machine snapshot invariant (`Ki2SnapInv`): `Ki2SnapInvRaw` plus the
semantic `rCaps 1..3 = 0` and paused-continuation `MPrimGA` query bound `cExec`. -/
@[expose] def Ki2SnapInv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {r_A w slotWords : ℕ} (j : Fin 8)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (n qFuel₂ qPrimR cExec qRes qFin Sp₀ : ℕ) (counts qPostK : Fin 2 → ℕ)
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (sub : KiInnerSub (G := keyIndSpec S) (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (mid : Ki2MidAbort ℓ Pt S R.r) (snap : RAMSnapshot (linkRegs rChain r_A)) : Prop :=
  Ki2SnapInvRaw j R hr₀ n qFuel₂ qPrimR qRes qFin Sp₀ counts qPostK ws sub mid snap ∧
  match mid with
  | .aborted => True
  | .done _ _ rCaps _ => rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0
  | .paused kq cont _ rCaps _ =>
      (rCaps 1 = 0 ∧ rCaps 2 = 0 ∧ rCaps 3 = 0) ∧
      ∀ a : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => n) kq a },
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
              (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (cont a.1))
          (fun q => q matches .inr (.inl _)) cExec

end SnapInvAndTime

/-! ## §2.5. Shared Stage-1/Stage-2 Execution Helpers -/

local macro "ki2l_reg_val" : tactic =>
  `(tactic| (
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or,
      regZero, regOne, regW, regBank, regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen,
      regTmp1, regTmp2, regTmp3, regCur, regSrcB, regPaused,
      regKiFuel, regKiRem0, regKiRem1, regKiPrimRem, regKiSaveOut, regKiSavePh,
      regKiMode, regKi3, regKiMask, regKiWSub1, sBit, embStage,
      capReg_val, sysReg, fR, fA, rChain, Fin.val_mk]
    first | decide | ((repeat' apply And.intro) <;> omega)))

section SharedStageHelpers

private theorem ki2_saved_of_phase {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256}
    {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}
    (hFr : ∀ rg : Fin (linkRegs rChain r_A),
      rg ≠ regBank → rg ≠ regKiSavePh → rg ≠ regKiPrimRem →
      (∀ cls : Fin 4, rg ≠ capReg cls) → (∀ i : Fin rR, rg ≠ fR (embStage j hr₀ i)) →
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regCur,
        regPaused, regSrcB, regTmp1, regTmp2, regTmp3, regKiSaveOut] : List _) →
      c₂.data.regs rg = c₁.data.regs rg)
    (hj7 : j.val < 7) {rg : Fin (linkRegs rChain r_A)} (hS : IsSavedBelow j.val rg) :
    c₂.data.regs rg = c₁.data.regs rg :=
  kiClose_saved_of_phase (fun rg h1 h2 h3 _ _ h4 h5 h6 => hFr rg h1 h2 h3 h4 h5 h6) hj7 hS

private theorem ki2_fR_of_phase {r_A rR : ℕ} {j : Fin 8} {hr₀ : rR ≤ 256}
    {c₁ c₂ : RAMCfg (linkRegs rChain r_A)}
    (hFr : ∀ rg : Fin (linkRegs rChain r_A),
      rg ≠ regBank → rg ≠ regKiSavePh → rg ≠ regKiPrimRem →
      (∀ cls : Fin 4, rg ≠ capReg cls) → (∀ i : Fin rR, rg ≠ fR (embStage j hr₀ i)) →
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regOutPtr, regOutLen, regCur,
        regPaused, regSrcB, regTmp1, regTmp2, regTmp3, regKiSaveOut] : List _) →
      c₂.data.regs rg = c₁.data.regs rg)
    (m : ℕ) (hm : m < rChain) (h3 : m ≠ 103) (h6 : m ≠ 106) (h7 : m ≠ 107) (hLt : m < 128) :
    c₂.data.regs (fR ⟨m, hm⟩) = c₁.data.regs (fR ⟨m, hm⟩) :=
  hFr (fR ⟨m, hm⟩) (reg_ne_of_val (by ki2l_reg_val)) (reg_ne_of_val (by ki2l_reg_val))
    (reg_ne_of_val (by ki2l_reg_val)) (fun cls => reg_ne_of_val (by ki2l_reg_val))
    (fun i => reg_ne_of_val (by ki2l_reg_val)) (reg_not_mem_of_val (by ki2l_reg_val))

end SharedStageHelpers

/-! ## §3. Stage-1 Execution Coupling (`kiClose2_stage1_exec`) -/

section Stage1Exec

set_option maxHeartbeats 1600000 in
/-- **Stage-1 execution coupling (`kiClose2_stage1_exec`):**
for ANY `x₁` with `(BitCodec.encode x₁).length ≤ ramWireMin` and ANY `KiInnerSub` (depth `j.val < 7`)
with `sub.aInLen = 0`, `kiClose2Prog1` halts cleanly on EVERY `supportAnsAt` branch within `T₁`
steps and `< 15 * bankSz w` addresses, emits a valid `Bytes`-decodable bitstring agreeing with
`mprimStage1Abort`, and leaves a snapshot satisfying `Ki2SnapInv`! -/
theorem kiClose2_stage1_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {r_A w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    {n qFuel₁ qFuel₂ cExec qInit qCD qRes qFin qPrimR Sp₀ T₁ : ℕ}
    {counts qPreK qPostK : Fin 2 → ℕ}
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (hGame : ws.game = keyIndGame S)
    (hCIn₁ : ∀ x : Bytes × Bytes, ws.cIn₁.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b])
    (hCCh : ∀ bs, ws.cCh.decode bs = BitCodec.decode (α := Bytes) bs)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (hLenPreK : R.tPreK.length = 2)
    (sub : KiInnerSub (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hAInLen : sub.aInLen = 0)
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (sub.comp ()))
      (fun q => q matches .inr (.inl _)) cExec)
    (hChain : RAMStage1ChainHaltsByKind ws R w RAMMacros.none 2 qFuel₁ qFuel₂ counts
      qInit qCD qRes qFin qPreK qPostK n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget (fun _ => True))
    (hInBank : 1 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    (hSlotN : wordsFor w n ≤ slotWords)
    (hSp0 : Sp₀ ≤ bankSz w)
    (hnMin : ramWireMin ≤ n)
    (hFitN : Fits w n) (hFitQF1 : Fits w qFuel₁)
    (hFitC0 : Fits w (counts 0)) (hFitC1 : Fits w (counts 1))
    (hFitP : Fits w qPrimR) (hFitCap0 : Fits w (qPrimR + cExec)) (hFitCap1 : Fits w cExec)
    (hSubCallFit : Fits w sub.numCallers)
    (hTInitBank : R.tInit ≤ bankSz w)
    (hTPreBank : ∀ k : Fin 2, 0 < counts k → min R.tPre (R.tPreK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTCDBank : R.tCD ≤ bankSz w)
    (hWTInit : w * R.tInit + 1 < 2 ^ w)
    (hWTPre : ∀ k : Fin 2, 0 < counts k → w * min R.tPre (R.tPreK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTCD : w * R.tCD + 1 < 2 ^ w)
    (hSitesI : (advQuerySitesAux 0 R.initP).length < 2 ^ w)
    (hSitesP : (advQuerySitesAux 0 R.handlePreP).length < 2 ^ w)
    (hSitesC : (advQuerySitesAux 0 R.chDoneP).length < 2 ^ w)
    {df : ℕ}
    (hDfI : advDispFuel (advQuerySitesAux 0 R.initP).length ≤ df)
    (hDfP : advDispFuel (advQuerySitesAux 0 R.handlePreP).length ≤ df)
    (hDfC : advDispFuel (advQuerySitesAux 0 R.chDoneP).length ≤ df)
    (hTime : ki2Stage1TimeReq4 w n df qFuel₁ counts R qInit qCD qPreK sub.timeBudget ≤ 4 * T₁)
    (x₁ : Bytes × Bytes) (hX₁Len : (BitCodec.encode x₁).length ≤ ramWireMin)
    {c₀ : RAMCfg (linkRegs rChain r_A)}
    (hLoad : ramLoad w (RAMSnapshot.empty (linkRegs rChain r_A)) (BitCodec.encode x₁) = some c₀) :
    let p₁ := kiClose2Prog1 w slotWords j R hr₀ sub.codeLen sub.entryOff sub.qRetOff sub.numCallers
      sub.mkCode sub.mkRetTargets n qFuel₁ (counts 0) (counts 1) qPrimR cExec
    CoupPure
      (fun o_L o_sem =>
        ∃ (outBits : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (ch' : Bytes) (rem : List Bool),
          o_L = some (outBits, c_end) ∧
          c_end.time ≤ T₁ ∧
          (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
          BitCodec.decode (α := Bytes) outBits = some (ch', rem) ∧
          (∀ ch, o_sem.1 = some ch → ch' = ch) ∧
          Ki2SnapInv j R hr₀ n qFuel₂ qPrimR cExec qRes qFin Sp₀ counts qPostK ws sub
            o_sem.2 ⟨c_end.data, c_end.touched⟩)
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c₀))
      (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] (sub.comp ()) x₁) := by
  intro p₁
  let L : KiClose2Layout1 r_A w j R hr₀ sub.codeLen sub.numCallers := {}
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq; have hj8 := j.isLt
  have hnGe1 : 1 ≤ n := by unfold ramWireMin at hnMin; omega
  have hStageEnd : stageBank w j + bankSz w ≤ 12 * bankSz w := by
    have hM : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hM; exact hM
  let RelRaw : Option (List Bool × RAMCfg (linkRegs rChain r_A)) →
      (Option Bytes × Ki2MidAbort ℓ Pt S R.r) → Prop :=
    fun o_L o_sem =>
      ∃ (outBits : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (ch' : Bytes) (rem : List Bool),
        o_L = some (outBits, c_end) ∧ c_end.time ≤ T₁ ∧ (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
        BitCodec.decode (α := Bytes) outBits = some (ch', rem) ∧
        (∀ ch, o_sem.1 = some ch → ch' = ch) ∧
        Ki2SnapInvRaw j R hr₀ n qFuel₂ qPrimR qRes qFin Sp₀ counts qPostK ws sub
          o_sem.2 ⟨c_end.data, c_end.touched⟩
  have hSegs := kiClose2Prog1_segments (r_A := r_A) (w := w) (slotWords := slotWords) j R hr₀
    sub.codeLen sub.entryOff sub.qRetOff sub.numCallers sub.mkCode sub.mkRetTargets
    sub.hRetLen sub.hCodeLen n qFuel₁ (counts 0) (counts 1) qPrimR cExec
  dsimp only at hSegs
  obtain ⟨hPBoot, hPSeg0, hPD0, hPHub, hPRouter, hPShl, hPPrep1, hPD1, hPShr, hPRetPh,
    hPAbort, hPKiBoot, hPSub, hPInitU, hPInitEx, hPHFuel, hPHKind, hPHLoadGQ, hPHSet,
    hPHandU, hPHEx, hPDE1, hPDE2, hPDDef, hPLCD1, hPLCD2, hPCDU, hPCDEx⟩ := hSegs
  have hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_ab → c_ab.pc = L.abortPC → c_ab.data.regs regKiMode = 2 →
      c_ab.time + 5 ≤ T₁ →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) RelRaw caps
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_ab))
        (pure (none, Ki2MidAbort.aborted)) := fun caps c_ab hGAb hpcAb hModeAb hTAb => by
    obtain ⟨c_end, hExAb, htEnd, _, hTcEnd, hMemEnd, hFrEnd⟩ :=
      kiAbortCode_exec (spec := MPrimGA ℓ Pt) G_geom (le_refl 1) (by decide) hPAbort c_ab hpcAb hGAb hTAb
    rw [hExAb, simulateQ_pure]
    exact CoupPureQB4.pure ⟨[false], c_end, [], [], rfl, by omega, hTcEnd, by decide,
      (fun _ h => by cases h),
      ⟨(hFrEnd regKiMode (sysReg_ne_fR _ _ _).symm (sysReg_ne_fR _ _ _).symm).trans hModeAb,
       fun a => by rw [hMemEnd]; by_cases ha : a = kiAbortSlot w slotWords
                   · subst ha; rw [Function.update_self]; exact Nat.two_pow_pos w
                   · rw [Function.update_of_ne ha]; exact hGAb.hMemFits a,
       hTcEnd⟩⟩
  have hHubCtx := kiClose_hubCtx_mk (by decide) (T := T₁) G_geom (sub.hRetLen L.subBasePC) hSubCallFit hPD0 hPHub
  let cdRes4 := 39 * R.tCD + (270 + 8 * df) * qCD + 28 * wordsFor w ramWireMin + 280
  let remPot4 : ℕ → (Fin 2 → ℕ) → ℕ := fun fuel kRem =>
    min (fuel * ki2PerPreUnif4 w n df R.tPre (qPreK 0) (qPreK 1))
      (kRem 0 * ki2PerPreK4 w n df R qPreK 0 + kRem 1 * ki2PerPreK4 w n df R qPreK 1)
  let parentReserve : Ki2LoopState R.r → ℕ := fun st => (remPot4 st.1 st.2.1 + cdRes4 + 3) / 4
  let Ki2ParentInv1 : Ki2LoopState R.r → RAMCfg (linkRegs rChain r_A) → Prop := fun st c =>
    c.data.regs regKi3 = 3 ∧ c.data.regs regKiWSub1 = w - 1 ∧
    c.data.regs regKiMask = 2 ^ (w - 1) - 1 ∧ c.data.regs regKiMode = 2 ∧
    c.data.regs regKiFuel = st.1 ∧ c.data.regs regKiRem0 = st.2.1 0 ∧
    c.data.regs regKiRem1 = st.2.1 1 ∧ c.data.regs regKiPrimRem = st.2.2.1 0 ∧
    st.1 ≤ qFuel₁ ∧ st.2.1 0 ≤ counts 0 ∧ st.2.1 1 ≤ counts 1 ∧ st.2.2.1 0 ≤ qPrimR ∧
    (∀ i : Fin R.r, c.data.regs (fR (embStage j hr₀ i)) = st.2.2.2.data.regs i) ∧
    (∀ u < bankSz w, c.data.mem (stageBank w j + u) = st.2.2.2.data.mem u) ∧
    (∀ a ∈ st.2.2.2.touched, a < bankSz w) ∧ RAMDataFits w st.2.2.2.data ∧
    RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
      n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget (fun _ => True) st.1 st.2.1 st.2.2.2
  have hParentPres1 : ∀ {st : Ki2LoopState R.r} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
      Ki2ParentInv1 st c₁ →
      (∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
      (∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
      Ki2ParentInv1 st c₂ := by
    intro st c₁ c₂ hP hRg hMm
    obtain ⟨hK3, hW1, hM, hMd, hFl, hR0, hR1, hPR, hFlL, hR0L, hR1L, hPRL,
      hRegs, hMem, hTc, hFits, hLoop⟩ := hP
    have hKi : ∀ (k : Fin 12), c₂.data.regs (fR (r_A := r_A) ⟨100 + k.val, by unfold rChain; omega⟩) =
        c₁.data.regs (fR (r_A := r_A) ⟨100 + k.val, by unfold rChain; omega⟩) :=
      fun k => hRg _ (kiReg_kiSavedAbove (k := 100 + k.val) (by omega) (by omega) (by omega))
    exact ⟨(hKi ⟨9, by decide⟩).trans hK3, (hKi ⟨11, by decide⟩).trans hW1,
      (hKi ⟨10, by decide⟩).trans hM, (hKi ⟨8, by decide⟩).trans hMd,
      (hKi ⟨0, by decide⟩).trans hFl, (hKi ⟨1, by decide⟩).trans hR0,
      (hKi ⟨2, by decide⟩).trans hR1, (hKi ⟨3, by decide⟩).trans hPR,
      hFlL, hR0L, hR1L, hPRL,
      fun i => (hRg _ ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨embStage j hr₀ i, Or.inr (by unfold embStage; dsimp; omega), rfl⟩))),
        (capReg_ne_fR 1 _).symm⟩).trans (hRegs i),
      fun u hu => (hMm (stageBank w j + u) (Or.inl ⟨by unfold stageBank; omega, by unfold stageBank at hStageEnd ⊢; omega⟩)).trans (hMem u hu),
      hTc, hFits, hLoop⟩
  -- Execute `L.loadCDPC` → `R.chDoneP` → `[.const regKiMode 0, .halt regAPtr regALen]`
  have hRunChDone : ∀ (b : Bool) (st : Ki2LoopState R.r) (caps : Fin 4 → ℕ)
      (c_lc : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_lc → Ki2ParentInv1 st c_lc →
      (∀ cls : Fin 4, c_lc.data.regs (capReg cls) = caps cls) →
      c_lc.pc = L.loadCDPC → c_lc.data.regs (sBit j) = (if b then 1 else 0) →
      4 * c_lc.time + 39 * R.tCD + (270 + 8 * df) * qCD + 140 ≤ 4 * T₁ →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) RelRaw caps
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_lc))
        (ki2ChDoneAbort ℓ Pt R w b st) := fun b st caps c_lc hGLC hPLC hCapLC hpcLC hBitLC hTimeLC => by
    obtain ⟨hK3, hW1, hM, hMd, _, _, _, hPR, _, _, _, hPRL, hRegs, hMem, hTc, hFits, hLoop⟩ := hPLC
    have hCDHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.chDoneP R.tCD qCD Sp₀ primAnsBudget
        (fun chBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
          (∃ ch tail, ws.cCh.decode chBits = some (ch, tail) ∧ True) ∧
          RAMStage2DoneHaltsByKind ws R w RAMMacros.none qFin (keyIndNIO n) Sp₀ primAnsBudget b snap')
        st.2.2.2 [b] := by
      have hB : (ws.cAOut.encode b).length ≤ n := by rw [hCAOut b]; simp [hnGe1]
      have h0 := match st.1, hLoop with | 0, h => h b hB | _ + 1, h => h.1 b hB
      rwa [hCAOut b] at h0
    obtain ⟨c3, hs13, hG3, hpc3, hBk3, hPh3, hMem1, ht3, hFr3⟩ :=
      kiClose_loadBoolAndSetPh2_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j G_geom hPLCD1 hPLCD2
        (by dsimp [L]) st.2.2.2 b c_lc hpcLC hGLC hBitLC hMem (by omega)
    have hMd3 : c3.data.regs regKiMode = 2 := (hFr3 regKiMode (reg_not_mem_of_val (by ki2l_reg_val))).trans hMd
    have hBit3 : c3.data.regs (sBit j) = if b then 1 else 0 :=
      (hFr3 (sBit j) (reg_not_mem_of_val (by ki2l_reg_val))).trans hBitLC
    rw [hs13]; unfold ki2ChDoneAbort
    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₁)
      j G_geom hr₀ (p := p₁) L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC
      L.initPC L.handlePrePC L.chDonePC R.initP R.handlePreP R.chDoneP
      2 R.chDoneP L.chDonePC L.chDoneExitPC R.tCD qCD Sp₀ df 100
      (fun chBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
        (∃ ch tail, ws.cCh.decode chBits = some (ch, tail) ∧ True) ∧
        RAMStage2DoneHaltsByKind ws R w RAMMacros.none qFin (keyIndNIO n) Sp₀ primAnsBudget b snap')
      RelRaw (pure (none, Ki2MidAbort.aborted))
      (fun chBits c_end rCaps' => pure (some (decodeOrDefault [] chBits),
        Ki2MidAbort.done b st.2.1 rCaps' ⟨c_end.data, c_end.touched⟩))
      (fun _ => pure (none, Ki2MidAbort.aborted)) rfl rfl rfl
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩
      hDfC hSitesC hTCDBank hWTCD (by omega)
      hPCDU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh
      st.2.2.2 [b] st.2.2.1 caps c3
      (fun caps_a c_ab hGA hpcA hMdA hTA => hAbortCoup caps_a c_ab hGA hpcA (hMdA.trans hMd3) hTA)
      hFits (by unfold Fits; simp only [List.length_singleton]
                exact lt_of_lt_of_le (by decide : 1 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64))
      (by rw [packBits_length hw0, List.length_singleton]
          have hW1' : wordsFor w 1 = 1 := by
            unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            exact Nat.div_self hw0
          have := G_geom.bank_ge_four; omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0)
      hCDHalt hG3 hpc3 hBk3
      ((hFr3 regKi3 (reg_not_mem_of_val (by ki2l_reg_val))).trans hK3)
      ((hFr3 regKiWSub1 (reg_not_mem_of_val (by ki2l_reg_val))).trans hW1)
      ((hFr3 regKiMask (reg_not_mem_of_val (by ki2l_reg_val))).trans hM)
      hPh3
      ((hFr3 regKiPrimRem (reg_not_mem_of_val (by ki2l_reg_val))).trans hPR)
      (by unfold Fits at hFitP ⊢; omega)
      (fun cls => (hFr3 (capReg cls) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hCapLC cls))
      (fun i => (hFr3 (fR (embStage j hr₀ i)) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hRegs i))
      hMem1 (by omega)
      (fun chBits c₀' rCaps' caps' c_ex hPostEx _ _ hTcEx hFitsEx _ hGEx hpcEx _ _ _ _
          hPREx hPRLe _ hALEx hAPGe hAPEnd hUnpEx hRegsEx hMemEx hFrEx _ hTimeEx => by
        have hpM0 := hPCDEx 0 (by simp); simp only [Nat.add_zero] at hpM0; have hpH := hPCDEx 1 (by simp)
        let c_m : RAMCfg (linkRegs rChain r_A) :=
          ⟨L.chDoneExitPC + 1, c_ex.data.set regKiMode 0, c_ex.time + 1, c_ex.queries, c_ex.touched⟩
        have hsM : ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_ex = ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_m := by
          simpa [c_m, hpcEx] using exec_const (spec := MPrimGA ℓ Pt) (w := w) (maxTime := T₁)
            c_ex (by rw [hpcEx]; exact hpM0) (by unfold Fits; exact Nat.two_pow_pos w) (by omega)
        have hFrM : ∀ rg, rg ≠ regKiMode → c_m.data.regs rg = c_ex.data.regs rg :=
          fun rg h => by simp [c_m, RAMData.set, Function.update_of_ne h]
        have hGM : GlobalStateInv w c_m := mkGInv_frame_caps (W := [regKiMode]) hGEx
          (fun rg h => hFrM rg (by simpa using h)) (reg_not_mem_of_val (by ki2l_reg_val))
          (reg_not_mem_of_val (by ki2l_reg_val)) (reg_not_mem_of_val (by ki2l_reg_val))
          (fun cls => reg_not_mem_of_val (by ki2l_reg_val)) hGEx.hMemFits hGEx.hTouched
        obtain ⟨cEnd, hsH, hDataEnd, hHaltTime, hTcEnd⟩ :=
          kiClose_haltRegAPtr_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j G_geom (c_ex := c_m) hpH hGM
            ((hFrM regALen (reg_ne_of_val (by ki2l_reg_val))).trans hALEx)
            (by rw [hFrM regAPtr (reg_ne_of_val (by ki2l_reg_val))]; exact hAPEnd)
            (by change unpackWords w c_ex.data.mem _ _ = _; rw [hFrM regAPtr (reg_ne_of_val (by ki2l_reg_val))]; exact hUnpEx)
            (by dsimp [c_m]; omega)
        rw [hsM, hsH, simulateQ_pure]
        obtain ⟨ch', rem, hDecCh, _⟩ := hPostEx.2.1; rw [hCCh] at hDecCh
        refine CoupPureQB4.pure ⟨chBits, cEnd, ch', rem, rfl, hHaltTime, hTcEnd, hDecCh,
          (fun ch hEq => by injection hEq with hEq'; rw [← hEq']; unfold decodeOrDefault; rw [hDecCh]),
          by rw [hDataEnd]; simp [c_m, RAMData.set], ?_, ?_, le_trans hPRLe hPRL, ?_,
          by rw [hDataEnd]; exact hMemEx, hFitsEx, hTcEx, by rw [hDataEnd]; exact hGEx.hMemFits, hTcEnd, hPostEx.2.2⟩
        · rw [hDataEnd, hFrM (sBit j) (reg_ne_of_val (by ki2l_reg_val))]
          exact (ki2_fR_of_phase hFrEx (16 + 12 * j.val + 7) (by unfold rChain; omega)
            (by omega) (by omega) (by omega) (by omega)).trans hBit3
        · rw [hDataEnd, hFrM regKiPrimRem (reg_ne_of_val (by ki2l_reg_val))]; exact hPREx
        · intro i; rw [hDataEnd, hFrM (fR (embStage j hr₀ i)) (reg_ne_of_val (by ki2l_reg_val))]; exact hRegsEx i)
    convert hRes using 2; funext res _; cases res <;> rfl
  -- Stage-1 boot → `R.initP` → `sub.execStart`
  have hBoot := ki2Boot1_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j G_geom
    hPBoot hPSeg0 hPKiBoot hFitQF1 hFitC0 hFitC1 hFitP hFitCap0 hFitCap1
    hInBank hX₁Len hLoad (by unfold ki2Stage1TimeReq4 at hTime; omega)
  obtain ⟨c_init, hsBoot, hGInit, hpcInit, _, htInit, hK3I, hW1I, hMI, hFlI, hR0I, hR1I,
    hPRI, hMdI, hBkI, hPhI, hCapI, hFA0, hFR0, hMemI, hMemOutI⟩ := hBoot
  have hInitHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.initP R.tInit qInit Sp₀ primAnsBudget
      (fun outBits snap₀ => (∀ a ∈ snap₀.touched, a < Sp₀) ∧
        (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
        RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
          n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget (fun _ => True) qFuel₁ counts snap₀)
      (RAMSnapshot.empty R.r) (BitCodec.encode x₁) := by
    have h0 := hChain x₁ (by rw [hCIn₁ x₁]; exact le_trans hX₁Len (by unfold keyIndNIO; omega))
    rwa [hCIn₁ x₁] at h0
  have hCoupRaw : CoupPure RelRaw
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c₀))
      (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] (sub.comp ()) x₁) := by
    refine (?_ : CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) RelRaw
        ![qPrimR + cExec, cExec, 0, 0]
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c₀))
        (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] (sub.comp ()) x₁))
      (isQueryBoundP_mprimStage1Abort ℓ Pt R w n qFuel₁ cExec counts qPrimR (sub.comp ()) x₁ hSubQB)
    rw [hsBoot]; unfold mprimStage1Abort
    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₁)
      j G_geom hr₀ (p := p₁) L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC
      L.initPC L.handlePrePC L.chDonePC R.initP R.handlePreP R.chDoneP
      0 R.initP L.initPC L.initExitPC R.tInit qInit Sp₀ df
      (4 * sub.timeBudget + 4 * parentReserve (qFuel₁, counts, ![qPrimR, 0, 0, 0], RAMSnapshot.empty R.r) + 100)
      (fun outBits snap₀ => (∀ a ∈ snap₀.touched, a < Sp₀) ∧
        (∃ a tail, ws.cAIn.decode outBits = some (a, tail)) ∧
        RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin qPreK qPostK
          n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget (fun _ => True) qFuel₁ counts snap₀)
      RelRaw (pure (none, Ki2MidAbort.aborted))
      (fun _ c_i rCaps₁ => kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim
        (ki2PreStepAbort ℓ Pt R w n) (ki2ChDoneAbort ℓ Pt R w) (sub.comp ())
        (qFuel₁, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩))
      (fun _ => pure (none, Ki2MidAbort.aborted)) rfl rfl rfl
      ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      hDfI hSitesI hTInitBank hWTInit (by omega)
      hPInitU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh
      (RAMSnapshot.empty R.r) (BitCodec.encode x₁) ![qPrimR, 0, 0, 0]
      ![qPrimR + cExec, cExec, 0, 0] c_init
      (fun caps_a c_ab hGA hpcA hMdA hTA => hAbortCoup caps_a c_ab hGA hpcA (hMdA.trans hMdI) hTA)
      (ramDataFits_empty w R.r)
      (by unfold Fits; have h64 : ramWireMin < 2 ^ 64 := by unfold ramWireMin; decide
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw64; omega)
      (by rw [packBits_length hw0]; have := wordsFor_mono w hX₁Len; omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0)
      hInitHalt hGInit hpcInit hBkI hK3I hW1I hMI hPhI hPRI hFitP hCapI
      (fun i => hFR0 (embStage j hr₀ i) (by unfold embStage; dsimp; omega)) hMemI
      (by dsimp [parentReserve, remPot4, cdRes4]; unfold ki2Stage1TimeReq4 at hTime; omega)
      (fun _ c_i rCaps₁ caps₁ c_ex0 hPost0 _ _ hTcI0 hFitsI0 _ hGEx0 hpcEx0 _ hK3_0 hW1_0 hM_0
          hPR_0 hLeR0 hCap0 _ _ _ _ hRegs0 hMem0 hFr0 hMemOut0 hTime0 => by
        have hpJmp := hPInitEx 0 (by simp); simp only [Nat.add_zero] at hpJmp
        let c_sub : RAMCfg (linkRegs rChain r_A) :=
          ⟨L.subBasePC + sub.entryOff, c_ex0.data, c_ex0.time + 1, c_ex0.queries, c_ex0.touched⟩
        have hsJmp : ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_ex0 =
            ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c_sub := by
          simpa [c_sub, hpcEx0] using exec_jump (spec := MPrimGA ℓ Pt) (w := w) (maxTime := T₁)
            c_ex0 (by rw [hpcEx0]; exact hpJmp) (by omega)
        rw [hsJmp]
        have hSubInitBelow : InitBelow w initP0 j.val c_sub := by
          have hStageLeHub : stageBank w j ≤ hubBuf1Addr w := by
            unfold stageBank hubBuf1Addr; exact Nat.mul_le_mul_right _ (by omega)
          have hBank4Le : 4 * bankSz w ≤ stageBank w j := by
            unfold stageBank; exact Nat.mul_le_mul_right _ (by omega)
          have hMemLow : ∀ a < stageBank w j, c_sub.data.mem a = 0 := fun a ha => by
            change c_ex0.data.mem a = 0; rw [hMemOut0 a (Or.inl ha) (Or.inl (by omega))]
            exact hMemOutI a (Or.inl ha)
          refine ⟨hInitP0 _ _ (fun a ha => hMemLow a (by omega))
            (fun k => (ki2_saved_of_phase hFr0 hj7 (Or.inl ⟨k, rfl⟩)).trans (hFA0 k)),
            fun a _ h2 => hMemLow a (by unfold stageBank; exact h2),
            fun i h1 h2 => (ki2_saved_of_phase hFr0 hj7 (Or.inr ⟨i, Or.inr ⟨h1, h2⟩, rfl⟩)).trans (hFR0 i (by omega))⟩
        have hSubParent0 : Ki2ParentInv1 (qFuel₁, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) c_sub :=
          ⟨hK3_0, hW1_0, hM_0,
            (ki2_fR_of_phase hFr0 108 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMdI,
            (ki2_fR_of_phase hFr0 100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlI,
            (ki2_fR_of_phase hFr0 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR0I,
            (ki2_fR_of_phase hFr0 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR1I,
            hPR_0, le_refl _, le_refl _, le_refl _, hLeR0, hRegs0, hMem0, hTcI0, hFitsI0, hPost0.2.2⟩
        refine sub.execStart (extraRets := []) (p := p₁) (maxTime := T₁)
          (abortPC := L.abortPC) (dPC := L.dPC₀) (faultPC := L.abortPC)
          (basePC := L.subBasePC) (qUpPC := L.handlePreEntryPC) (hDonePC := L.doneEntryPC)
          (modeSpec_twoSum primSpec (sessPrimSpec ℓ Pt) hw0)
          hHubCtx (by simpa using hSubCallFit) (by dsimp only [kiPrimEnv_shcr, L]; exact hPSub)
          RelRaw parentReserve Ki2ParentInv1 hParentPres1
          (ki2PreStepAbort ℓ Pt R w n) (ki2ChDoneAbort ℓ Pt R w)
          -- `hStepGame` at `L.handlePreEntryPC`
          (fun kq cont st caps_u bRem ctx c_up K_after _ hKqFit hGUp hPUp hPausedUp hCapUp
              hpcUp hOPUp hOLUp hUnpUp hTimeUp hRet => by
            rcases st with ⟨fuel, kRem, rCaps, snap⟩
            obtain ⟨hK3u, hW1u, hMu, hMdu, hFlu, hR0u, hR1u, hPRu,
              hFlLu, hR0Lu, hR1Lu, hPRLu, hRegsu, hMemu, hTcu, hFitsu, hLoopu⟩ := hPUp
            cases fuel with
            | zero =>
                dsimp only [ki2PreStepAbort]
                obtain ⟨c_lc, hsLC, hGLC, hpcLC, hBitLC, hMemLC, htLC, hFrLC⟩ :=
                  kiClose_fuel0_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j hPHFuel hPDDef
                    (by dsimp [L]) c_up hGUp hpcUp hFlu (by dsimp [parentReserve, cdRes4] at hTimeUp; omega)
                rw [hsLC]
                exact hRunChDone false (0, kRem, rCaps, snap) caps_u c_lc hGLC
                  ⟨(hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hK3u,
                   (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hW1u,
                   (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hMu,
                   (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hMdu,
                   (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hFlu,
                   (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hR0u,
                   (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hR1u,
                   (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hPRu,
                   hFlLu, hR0Lu, hR1Lu, hPRLu,
                   fun i => (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans (hRegsu i),
                   fun u hu => by rw [hMemLC]; exact hMemu u hu, hTcu, hFitsu, hLoopu⟩
                  (fun cls => (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans (hCapUp cls))
                  hpcLC hBitLC (by dsimp [parentReserve, cdRes4] at hTimeUp; omega)
            | succ fuel' =>
                dsimp only [ki2PreStepAbort]
                have hPref := kiClose_handlePrefix_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) (counts := counts)
                  j G_geom hPHFuel hPHKind hPHLoadGQ hPHSet (by dsimp [L]) hSlotN hFitN hFitQF1 hFitC0 hFitC1
                  hKqFit hFlLu hR0Lu hR1Lu c_up hGUp hpcUp hFlu hR0u hR1u hOPUp hOLUp hUnpUp
                  (by dsimp [parentReserve, cdRes4] at hTimeUp; omega)
                  (fun hPos => by
                    have hPD := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tPre)
                      (tK := R.tPreK) (qK := qPreK) (cF := 5) (fuel' := fuel') (kRem := kRem) hLenPreK hKqFit hPos
                    dsimp [parentReserve, remPot4, cdRes4, ki2PerPreUnif4, ki2PerPreK4] at hTimeUp hPD; omega)
                split_ifs with hKZ
                · simp only [hKZ, ↓reduceIte] at hPref
                  obtain ⟨c_ab, hsAb, hGAb, hpcAb, htAb, hFrAb⟩ := hPref
                  rw [hsAb]
                  exact hAbortCoup caps_u c_ab hGAb hpcAb
                    ((hFrAb regKiMode (reg_not_mem_of_val (by ki2l_reg_val))).trans hMdu)
                    (by dsimp [parentReserve, cdRes4] at hTimeUp; omega)
                · simp only [hKZ, ↓reduceIte] at hPref
                  obtain ⟨c_h, hsH, hGH, hpcH, htH, hBkH, hPhH, hFlH, hR0H, hR1H, hMemH0, hMemOutH0, hFrH0⟩ := hPref
                  let k := keyIndQueryKind kq
                  let kRem' := Function.update kRem k (kRem k - 1)
                  have hPotDrop := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tPre)
                    (tK := R.tPreK) (qK := qPreK) (cF := 5) (fuel' := fuel') (kRem := kRem) hLenPreK hKqFit hKZ
                  have hStepLeU := stepFuel_le_tStep w R.tPre R.tPreK (keyIndGame S) kq
                  have hStepLeK := stepFuel_le_perKind2 R.tPre R.tPreK w n hLenPreK hKqFit
                  have hCntPos : 0 < counts k := by
                    have hkPos' : 0 < kRem k := Nat.pos_of_ne_zero hKZ
                    rcases hk : k with ⟨_ | ⟨_ | _⟩, hkLt⟩
                    · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl
                      rw [h0] at hk; rw [hk] at hkPos'; change 0 < counts 0; exact lt_of_lt_of_le hkPos' hR0Lu
                    · have h1 : (⟨1, hkLt⟩ : Fin 2) = 1 := rfl
                      rw [h1] at hk; rw [hk] at hkPos'; change 0 < counts 1; exact lt_of_lt_of_le hkPos' hR1Lu
                    · omega
                  have hPreHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.handlePreP
                      (stepFuel w R.tPre R.tPreK (keyIndGame S) kq) (qPreK k) Sp₀ primAnsBudget
                      (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
                        match outBits with
                        | true :: chBits =>
                            (∃ ch tail, ws.cCh.decode chBits = some (ch, tail) ∧ True) ∧
                            RAMStage2PausedHaltsByKind ws R w RAMMacros.none 2 qFuel₂ kRem'
                              qRes qPostK qFin n (keyIndNIO n) Sp₀ primAnsBudget kq snap'
                        | false :: respBits =>
                            respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) ∧
                            RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin
                              qPreK qPostK n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget
                              (fun _ => True) fuel' kRem' snap'
                        | [] => False) snap (BitCodec.encode kq) := by
                    have h0 := hLoopu.2 kq k (by rw [hGame]; rfl) (by dsimp only [k]; omega) (by rw [hGame]; exact hKqFit)
                    rwa [hGame] at h0
                  have hMdH0 : c_h.data.regs regKiMode = 2 :=
                    (hFrH0 regKiMode (reg_not_mem_of_val (by ki2l_reg_val))).trans hMdu
                  rw [hsH]
                  have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₁)
                    j G_geom hr₀ (p := p₁) L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC
                    L.initPC L.handlePrePC L.chDonePC R.initP R.handlePreP R.chDoneP
                    1 R.handlePreP L.handlePrePC L.handlePreExitPC
                    (stepFuel w R.tPre R.tPreK (keyIndGame S) kq) (qPreK k) Sp₀ df
                    (4 * bRem + 4 * parentReserve (fuel', kRem', rCaps, snap) + 34 * wordsFor w n + 140)
                    (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
                      match outBits with
                      | true :: chBits =>
                          (∃ ch tail, ws.cCh.decode chBits = some (ch, tail) ∧ True) ∧
                          RAMStage2PausedHaltsByKind ws R w RAMMacros.none 2 qFuel₂ kRem'
                            qRes qPostK qFin n (keyIndNIO n) Sp₀ primAnsBudget kq snap'
                      | false :: respBits =>
                          respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) ∧
                          RAMStage1LoopHaltsByKind ws R w RAMMacros.none 2 qFuel₂ qCD qRes qFin
                            qPreK qPostK n (keyIndNIO n) Sp₀ primAnsBudget primAnsBudget
                            (fun _ => True) fuel' kRem' snap'
                      | [] => False)
                    RelRaw (pure (none, Ki2MidAbort.aborted))
                    (fun outBits c_end rCaps' =>
                      match outBits with
                      | true :: chBits =>
                          pure (some (decodeOrDefault [] chBits),
                            Ki2MidAbort.paused kq cont kRem' rCaps' ⟨c_end.data, c_end.touched⟩)
                      | false :: respBits =>
                          if hLen : respBits.length ≤ n then
                            if hCan : respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) then
                              K_after ⟨(keyIndGame S).decR kq respBits, shortAnsAt_keyInd_of_enc hLen hCan⟩
                                (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩)
                            else pure (none, Ki2MidAbort.aborted)
                          else pure (none, Ki2MidAbort.aborted)
                      | [] => pure (none, Ki2MidAbort.aborted))
                    (fun _ => pure (none, Ki2MidAbort.aborted)) rfl rfl rfl
                    ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩
                    hDfP hSitesP
                    (le_trans (le_min hStepLeU hStepLeK) (hTPreBank k hCntPos))
                    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_min hStepLeU hStepLeK)) 1)
                      (hWTPre k hCntPos)) (by omega)
                    hPHandU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh
                    snap (BitCodec.encode kq) rCaps caps_u c_h
                    (fun caps_a c_ab hGA hpcA hMdA hTA => hAbortCoup caps_a c_ab hGA hpcA (hMdA.trans hMdH0) hTA)
                    hFitsu (by unfold Fits at hFitN ⊢; omega)
                    (by rw [packBits_length hw0]; have := wordsFor_mono w hKqFit
                        have := G_geom.hSlot_fit; have := G_geom.hSlot_lo; omega)
                    (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0)
                    hPreHalt hGH hpcH hBkH
                    ((hFrH0 regKi3 (reg_not_mem_of_val (by ki2l_reg_val))).trans hK3u)
                    ((hFrH0 regKiWSub1 (reg_not_mem_of_val (by ki2l_reg_val))).trans hW1u)
                    ((hFrH0 regKiMask (reg_not_mem_of_val (by ki2l_reg_val))).trans hMu)
                    hPhH ((hFrH0 regKiPrimRem (reg_not_mem_of_val (by ki2l_reg_val))).trans hPRu)
                    (lt_of_le_of_lt hPRLu hFitP)
                    (fun cls => (hFrH0 (capReg cls) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hCapUp cls))
                    (fun i => (hFrH0 (fR (embStage j hr₀ i)) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hRegsu i))
                    (kiClose_stageMem_write j _ hMemH0 hMemu)
                    (by have hW64 : 64 * wordsFor w n ≤ n + w := by
                          have h1 : 64 * wordsFor w n ≤ w * wordsFor w n := Nat.mul_le_mul_right _ hw64
                          have h2 : w * wordsFor w n ≤ n + w - 1 := by
                            unfold wordsFor; simp only [show w ≠ 0 by omega, ↓reduceIte]
                            exact Nat.mul_div_le (n + w - 1) w
                          omega
                        dsimp [parentReserve, remPot4, cdRes4, ki2PerPreUnif4, ki2PerPreK4, kRem', k] at hTimeUp hPotDrop ⊢; omega)
                    (fun outBits c_end rCaps' caps' c_ex hPostH _ _ hTcH hFitsH hFitOutH hGEx hpcEx _
                        hK3H hW1H hMH hPRH hLeRH hCapH hALH hAPGeH hAPEndH hUnpH hRegsH hMemH hFrH hMemOutH hTimeH => by
                      have hMdEx : c_ex.data.regs regKiMode = 2 :=
                        (ki2_fR_of_phase hFrH 108 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hMdH0
                      have hSavedEx_reg : ∀ rg, IsSavedBelow j.val rg → c_ex.data.regs rg = c_up.data.regs rg :=
                        fun rg hS => (ki2_saved_of_phase hFrH hj7 hS).trans (hFrH0 rg (by
                          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                            isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                            isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                            kiReg_ne_isSavedBelow (k := 100) (by omega) (by decide) (by decide) hS,
                            kiReg_ne_isSavedBelow (k := 101) (by omega) (by decide) (by decide) hS,
                            kiReg_ne_isSavedBelow (k := 102) (by omega) (by decide) (by decide) hS,
                            kiReg_ne_isSavedBelow (k := 107) (by omega) (by decide) (by decide) hS⟩))
                      have hSavedEx_mem : ∀ addr, IsSavedMemBelow w slotWords j.val addr →
                          c_ex.data.mem addr = c_up.data.mem addr := fun addr hSM =>
                        (hMemOutH addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)
                          (isSavedMemBelow_not_hub (by omega) hSM)).trans
                          (hMemOutH0 addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM))
                      have hPreEx := ki2PreExit_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) G_geom j
                        hPHEx hInBank hSlotIn hSlotN hFitN c_ex hGEx hpcEx hW1H hFitOutH hALH hAPGeH
                        hAPEndH hUnpH (by
                          cases outBits with
                          | nil => dsimp [parentReserve, cdRes4] at hTimeH; omega
                          | cons hd tl =>
                              cases hd with
                              | true =>
                                  have := wordsFor_mono w (show tl.length ≤ tl.length + 1 by omega)
                                  simp only [List.length_cons] at hTimeH; dsimp [parentReserve, cdRes4] at hTimeH ⊢; omega
                              | false =>
                                  dsimp only; split_ifs with hGt
                                  · dsimp [parentReserve, cdRes4] at hTimeH; omega
                                  · have := wordsFor_mono w (show tl.length ≤ n by omega)
                                    dsimp [parentReserve, cdRes4] at hTimeH; omega)
                      cases outBits with
                      | nil =>
                          obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, _, hMdAb⟩ := hPreEx
                          rw [hsAb]; exact hAbortCoup caps' c_ab hGAb hpcAb (hMdAb.trans hMdEx)
                            (by dsimp [parentReserve, cdRes4] at hTimeH; omega)
                      | cons hd tl =>
                          cases hd with
                          | true =>
                              obtain ⟨cEnd, hsEnd, hMdEnd, hBakEnd, hOutMemEnd, hFitMemEnd, hTcEnd, _, hFrEnd⟩ := hPreEx
                              rw [hsEnd, simulateQ_pure]
                              obtain ⟨ch', rem, hDecCh, _⟩ := hPostH.2.1; rw [hCCh] at hDecCh
                              have hTimeEnd : cEnd.time ≤ T₁ := ramExec_time_le_maxTime (show some (tl, cEnd) ∈ support _ by rw [hsEnd]; simp)
                              refine CoupPureQB4.pure ⟨tl, cEnd, ch', rem, rfl, hTimeEnd, hTcEnd, hDecCh,
                                (fun ch hEq => by injection hEq with hEq'; rw [← hEq']; unfold decodeOrDefault; rw [hDecCh]),
                                hMdEnd,
                                (hFrEnd regKiRem0 (reg_not_mem_of_val (by ki2l_reg_val))).trans
                                  ((ki2_fR_of_phase hFrH 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR0H),
                                (hFrEnd regKiRem1 (reg_not_mem_of_val (by ki2l_reg_val))).trans
                                  ((ki2_fR_of_phase hFrH 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR1H),
                                (hFrEnd regKiPrimRem (reg_not_mem_of_val (by ki2l_reg_val))).trans hPRH,
                                update_sub1_le hR0Lu hR1Lu, update_sub1_le hR0Lu hR1Lu,
                                le_trans hLeRH hPRLu,
                                fun i => (hFrEnd _ (reg_not_mem_of_val (by ki2l_reg_val))).trans (hRegsH i),
                                fun u hu => (hOutMemEnd (stageBank w j + u)
                                  (Or.inl (by unfold kiBank0BakSlot slotBase; omega))
                                  (Or.inl (by unfold hubBuf1Addr; omega))).trans (hMemH u hu),
                                hFitsH, hTcH, hFitMemEnd, hTcEnd, hPostH.2.2,
                                bRem, ctx, c_up, hPausedUp,
                                fun rg hS => (hFrEnd rg (by
                                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                                  exact ⟨kiReg_ne_isSavedBelow (k := 108) (by omega) (by decide) (by decide) hS,
                                    isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                    isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                    isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                    isSavedBelow_ne_sys hS _ _⟩)).trans (hSavedEx_reg rg hS),
                                fun u hu => (hBakEnd u hu).trans (hSavedEx_mem u (Or.inl (by
                                  have := Nat.le_mul_of_pos_left (bankSz w) (show 0 < 4 + j.val by omega); omega))),
                                fun a hGe hSM => by
                                  have hLtBak : a < kiBank0BakSlot w slotWords := by
                                    rcases hSM with h1 | ⟨_, h2⟩
                                    · have := Nat.mul_le_mul_right (bankSz w) (show 4 + j.val ≤ 14 by omega)
                                      unfold kiBank0BakSlot slotBase; omega
                                    · have := Nat.mul_le_mul_right slotWords (show 3 + 3 * j.val ≤ 26 by omega)
                                      unfold slotBase at h2; unfold kiBank0BakSlot slotBase; omega
                                  have hNotHub1 : a < hubBuf1Addr w ∨ hubBuf1Addr w + wordsFor w tl.length ≤ a := by
                                    rcases isSavedMemBelow_not_hub (by omega) hSM with h1 | h2
                                    · exact Or.inl h1
                                    · have := wordsFor_mono w (show tl.length ≤ (true :: tl).length by simp)
                                      unfold hubBuf2Addr at h2; unfold hubBuf1Addr; omega
                                  exact (hOutMemEnd a (Or.inl hLtBak) hNotHub1).trans (hSavedEx_mem a hSM)⟩
                          | false =>
                              by_cases hGt : n < tl.length
                              · simp only [hGt, ↓reduceIte] at hPreEx
                                obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, _, hMdAb⟩ := hPreEx
                                simp only [show ¬ tl.length ≤ n by omega, ↓reduceDIte]
                                rw [hsAb]; exact hAbortCoup caps' c_ab hGAb hpcAb (hMdAb.trans hMdEx)
                                  (by dsimp [parentReserve, cdRes4] at hTimeH; omega)
                              · simp only [hGt, ↓reduceIte] at hPreEx
                                have hLen : tl.length ≤ n := Nat.le_of_not_lt hGt
                                simp only [hLen, eq_true hPostH.2.1, ↓reduceDIte]
                                obtain ⟨cRet, hsRet, hGRet, hpcRet, hAPRet, hALRet, hUnpRet, hMemOutRet,
                                  _, htRet, hFrRet⟩ := hPreEx
                                rw [hsRet]
                                have hPRet : Ki2ParentInv1 (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩) cRet :=
                                  ⟨(hFrRet _ (reg_not_mem_of_val (by ki2l_reg_val))).trans hK3H,
                                   (hFrRet _ (reg_not_mem_of_val (by ki2l_reg_val))).trans hW1H,
                                   (hFrRet _ (reg_not_mem_of_val (by ki2l_reg_val))).trans hMH,
                                   (hFrRet _ (reg_not_mem_of_val (by ki2l_reg_val))).trans hMdEx,
                                   (hFrRet _ (reg_not_mem_of_val (by ki2l_reg_val))).trans
                                     ((ki2_fR_of_phase hFrH 100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlH),
                                   (hFrRet _ (reg_not_mem_of_val (by ki2l_reg_val))).trans
                                     ((ki2_fR_of_phase hFrH 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR0H),
                                   (hFrRet _ (reg_not_mem_of_val (by ki2l_reg_val))).trans
                                     ((ki2_fR_of_phase hFrH 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR1H),
                                   (hFrRet _ (reg_not_mem_of_val (by ki2l_reg_val))).trans hPRH,
                                   by omega, update_sub1_le hR0Lu hR1Lu, update_sub1_le hR0Lu hR1Lu,
                                   le_trans hLeRH hPRLu,
                                   fun i => (hFrRet _ (reg_not_mem_of_val (by ki2l_reg_val))).trans (hRegsH i),
                                   fun u hu => (hMemOutRet (stageBank w j + u)
                                     (Or.inl (by unfold kiInSlot slotBase; omega))).trans (hMemH u hu),
                                   hTcH, hFitsH, hPostH.2.2⟩
                                refine hRet ⟨(keyIndGame S).decR kq tl, shortAnsAt_keyInd_of_enc hLen hPostH.2.1⟩
                                  tl (fuel', kRem', rCaps', ⟨c_end.data, c_end.touched⟩) caps' cRet
                                  (by change BitCodec.encode kq ++ BitCodec.encode ((keyIndGame S).decR kq tl) =
                                        BitCodec.encode kq ++ tl; rw [← hPostH.2.1])
                                  hLen hGRet hPRet
                                  (fun cls => (hFrRet (capReg cls) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hCapH cls))
                                  hpcRet hALRet (by rw [hAPRet]; exact hUnpRet)
                                  (by rw [hAPRet]; unfold kiInSlot slotBase
                                      have := Nat.mul_le_mul_right (bankSz w) (show 4 + j.val ≤ 14 by omega); omega)
                                  (Or.inr ⟨by rw [hAPRet]; unfold kiInSlot slotBase
                                              have := Nat.mul_le_mul_right slotWords (show 4 + 3 * j.val ≤ 24 by omega); omega,
                                    by rw [hAPRet]; unfold kiInSlot slotBase
                                       have := wordsFor_mono w hLen; have := G_geom.hSlot_fit; omega⟩)
                                  (fun rg hS => (hFrRet rg (by
                                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                                    exact ⟨isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                      isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                      isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                      isSavedBelow_ne_sys hS _ _⟩)).trans (hSavedEx_reg rg hS))
                                  (fun addr hSM => (hMemOutRet addr (Or.inl (by
                                    rcases hSM with h1 | ⟨_, h2⟩
                                    · have := Nat.mul_le_mul_right (bankSz w) (show 4 + j.val ≤ 14 by omega)
                                      unfold kiInSlot slotBase; omega
                                    · have := Nat.mul_le_mul_right slotWords (show 3 + 3 * j.val ≤ 24 by omega)
                                      unfold slotBase at h2; unfold kiInSlot slotBase; omega))).trans (hSavedEx_mem addr hSM))
                                  (by have := wordsFor_mono w hLen; dsimp [parentReserve] at hTimeH ⊢; omega))
                  convert hRes using 2; funext res rCaps''; cases res <;> rfl)
          -- `hExit` at `L.doneEntryPC`
          (fun b st caps_d c_done hGDone hPDone hCapDone hpcDone _ hIcoAP hDecB hTimeDone => by
            obtain ⟨c_lc, hsLC, hGLC, hpcLC, hBitLC, hMemLC, htLC, hFrLC⟩ :=
              kiClose_doneExit_exec (spec := MPrimGA ℓ Pt) (maxTime := T₁) j G_geom hPDE1 hPDE2
                c_done hGDone hpcDone hIcoAP hDecB (by dsimp [parentReserve, cdRes4] at hTimeDone; omega)
            obtain ⟨hK3, hW1, hM, hMd, hFl, hR0, hR1, hPR, hFlL, hR0L, hR1L, hPRL,
              hRegs, hMem, hTc, hFits, hLoop⟩ := hPDone
            rw [hsLC]
            exact hRunChDone b st caps_d c_lc hGLC
              ⟨(hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hK3,
               (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hW1,
               (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hM,
               (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hMd,
               (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hFl,
               (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hR0,
               (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hR1,
               (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans hPR,
               hFlL, hR0L, hR1L, hPRL,
               fun i => (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans (hRegs i),
               fun u hu => by rw [hMemLC]; exact hMem u hu, hTc, hFits, hLoop⟩
              (fun cls => (hFrLC _ (reg_ne_of_val (by ki2l_reg_val))).trans (hCapDone cls))
              hpcLC hBitLC (by dsimp [parentReserve, cdRes4] at hTimeDone; omega))
          () (qFuel₁, counts, rCaps₁, ⟨c_i.data, c_i.touched⟩) caps₁ c_sub
          ⟨hGEx0.hZero, hGEx0.hOne, hGEx0.hW, hGEx0.hMemFits, hGEx0.hTouched, hGEx0.hCapsFit⟩
          hSubInitBelow hSubParent0 hCap0 rfl (by rw [hAInLen, unpackWords_zero]; rfl)
          (by dsimp [c_sub, parentReserve] at hTime0 ⊢; omega))
    convert hRes using 2; funext res rCaps₁; cases res <;> rfl
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hCoupRaw
  refine ⟨J, hJ1, hJ2, fun pr hpr => ?_⟩
  obtain ⟨outBits, c_end, ch', rem, hEq1, htE, hTcE, hDecE, hChE, hInvRaw⟩ := hJR pr hpr
  have hMemSem : pr.2 ∈ support (mprimStage1Abort ℓ Pt R w n qFuel₁ counts ![qPrimR, 0, 0, 0] (sub.comp ()) x₁) := by
    rw [← hJ2, support_map]; exact ⟨pr, hpr, rfl⟩
  have hSup := mprimStage1Abort_support_props R w n qFuel₁ cExec qPrimR counts (sub.comp ()) x₁ hSubQB pr.2 hMemSem
  refine ⟨outBits, c_end, ch', rem, hEq1, htE, hTcE, hDecE, hChE, hInvRaw, ?_⟩
  rcases pr with ⟨oL, ⟨chO, midO⟩⟩; dsimp only at hSup ⊢
  rcases midO with _ | ⟨_, _, rCaps, _⟩ | ⟨kq, cont, _, rCaps, _⟩
  · trivial
  · exact ⟨hSup.2.1, hSup.2.2.1, hSup.2.2.2⟩
  · exact ⟨⟨hSup.1.2.1, hSup.1.2.2.1, hSup.1.2.2.2⟩, hSup.2⟩

end Stage1Exec

/-! ## §4. Stage-2 Execution Coupling (`kiClose2_stage2_exec`) -/

section Stage2Exec

set_option maxHeartbeats 1400000 in
/-- **Stage-2 execution coupling (`kiClose2_stage2_exec`):**
from ANY `(midAbort, snap)` satisfying `Ki2SnapInv` and ANY `x₂` with
`(BitCodec.encode x₂).length ≤ ramWireMin`, `kiClose2Prog2` halts cleanly on EVERY `supportAnsAt`
branch within `T₂` steps and `< 15 * bankSz w` addresses, emits a valid `Bytes`-decodable
bitstring, and agrees with `mprimStage2Abort` whenever `mprimStage2Abort` returns `some out`! -/
theorem kiClose2_stage2_exec {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {r_A w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    {n qFuel₂ cExec qRes qFin qPrimR Sp₀ T₂ : ℕ}
    {counts qPostK : Fin 2 → ℕ}
    (ws : TwoStageWireSpec (keyIndSpec S) primSpec primSpec PrimBaseSpec
      (Bytes × Bytes) Bytes (Bytes × Bytes) Unit Bool Bytes)
    (hGame : ws.game = keyIndGame S)
    (hCIn₂ : ∀ x : Bytes × Bytes, ws.cIn₂.encode x = BitCodec.encode x)
    (hCAOut : ∀ b : Bool, ws.cAOut.encode b = [b])
    (hCOut : ∀ bs, ws.cOut.decode bs = BitCodec.decode (α := Bytes) bs)
    (R : TwoStageRAMTransducer) (hr₀ : R.r ≤ 256)
    (hLenPostK : R.tPostK.length = 2)
    (sub : KiInnerSub (G := keyIndSpec S) (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hInBank2 : 2 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    (hSlotN : wordsFor w n ≤ slotWords)
    (hSp0 : Sp₀ ≤ bankSz w)
    (hnMin : ramWireMin ≤ n)
    (hFitN : Fits w n) (hFitQF2 : Fits w qFuel₂)
    (hFitC0 : Fits w (counts 0)) (hFitC1 : Fits w (counts 1))
    (hFitP : Fits w qPrimR) (hFitCap0 : Fits w (qPrimR + cExec)) (hFitCap1 : Fits w cExec)
    (hSubCallFit : Fits w sub.numCallers)
    (hTResBank : R.tRes ≤ bankSz w)
    (hTPostBank : ∀ k : Fin 2, 0 < counts k → min R.tPost (R.tPostK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTFinBank : R.tFin ≤ bankSz w)
    (hWTRes : w * R.tRes + 1 < 2 ^ w)
    (hWTPost : ∀ k : Fin 2, 0 < counts k → w * min R.tPost (R.tPostK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTFin : w * R.tFin + 1 < 2 ^ w)
    (hSitesR : (advQuerySitesAux 0 R.resumeP).length < 2 ^ w)
    (hSitesP : (advQuerySitesAux 0 R.handlePostP).length < 2 ^ w)
    (hSitesF : (advQuerySitesAux 0 R.finishP).length < 2 ^ w)
    {df : ℕ}
    (hDfR : advDispFuel (advQuerySitesAux 0 R.resumeP).length ≤ df)
    (hDfP : advDispFuel (advQuerySitesAux 0 R.handlePostP).length ≤ df)
    (hDfF : advDispFuel (advQuerySitesAux 0 R.finishP).length ≤ df)
    (hTime : ki2Stage2TimeReq4 w n df qFuel₂ counts R qRes qFin qPostK sub.timeBudget ≤ 4 * T₂)
    {mid : Ki2MidAbort ℓ Pt S R.r} {snap : RAMSnapshot (linkRegs rChain r_A)}
    (hInv : Ki2SnapInv j R hr₀ n qFuel₂ qPrimR cExec qRes qFin Sp₀ counts qPostK ws sub mid snap)
    (x₂ : Bytes × Bytes) (hX₂Len : (BitCodec.encode x₂).length ≤ ramWireMin)
    {c₀ : RAMCfg (linkRegs rChain r_A)}
    (hLoad : ramLoad w snap (BitCodec.encode x₂) = some c₀) :
    let p₂ := kiClose2Prog2 w slotWords j R hr₀ sub.codeLen sub.qRetOff sub.numCallers
      sub.mkCode sub.mkRetTargets n qFuel₂ qPrimR cExec
    CoupPure
      (fun o_L o_sem =>
        ∃ (outBits : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (y' : Bytes) (rem : List Bool),
          o_L = some (outBits, c_end) ∧
          c_end.time ≤ T₂ ∧
          (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
          BitCodec.decode (α := Bytes) outBits = some (y', rem) ∧
          (∀ y, o_sem = some y → y' = y))
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (ramExec (spec := MPrimGA ℓ Pt) w p₂ T₂ c₀))
      (mprimStage2Abort ℓ Pt R w n qFuel₂ mid x₂) := by
  intro p₂
  let L : KiClose2Layout2 r_A w j R hr₀ sub.codeLen sub.numCallers := {}
  have hw64 := G_geom.hw_lo; have hw0 : 0 < w := by omega
  have hPow := G_geom.pow_eq; have hj8 := j.isLt
  have hnGe1 : 1 ≤ n := by unfold ramWireMin at hnMin; omega
  have hStageEnd : stageBank w j + bankSz w ≤ 12 * bankSz w := by
    have hM : (4 + j.val + 1) * bankSz w ≤ 12 * bankSz w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hM; exact hM
  let Rel2 : Option (List Bool × RAMCfg (linkRegs rChain r_A)) → Option Bytes → Prop :=
    fun o_L o_sem =>
      ∃ (outBits : List Bool) (c_end : RAMCfg (linkRegs rChain r_A)) (y' : Bytes) (rem : List Bool),
        o_L = some (outBits, c_end) ∧ c_end.time ≤ T₂ ∧ (∀ a ∈ c_end.touched, a < 15 * bankSz w) ∧
        BitCodec.decode (α := Bytes) outBits = some (y', rem) ∧ (∀ y, o_sem = some y → y' = y)
  have hSegs := kiClose2Prog2_segments (r_A := r_A) (w := w) (slotWords := slotWords) j R hr₀
    sub.codeLen sub.qRetOff sub.numCallers sub.mkCode sub.mkRetTargets
    sub.hRetLen sub.hCodeLen n qFuel₂ qPrimR cExec
  dsimp only at hSegs
  obtain ⟨hPBoot, hPSeg0, hPD0, hPHub, hPRouter, hPShl, hPPrep1, hPD1, hPShr, hPRetPh,
    hPAbort, hPKiBoot, hPResU, hPResEx, hPSub, hPHFuel, hPHKind, hPHLoadGQ, hPHSet,
    hPHandU, hPHEx, hPDE1, hPDE2, hPDDef, hPLFin, hPFinU, hPFinEx⟩ := hSegs
  have hAbortCoup : ∀ (caps : Fin 4 → ℕ) (c_ab : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_ab → c_ab.pc = L.abortPC → c_ab.time + 5 ≤ T₂ →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel2 caps
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p₂ T₂ c_ab))
        (pure none) := fun caps c_ab hGAb hpcAb hTAb => by
    obtain ⟨c_end, hExAb, htEnd, _, hTcEnd, _, _⟩ :=
      kiAbortCode_exec (spec := MPrimGA ℓ Pt) G_geom (le_refl 1) (by decide) hPAbort c_ab hpcAb hGAb hTAb
    rw [hExAb, simulateQ_pure]
    exact CoupPureQB4.pure ⟨[false], c_end, [], [], rfl, by omega, hTcEnd, by decide, fun _ h => by cases h⟩
  have hRunLoadFin : ∀ (b : Bool) (rCaps : Fin 4 → ℕ) (snapR : RAMSnapshot R.r)
      (caps : Fin 4 → ℕ) (c_lf : RAMCfg (linkRegs rChain r_A)),
      GlobalStateInv w c_lf → c_lf.pc = L.loadFinPC →
      c_lf.data.regs regKi3 = 3 → c_lf.data.regs regKiWSub1 = w - 1 →
      c_lf.data.regs regKiMask = 2 ^ (w - 1) - 1 → c_lf.data.regs regKiPrimRem = rCaps 0 →
      rCaps 0 ≤ qPrimR → c_lf.data.regs (sBit j) = (if b then 1 else 0) →
      (∀ cls : Fin 4, c_lf.data.regs (capReg cls) = caps cls) →
      (∀ i : Fin R.r, c_lf.data.regs (fR (embStage j hr₀ i)) = snapR.data.regs i) →
      (∀ u < bankSz w, c_lf.data.mem (stageBank w j + u) = snapR.data.mem u) →
      c_lf.data.mem (kiInSlot w slotWords) = (BitCodec.encode x₂).length →
      unpackWords w c_lf.data.mem (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length = BitCodec.encode x₂ →
      RAMDataFits w snapR.data →
      RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp₀ primAnsBudget
        (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
          (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
        snapR (b :: BitCodec.encode x₂) →
      4 * c_lf.time + 34 * wordsFor w ramWireMin + 39 * R.tFin + (270 + 8 * df) * qFin + 220 ≤ 4 * T₂ →
      CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel2 caps
        (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
          (ramExec (spec := MPrimGA ℓ Pt) w p₂ T₂ c_lf))
        (evalPhaseAbort ki2SrcCls (ki2SimSrc ℓ Pt) (pure none)
          (fun res _ => match res with | none => pure none | some (outBits, _) => pure (some (decodeOrDefault [] outBits)))
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget)
            (ramRunPhase (spec := primSpec) w RAMMacros.none R.finishP R.tFin snapR (b :: BitCodec.encode x₂)))
          rCaps) := fun b rCaps snapR caps c_lf hGLF hpcLF hK3 hW1 hM hPR hPRLe hSBit hCapLF hRegs hMem
      hInLen hInBits hFitsR hFinHalt hTimeLF => by
    have hWfX2 := wordsFor_mono w hX₂Len
    obtain ⟨c_f, hsLF, hGF, hpcF, hBkF, hPhF, hMemF, _, htF, hFrF⟩ :=
      ki2LoadFin_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) G_geom j hPLFin hInBank2 hSlotIn
        c_lf hGLF hpcLF hK3 hW1 hM hSBit hX₂Len hInLen hInBits (by omega)
    rw [hsLF]
    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₂)
      j G_geom hr₀ (p := p₂) L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC
      L.resumePC L.handlePostPC L.finPC R.resumeP R.handlePostP R.finishP
      2 R.finishP L.finPC L.finExitPC R.tFin qFin Sp₀ df 100
      (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
        (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
      Rel2 (pure none) (fun outBits _ _ => pure (some (decodeOrDefault [] outBits)))
      (fun _ => pure none) rfl rfl rfl
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩⟩
      hDfF hSitesF hTFinBank hWTFin (by omega)
      hPFinU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh
      snapR (b :: BitCodec.encode x₂) rCaps caps c_f
      (fun caps_a c_ab hGA hpcA _ hTA => hAbortCoup caps_a c_ab hGA hpcA hTA)
      hFitsR (by unfold Fits; simp only [List.length_cons]
                 have h64 : ramWireMin + 1 < 2 ^ 64 := by unfold ramWireMin; decide
                 have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw64; omega)
      (by rw [packBits_length hw0, List.length_cons]
          have := wordsFor_succ hw0 (BitCodec.encode x₂).length
          have := wordsFor_ge hw0 (BitCodec.encode x₂).length; omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0)
      hFinHalt hGF hpcF hBkF
      ((hFrF regKi3 (reg_not_mem_of_val (by ki2l_reg_val))).trans hK3)
      ((hFrF regKiWSub1 (reg_not_mem_of_val (by ki2l_reg_val))).trans hW1)
      ((hFrF regKiMask (reg_not_mem_of_val (by ki2l_reg_val))).trans hM)
      hPhF ((hFrF regKiPrimRem (reg_not_mem_of_val (by ki2l_reg_val))).trans hPR)
      (by unfold Fits at hFitP ⊢; omega)
      (fun cls => (hFrF (capReg cls) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hCapLF cls))
      (fun i => (hFrF (fR (embStage j hr₀ i)) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hRegs i))
      (kiClose_stageMem_writeAt j _ hMemF hMem) (by omega)
      (fun outBits _ _ _ c_ex hPostEx _ _ _ _ _ hGEx hpcEx _ _ _ _ _ _ _
          hALEx hAPGe hAPEnd hUnpEx _ _ _ _ hTimeEx => by
        have hpH := hPFinEx 0 (by simp); simp only [Nat.add_zero] at hpH
        obtain ⟨cEnd, hsH, _, hHaltTime, hTcEnd⟩ :=
          kiClose_haltRegAPtr_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom (by rw [hpcEx]; exact hpH)
            hGEx hALEx hAPEnd hUnpEx (by omega)
        rw [hsH, simulateQ_pure]
        obtain ⟨y', rem, hDecOut⟩ := hPostEx.2; rw [hCOut] at hDecOut
        refine CoupPureQB4.pure ⟨outBits, cEnd, y', rem, rfl, hHaltTime, hTcEnd,
          hDecOut, fun y hEq => by injection hEq with hEq'; rw [← hEq']; unfold decodeOrDefault; rw [hDecOut]⟩)
    convert hRes using 2; funext res _; cases res <;> rfl
  refine (?_ : CoupPureQB4 (fun cls => liftPred (clsPredTwoSum cls)) Rel2
      ![qPrimR + cExec, cExec, 0, 0]
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
        (ramExec (spec := MPrimGA ℓ Pt) w p₂ T₂ c₀))
      (mprimStage2Abort ℓ Pt R w n qFuel₂ mid x₂))
    (isQueryBoundP_mprimStage2Abort ℓ Pt R w n qFuel₂ cExec mid x₂ ![qPrimR + cExec, cExec, 0, 0] (by
      rcases mid with _ | ⟨_, _, rCaps, _⟩ | ⟨kq, cont, _, rCaps, _⟩
      · trivial
      · intro cls; obtain ⟨⟨_, _, _, hPRLe, _⟩, hR1, hR2, hR3⟩ := hInv
        fin_cases cls <;> (simp [hR1, hR2, hR3]; try omega)
      · obtain ⟨⟨_, _, _, _, _, _, hPRLe, _⟩, ⟨hR1, hR2, hR3⟩, hContQB⟩ := hInv
        exact ⟨fun cls => by fin_cases cls <;> (simp [hR1, hR2, hR3]; try omega), hContQB⟩))
  rcases mid with _ | ⟨b, kRem, rCaps, snapR⟩ | ⟨kq, cont, kRem, rCaps, snapR⟩
  · obtain ⟨⟨hMode, hSnapMem, hSnapTc⟩, _⟩ := hInv
    have hBoot := ki2Boot2_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom
      hPBoot hPSeg0 hPKiBoot hFitQF2 hFitCap0 hFitCap1 (by omega) hSlotIn hSnapMem hSnapTc
      hX₂Len hLoad (by unfold ki2Stage2TimeReq4 at hTime; omega)
    rw [hMode] at hBoot; obtain ⟨c_ab, hsBoot, hGAb, hpcAb, _, htAb⟩ := hBoot
    rw [hsBoot]; exact hAbortCoup _ c_ab hGAb hpcAb (by unfold ki2Stage2TimeReq4 at hTime; omega)
  · obtain ⟨⟨hMode, hSBit, hPR, hPRLe, hRegs, hMem, hFitsR, _, hSnapMem, hSnapTc, hDoneH⟩, _⟩ := hInv
    have hBoot := ki2Boot2_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom
      hPBoot hPSeg0 hPKiBoot hFitQF2 hFitCap0 hFitCap1 (by omega) hSlotIn hSnapMem hSnapTc
      hX₂Len hLoad (by unfold ki2Stage2TimeReq4 at hTime; omega)
    rw [hMode] at hBoot
    obtain ⟨c_lf, hsBoot, hGLF, hpcLF, _, htLF, hK3, hW1, hM, _, hCapLF, hInLen, hInBits, hMemPres, hRegPres⟩ := hBoot
    have hFinHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp₀ primAnsBudget
        (fun outBits snap' => (∀ a ∈ snap'.touched, a < Sp₀) ∧
          (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
        snapR (b :: BitCodec.encode x₂) := by
      have h0 := hDoneH x₂ (by rw [hCIn₂ x₂]; exact le_trans hX₂Len (by unfold keyIndNIO; omega))
      rwa [hCAOut b, hCIn₂ x₂, List.singleton_append] at h0
    rw [hsBoot]
    exact hRunLoadFin b rCaps snapR _ c_lf hGLF hpcLF hK3 hW1 hM
      ((hRegPres regKiPrimRem (reg_not_mem_of_val (by ki2l_reg_val))).trans hPR) hPRLe
      ((hRegPres (sBit j) (reg_not_mem_of_val (by ki2l_reg_val))).trans hSBit) hCapLF
      (fun i => (hRegPres (fR (embStage j hr₀ i)) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hRegs i))
      (fun u hu => (hMemPres (stageBank w j + u)
        (by have : 4 * bankSz w ≤ stageBank w j := by unfold stageBank; exact Nat.mul_le_mul_right _ (by omega)
            omega)
        (Or.inl (by unfold kiInSlot slotBase; omega))).trans (hMem u hu))
      hInLen hInBits hFitsR hFinHalt (by unfold ki2Stage2TimeReq4 at hTime; omega)
  · obtain ⟨⟨hMode, hR0, hR1, hPR, hR0Le, hR1Le, hPRLe, hRegs, hMem, hFitsR, _,
      hSnapMem, hSnapTc, hPausedH, bRem, ctx, c_up, hPausedUp, hSavedReg, hBakMem, hSavedMemHi⟩, _⟩ := hInv
    have hBRemLe : bRem ≤ sub.timeBudget := sub.pausedBRem_le hPausedUp
    have hBoot := ki2Boot2_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom
      hPBoot hPSeg0 hPKiBoot hFitQF2 hFitCap0 hFitCap1 (by omega) hSlotIn hSnapMem hSnapTc
      hX₂Len hLoad (by unfold ki2Stage2TimeReq4 at hTime; omega)
    rw [hMode] at hBoot
    obtain ⟨c_res, hsBoot, hGRes, hpcRes0, _, htRes, hK3B, hW1B, hMB, hFlB, hBkB, hPhB, hCapB,
      hInLenB, hInBitsB, hBank0Rest, hStageRest, hMemOutB, hRegPresB⟩ := hBoot
    have hSavedB_reg : ∀ rg, IsSavedBelow j.val rg → c_res.data.regs rg = c_up.data.regs rg := fun rg hS =>
      (hRegPresB rg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
          isSavedBelow_ne_cap hS 0, isSavedBelow_ne_cap hS 1, isSavedBelow_ne_cap hS 2, isSavedBelow_ne_cap hS 3,
          kiReg_ne_isSavedBelow (k := 109) (by omega) (by decide) (by decide) hS,
          kiReg_ne_isSavedBelow (k := 111) (by omega) (by decide) (by decide) hS,
          kiReg_ne_isSavedBelow (k := 110) (by omega) (by decide) (by decide) hS,
          kiReg_ne_isSavedBelow (k := 100) (by omega) (by decide) (by decide) hS,
          isSavedBelow_ne_sys hS _ _,
          kiReg_ne_isSavedBelow (k := 107) (by omega) (by decide) (by decide) hS,
          isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
          isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _⟩)).trans (hSavedReg rg hS)
    have hSavedB_mem : ∀ a, IsSavedMemBelow w slotWords j.val a → c_res.data.mem a = c_up.data.mem a := fun a hSM => by
      by_cases hLo : a < 1 + wordsFor w ramWireMin
      · exact (hBank0Rest a hLo).trans (hBakMem a hLo)
      · have hLtIn : a < kiInSlot w slotWords := by
          rcases hSM with h1 | ⟨_, h2⟩
          · have := Nat.mul_le_mul_right (bankSz w) (show 4 + j.val ≤ 14 by omega); unfold kiInSlot slotBase; omega
          · have := Nat.mul_le_mul_right slotWords (show 3 + 3 * j.val ≤ 24 by omega)
            unfold slotBase at h2; unfold kiInSlot slotBase; omega
        exact (hMemOutB a (by omega) (isSavedMemBelow_not_stageBank j (le_refl _) hSM) (Or.inl hLtIn)).trans
          (hSavedMemHi a (by omega) hSM)
    have hResHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.resumeP R.tRes qRes Sp₀ primAnsBudget
        (fun respBits snap₁ => (∀ a ∈ snap₁.touched, a < Sp₀) ∧
          respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) ∧
          RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp₀ primAnsBudget x₂
            qFuel₂ kRem snap₁)
        snapR (BitCodec.encode x₂) := by
      have h0 := hPausedH x₂ (by rw [hCIn₂ x₂]; exact le_trans hX₂Len (by unfold keyIndNIO; omega))
      simpa only [hGame, hCIn₂] using h0
    have hHubCtx := kiClose_hubCtx_mk (by decide) (T := T₂) G_geom (sub.hRetLen L.subBasePC) hSubCallFit hPD0 hPHub
    let finRes4 := 34 * wordsFor w ramWireMin + 39 * R.tFin + (270 + 8 * df) * qFin + 280
    let remPot4 : ℕ → (Fin 2 → ℕ) → ℕ := fun fuel rem =>
      min (fuel * ki2PerPostUnif4 w n df R.tPost (qPostK 0) (qPostK 1))
        (rem 0 * ki2PerPostK4 w n df R qPostK 0 + rem 1 * ki2PerPostK4 w n df R qPostK 1)
    let parentReserve : Ki2LoopState R.r → ℕ := fun st => (remPot4 st.1 st.2.1 + finRes4 + 3) / 4
    let Ki2ParentInv2 : Ki2LoopState R.r → RAMCfg (linkRegs rChain r_A) → Prop := fun st c =>
      c.data.regs regKi3 = 3 ∧ c.data.regs regKiWSub1 = w - 1 ∧
      c.data.regs regKiMask = 2 ^ (w - 1) - 1 ∧ c.data.regs regKiFuel = st.1 ∧
      c.data.regs regKiRem0 = st.2.1 0 ∧ c.data.regs regKiRem1 = st.2.1 1 ∧
      c.data.regs regKiPrimRem = st.2.2.1 0 ∧
      st.1 ≤ qFuel₂ ∧ st.2.1 0 ≤ counts 0 ∧ st.2.1 1 ≤ counts 1 ∧ st.2.2.1 0 ≤ qPrimR ∧
      (∀ i : Fin R.r, c.data.regs (fR (embStage j hr₀ i)) = st.2.2.2.data.regs i) ∧
      (∀ u < bankSz w, c.data.mem (stageBank w j + u) = st.2.2.2.data.mem u) ∧
      c.data.mem (kiInSlot w slotWords) = (BitCodec.encode x₂).length ∧
      unpackWords w c.data.mem (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length = BitCodec.encode x₂ ∧
      (∀ a ∈ st.2.2.2.touched, a < bankSz w) ∧ RAMDataFits w st.2.2.2.data ∧
      RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp₀ primAnsBudget x₂
        st.1 st.2.1 st.2.2.2
    have hParentPres2 : ∀ {st : Ki2LoopState R.r} {c₁ c₂ : RAMCfg (linkRegs rChain r_A)},
        Ki2ParentInv2 st c₁ →
        (∀ rg, KiSavedAbove j.val rg → c₂.data.regs rg = c₁.data.regs rg) →
        (∀ addr, IsSavedMemAbove w slotWords j.val addr → c₂.data.mem addr = c₁.data.mem addr) →
        Ki2ParentInv2 st c₂ := by
      intro st c₁ c₂ hP hRg hMm
      obtain ⟨hK3, hW1, hM, hFl, hR0', hR1', hPR', hFlL, hR0L, hR1L, hPRL,
        hRegs', hMem', hInLen', hInBits', hTc', hFits', hLoop'⟩ := hP
      have hKi : ∀ (k : Fin 12), c₂.data.regs (fR (r_A := r_A) ⟨100 + k.val, by unfold rChain; omega⟩) =
          c₁.data.regs (fR (r_A := r_A) ⟨100 + k.val, by unfold rChain; omega⟩) :=
        fun k => hRg _ (kiReg_kiSavedAbove (k := 100 + k.val) (by omega) (by omega) (by omega))
      have hInSlotAbove : ∀ u < 1 + wordsFor w (BitCodec.encode x₂).length,
          IsSavedMemAbove w slotWords j.val (kiInSlot w slotWords + u) := fun u hu => by
        right; right; have := Nat.mul_le_mul_right slotWords (show 4 + 3 * j.val ≤ 24 by omega)
        have := wordsFor_mono w hX₂Len; have := G_geom.hSlot_fit; unfold kiInSlot slotBase; omega
      exact ⟨(hKi ⟨9, by decide⟩).trans hK3, (hKi ⟨11, by decide⟩).trans hW1,
        (hKi ⟨10, by decide⟩).trans hM, (hKi ⟨0, by decide⟩).trans hFl,
        (hKi ⟨1, by decide⟩).trans hR0', (hKi ⟨2, by decide⟩).trans hR1',
        (hKi ⟨3, by decide⟩).trans hPR', hFlL, hR0L, hR1L, hPRL,
        fun i => (hRg _ ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨embStage j hr₀ i, Or.inr (by unfold embStage; dsimp; omega), rfl⟩))),
          (capReg_ne_fR 1 _).symm⟩).trans (hRegs' i),
        fun u hu => (hMm (stageBank w j + u) (Or.inl ⟨by unfold stageBank; omega, by unfold stageBank at hStageEnd ⊢; omega⟩)).trans (hMem' u hu),
        (hMm (kiInSlot w slotWords) (by simpa using hInSlotAbove 0 (by omega))).trans hInLen',
        (unpackWords_congr w (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length fun u hu =>
          hMm (kiInSlot w slotWords + 1 + u) (by simpa [Nat.add_assoc] using hInSlotAbove (1 + u) (by omega))).trans hInBits',
        hTc', hFits', hLoop'⟩
    rw [hsBoot]; dsimp only [mprimStage2Abort]
    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₂)
      j G_geom hr₀ (p := p₂) L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC
      L.resumePC L.handlePostPC L.finPC R.resumeP R.handlePostP R.finishP
      0 R.resumeP L.resumePC L.resumeExitPC R.tRes qRes Sp₀ df
      (4 * bRem + 4 * parentReserve (qFuel₂, kRem, rCaps, snapR) + 120)
      (fun respBits snap₁ => (∀ a ∈ snap₁.touched, a < Sp₀) ∧
        respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) ∧
        RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp₀ primAnsBudget x₂
          qFuel₂ kRem snap₁)
      Rel2 (pure none)
      (fun respBits c_res_end rCaps₁ =>
        if hLen : respBits.length ≤ n then
          if hCan : respBits = BitCodec.encode ((keyIndGame S).decR kq respBits) then
            kiFold (kiPrimEnv_shcr ℓ Pt).simMPrim (ki2PostStepAbort ℓ Pt R w n x₂)
              (ki2FinishAbort ℓ Pt R w x₂) (cont ((keyIndGame S).decR kq respBits))
              (qFuel₂, kRem, rCaps₁, ⟨c_res_end.data, c_res_end.touched⟩)
          else pure none
        else pure none)
      (fun _ => pure none) rfl rfl rfl
      ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      hDfR hSitesR hTResBank hWTRes (by omega)
      hPResU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh
      snapR (BitCodec.encode x₂) rCaps ![qPrimR + cExec, cExec, 0, 0] c_res
      (fun caps_a c_ab hGA hpcA _ hTA => hAbortCoup caps_a c_ab hGA hpcA hTA)
      hFitsR (by unfold Fits; have h64 : ramWireMin < 2 ^ 64 := by unfold ramWireMin; decide
                 have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw64; omega)
      (by rw [packBits_length hw0]; have := wordsFor_mono w hX₂Len; omega)
      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0)
      hResHalt hGRes hpcRes0 hBkB hK3B hW1B hMB hPhB
      ((hRegPresB regKiPrimRem (reg_not_mem_of_val (by ki2l_reg_val))).trans hPR)
      (by unfold Fits at hFitP ⊢; omega) hCapB
      (fun i => (hRegPresB (fR (embStage j hr₀ i)) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hRegs i))
      (kiClose_stageMem_write j _ hStageRest hMem)
      (by dsimp [parentReserve, remPot4, finRes4]
          have := Nat.mul_le_mul_right (ki2PerPostK4 w n df R qPostK 0) hR0Le
          have := Nat.mul_le_mul_right (ki2PerPostK4 w n df R qPostK 1) hR1Le
          have hMinLe : min (qFuel₂ * ki2PerPostUnif4 w n df R.tPost (qPostK 0) (qPostK 1))
              (kRem 0 * ki2PerPostK4 w n df R qPostK 0 + kRem 1 * ki2PerPostK4 w n df R qPostK 1) ≤
              min (qFuel₂ * ki2PerPostUnif4 w n df R.tPost (qPostK 0) (qPostK 1))
              (counts 0 * ki2PerPostK4 w n df R qPostK 0 + counts 1 * ki2PerPostK4 w n df R qPostK 1) :=
            le_min (Nat.min_le_left _ _) (le_trans (Nat.min_le_right _ _) (by omega))
          unfold ki2Stage2TimeReq4 at hTime; omega)
      (fun respBits c_r1 rCaps₁ caps₁ c_ex0 hPostR _ _ hTcR1 hFitsR1 _ hGEx0 hpcEx0 _
          hK3_0 hW1_0 hM_0 hPR_0 hLeR0 hCap0 hAL0 hAPGe0 hAPEnd0 hUnp0 hRegs0 hMem0 hFr0 hMemOut0 hTime0 => by
        have hCLJ := kiClose_checkLenJump_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂)
          hPResEx hFitN c_ex0 hGEx0 hpcEx0 hAL0 (by omega)
        by_cases hLen : respBits.length ≤ n
        · simp only [hLen, ↓reduceIte] at hCLJ
          obtain ⟨cRet0, hsRet0, hGRet0, hpcRet0, hMemRet0, htRet0, hFrRet0⟩ := hCLJ
          simp only [hLen, eq_true hPostR.2.1, ↓reduceDIte]; rw [hsRet0]
          have hInSlotMem0 : ∀ u < 1 + wordsFor w (BitCodec.encode x₂).length,
              cRet0.data.mem (kiInSlot w slotWords + u) = c_res.data.mem (kiInSlot w slotWords + u) := fun u _ => by
            rw [hMemRet0]; exact hMemOut0 (kiInSlot w slotWords + u)
              (Or.inr (by unfold kiInSlot slotBase; omega)) (Or.inr (by unfold kiInSlot slotBase hubBuf2Addr; omega))
          have hPRet0 : Ki2ParentInv2 (qFuel₂, kRem, rCaps₁, ⟨c_r1.data, c_r1.touched⟩) cRet0 :=
            ⟨(hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans hK3_0,
             (hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans hW1_0,
             (hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans hM_0,
             (hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans
               ((ki2_fR_of_phase hFr0 100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlB),
             (hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans
               ((ki2_fR_of_phase hFr0 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                 ((hRegPresB regKiRem0 (reg_not_mem_of_val (by ki2l_reg_val))).trans hR0)),
             (hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans
               ((ki2_fR_of_phase hFr0 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                 ((hRegPresB regKiRem1 (reg_not_mem_of_val (by ki2l_reg_val))).trans hR1)),
             (hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans hPR_0,
             le_refl _, hR0Le, hR1Le, le_trans hLeR0 hPRLe,
             fun i => (hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans (hRegs0 i),
             fun u hu => by rw [hMemRet0]; exact hMem0 u hu,
             (by have h0 := hInSlotMem0 0 (by omega); simp only [Nat.add_zero] at h0; exact h0.trans hInLenB),
             (unpackWords_congr w (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length fun u hu =>
               by simpa [Nat.add_assoc] using hInSlotMem0 (1 + u) (by omega)).trans hInBitsB,
             hTcR1, hFitsR1, hPostR.2.2⟩
          have hPausedRet0 : sub.pausedInv kq cont bRem ctx cRet0 :=
            sub.pausedInv_ext hPausedUp
              (fun rg hS => (hFrRet0 rg (isSavedBelow_ne_sys hS 16 (by decide))).trans
                ((ki2_saved_of_phase hFr0 hj7 hS).trans (hSavedB_reg rg hS)))
              (fun addr hSM => by
                rw [hMemRet0]; exact (hMemOut0 addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)
                  (isSavedMemBelow_not_hub (by omega) hSM)).trans (hSavedB_mem addr hSM))
          refine sub.execResume (extraRets := []) (p := p₂) (maxTime := T₂)
            (abortPC := L.abortPC) (dPC := L.dPC₀) (faultPC := L.abortPC)
            (basePC := L.subBasePC) (qUpPC := L.handlePostEntryPC) (hDonePC := L.doneEntryPC)
            (modeSpec_twoSum primSpec (sessPrimSpec ℓ Pt) hw0)
            hHubCtx (by simpa using hSubCallFit) (by dsimp only [kiPrimEnv_shcr, L]; exact hPSub)
            Rel2 parentReserve Ki2ParentInv2 hParentPres2
            (ki2PostStepAbort ℓ Pt R w n x₂) (ki2FinishAbort ℓ Pt R w x₂)
            -- `hStepGame` at `L.handlePostEntryPC`
            (fun kq' cont' st caps_u bRem' ctx' c_up' K_after _ hKqFit hGUp hPUp _ hCapUp
                hpcUp hOPUp hOLUp hUnpUp hTimeUp hRet => by
              rcases st with ⟨fuel, rem, rCaps', snap'⟩
              obtain ⟨hK3u, hW1u, hMu, hFlu, hR0u, hR1u, hPRu, hFlLu, hR0Lu, hR1Lu, hPRLu,
                hRegsu, hMemu, hInLenu, hInBitsu, hTcu, hFitsu, hLoopu⟩ := hPUp
              cases fuel with
              | zero =>
                  dsimp only [ki2PostStepAbort, ki2FinishAbort]
                  obtain ⟨c_lf, hsLF, hGLF, hpcLF, hBitLF, hMemLF, htLF, hFrLF⟩ :=
                    kiClose_fuel0_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j hPHFuel hPDDef
                      (by dsimp [L]) c_up' hGUp hpcUp hFlu (by dsimp [parentReserve, finRes4] at hTimeUp; omega)
                  have hFinH : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp₀ primAnsBudget
                      (fun outBits snap'' => (∀ a ∈ snap''.touched, a < Sp₀) ∧
                        (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
                      snap' (false :: BitCodec.encode x₂) := by
                    have h0 := hLoopu false (by rw [hCAOut]; simp [hnGe1])
                    rwa [hCAOut, hCIn₂, List.singleton_append] at h0
                  rw [hsLF]
                  exact hRunLoadFin false rCaps' snap' caps_u c_lf hGLF hpcLF
                    ((hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans hK3u)
                    ((hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans hW1u)
                    ((hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans hMu)
                    ((hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans hPRu) hPRLu hBitLF
                    (fun cls => (hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans (hCapUp cls))
                    (fun i => (hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans (hRegsu i))
                    (fun u hu => by rw [hMemLF]; exact hMemu u hu)
                    (by rw [hMemLF]; exact hInLenu) (by rw [hMemLF]; exact hInBitsu) hFitsu hFinH
                    (by dsimp [parentReserve, finRes4] at hTimeUp; omega)
              | succ fuel' =>
                  dsimp only [ki2PostStepAbort]
                  have hPref := kiClose_handlePrefix_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) (counts := counts)
                    j G_geom hPHFuel hPHKind hPHLoadGQ hPHSet (by dsimp [L]) hSlotN hFitN hFitQF2 hFitC0 hFitC1
                    hKqFit hFlLu hR0Lu hR1Lu c_up' hGUp hpcUp hFlu hR0u hR1u hOPUp hOLUp hUnpUp
                    (by dsimp [parentReserve, finRes4] at hTimeUp; omega)
                    (fun hPos => by
                      have hPD := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tPost)
                        (tK := R.tPostK) (qK := qPostK) (cF := 4) (fuel' := fuel') (kRem := rem) hLenPostK hKqFit hPos
                      dsimp [parentReserve, remPot4, finRes4, ki2PerPostUnif4, ki2PerPostK4] at hTimeUp hPD; omega)
                  split_ifs with hKZ
                  · simp only [hKZ, ↓reduceIte] at hPref
                    obtain ⟨c_ab, hsAb, hGAb, hpcAb, htAb, _⟩ := hPref
                    rw [hsAb]; exact hAbortCoup caps_u c_ab hGAb hpcAb
                      (by dsimp [parentReserve, finRes4] at hTimeUp; omega)
                  · simp only [hKZ, ↓reduceIte] at hPref
                    obtain ⟨c_h, hsH, hGH, hpcH, htH, hBkH, hPhH, hFlH, hR0H, hR1H, hMemH0, hMemOutH0, hFrH0⟩ := hPref
                    let k := keyIndQueryKind kq'
                    let rem' := Function.update rem k (rem k - 1)
                    have hPotDrop := kiClose_potDrop (w := w) (n := n) (df := df) (tStep := R.tPost)
                      (tK := R.tPostK) (qK := qPostK) (cF := 4) (fuel' := fuel') (kRem := rem) hLenPostK hKqFit hKZ
                    have hStepLeU := stepFuel_le_tStep w R.tPost R.tPostK (keyIndGame S) kq'
                    have hStepLeK := stepFuel_le_perKind2 R.tPost R.tPostK w n hLenPostK hKqFit
                    have hCntPos : 0 < counts k := by
                      have hkPos' : 0 < rem k := Nat.pos_of_ne_zero hKZ
                      rcases hk : k with ⟨_ | ⟨_ | _⟩, hkLt⟩
                      · have h0 : (⟨0, hkLt⟩ : Fin 2) = 0 := rfl
                        rw [h0] at hk; rw [hk] at hkPos'; change 0 < counts 0; exact lt_of_lt_of_le hkPos' hR0Lu
                      · have h1 : (⟨1, hkLt⟩ : Fin 2) = 1 := rfl
                        rw [h1] at hk; rw [hk] at hkPos'; change 0 < counts 1; exact lt_of_lt_of_le hkPos' hR1Lu
                      · omega
                    have hPostHalt : RAMPhaseHaltsAt primSpec w RAMMacros.none R.handlePostP
                        (stepFuel w R.tPost R.tPostK (keyIndGame S) kq') (qPostK k) Sp₀ primAnsBudget
                        (fun outBits snap'' => (∀ a ∈ snap''.touched, a < Sp₀) ∧
                          outBits = BitCodec.encode ((keyIndGame S).decR kq' outBits) ∧
                          RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp₀
                            primAnsBudget x₂ fuel' rem' snap'') snap' (BitCodec.encode kq') := by
                      have h0 := hLoopu.2 kq' k (by rw [hGame]; rfl) (by dsimp only [k]; omega) (by rw [hGame]; exact hKqFit)
                      simpa only [hGame, rem', k, keyIndGame, nativeGameCodec] using h0
                    rw [hsH]
                    have hRes := ki2Phase_exec ℓ Pt (r_A := r_A) (maxTime := T₂)
                      j G_geom hr₀ (p := p₂) L.rCallPC L.dPC₁ L.afterD1 L.phaseRetPC L.abortPC
                      L.resumePC L.handlePostPC L.finPC R.resumeP R.handlePostP R.finishP
                      1 R.handlePostP L.handlePostPC L.handlePostExitPC
                      (stepFuel w R.tPost R.tPostK (keyIndGame S) kq') (qPostK k) Sp₀ df
                      (4 * bRem' + 4 * parentReserve (fuel', rem', rCaps', snap') + 100)
                      (fun outBits snap'' => (∀ a ∈ snap''.touched, a < Sp₀) ∧
                        outBits = BitCodec.encode ((keyIndGame S).decR kq' outBits) ∧
                        RAMStage2PostLoopHaltsByKind ws R w RAMMacros.none 2 qPostK qFin n Sp₀
                          primAnsBudget x₂ fuel' rem' snap'')
                      Rel2 (pure none)
                      (fun outBits c_end rCaps'' =>
                        if hLen' : outBits.length ≤ n then
                          if hCan' : outBits = BitCodec.encode ((keyIndGame S).decR kq' outBits) then
                            K_after ⟨(keyIndGame S).decR kq' outBits, shortAnsAt_keyInd_of_enc hLen' hCan'⟩
                              (fuel', rem', rCaps'', ⟨c_end.data, c_end.touched⟩)
                          else pure none
                        else pure none)
                      (fun _ => pure none) rfl rfl rfl
                      ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by decide)⟩
                      hDfP hSitesP
                      (le_trans (le_min hStepLeU hStepLeK) (hTPostBank k hCntPos))
                      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left w (le_min hStepLeU hStepLeK)) 1)
                        (hWTPost k hCntPos)) (by omega)
                      hPHandU hPRouter hPShl hPPrep1 hPD1 hPShr hPRetPh
                      snap' (BitCodec.encode kq') rCaps' caps_u c_h
                      (fun caps_a c_ab hGA hpcA _ hTA => hAbortCoup caps_a c_ab hGA hpcA hTA)
                      hFitsu (by unfold Fits at hFitN ⊢; omega)
                      (by rw [packBits_length hw0]; have := wordsFor_mono w hKqFit
                          have := G_geom.hSlot_fit; have := G_geom.hSlot_lo; omega)
                      (fun _ _ hp a ha => lt_of_lt_of_le (hp.1 a ha) hSp0)
                      hPostHalt hGH hpcH hBkH
                      ((hFrH0 regKi3 (reg_not_mem_of_val (by ki2l_reg_val))).trans hK3u)
                      ((hFrH0 regKiWSub1 (reg_not_mem_of_val (by ki2l_reg_val))).trans hW1u)
                      ((hFrH0 regKiMask (reg_not_mem_of_val (by ki2l_reg_val))).trans hMu)
                      hPhH ((hFrH0 regKiPrimRem (reg_not_mem_of_val (by ki2l_reg_val))).trans hPRu)
                      (lt_of_le_of_lt hPRLu hFitP)
                      (fun cls => (hFrH0 (capReg cls) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hCapUp cls))
                      (fun i => (hFrH0 (fR (embStage j hr₀ i)) (reg_not_mem_of_val (by ki2l_reg_val))).trans (hRegsu i))
                      (kiClose_stageMem_write j _ hMemH0 hMemu)
                      (by dsimp [parentReserve, remPot4, finRes4, ki2PerPostUnif4, ki2PerPostK4, rem', k] at hTimeUp hPotDrop ⊢; omega)
                      (fun outBits c_end rCaps'' caps' c_ex hPostH _ _ hTcH hFitsH _ hGEx hpcEx _
                          hK3H hW1H hMH hPRH hLeRH hCapH hALH hAPGeH hAPEndH hUnpH hRegsH hMemH hFrH hMemOutH hTimeH => by
                        have hCLJ' := kiClose_checkLenJump_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂)
                          hPHEx hFitN c_ex hGEx hpcEx hALH (by omega)
                        by_cases hLen' : outBits.length ≤ n
                        · simp only [hLen', ↓reduceIte] at hCLJ'
                          obtain ⟨cRet, hsRet, hGRet, hpcRet, hMemRet, htRet, hFrRet⟩ := hCLJ'
                          simp only [hLen', eq_true hPostH.2.1, ↓reduceDIte]; rw [hsRet]
                          have hInSlotEx : ∀ u < 1 + wordsFor w (BitCodec.encode x₂).length,
                              cRet.data.mem (kiInSlot w slotWords + u) = c_up'.data.mem (kiInSlot w slotWords + u) := fun u _ => by
                            rw [hMemRet, hMemOutH (kiInSlot w slotWords + u)
                              (Or.inr (by unfold kiInSlot slotBase; omega))
                              (Or.inr (by unfold kiInSlot slotBase hubBuf2Addr; omega))]
                            exact hMemOutH0 (kiInSlot w slotWords + u) (Or.inr (by unfold kiInSlot slotBase; omega))
                          have hPRet : Ki2ParentInv2 (fuel', rem', rCaps'', ⟨c_end.data, c_end.touched⟩) cRet :=
                            ⟨(hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans hK3H,
                             (hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans hW1H,
                             (hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans hMH,
                             (hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans
                               ((ki2_fR_of_phase hFrH 100 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hFlH),
                             (hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans
                               ((ki2_fR_of_phase hFrH 101 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR0H),
                             (hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans
                               ((ki2_fR_of_phase hFrH 102 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hR1H),
                             (hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans hPRH,
                             by omega, update_sub1_le hR0Lu hR1Lu, update_sub1_le hR0Lu hR1Lu,
                             le_trans hLeRH hPRLu,
                             fun i => (hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans (hRegsH i),
                             fun u hu => by rw [hMemRet]; exact hMemH u hu,
                             (by have h0 := hInSlotEx 0 (by omega); simp only [Nat.add_zero] at h0; exact h0.trans hInLenu),
                             (unpackWords_congr w (kiInSlot w slotWords + 1) (BitCodec.encode x₂).length fun u hu =>
                               by simpa [Nat.add_assoc] using hInSlotEx (1 + u) (by omega)).trans hInBitsu,
                             hTcH, hFitsH, hPostH.2.2⟩
                          refine hRet ⟨(keyIndGame S).decR kq' outBits, shortAnsAt_keyInd_of_enc hLen' hPostH.2.1⟩
                            outBits (fuel', rem', rCaps'', ⟨c_end.data, c_end.touched⟩) caps' cRet
                            (by change BitCodec.encode kq' ++ BitCodec.encode ((keyIndGame S).decR kq' outBits) =
                                  BitCodec.encode kq' ++ outBits; rw [← hPostH.2.1])
                            hLen' hGRet hPRet
                            (fun cls => (hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans (hCapH cls))
                            hpcRet ((hFrRet _ (reg_ne_of_val (by ki2l_reg_val))).trans hALH)
                            (by rw [hMemRet, hFrRet _ (reg_ne_of_val (by ki2l_reg_val))]; exact hUnpH)
                            (by rw [hFrRet _ (reg_ne_of_val (by ki2l_reg_val))]; exact hAPGeH)
                            (Or.inl (by rw [hFrRet _ (reg_ne_of_val (by ki2l_reg_val))]; omega))
                            (fun rg hS => (hFrRet rg (isSavedBelow_ne_sys hS 16 (by decide))).trans
                              ((ki2_saved_of_phase hFrH hj7 hS).trans (hFrH0 rg (by
                                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
                                exact ⟨isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                  isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                  isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _, isSavedBelow_ne_sys hS _ _,
                                  kiReg_ne_isSavedBelow (k := 100) (by omega) (by decide) (by decide) hS,
                                  kiReg_ne_isSavedBelow (k := 101) (by omega) (by decide) (by decide) hS,
                                  kiReg_ne_isSavedBelow (k := 102) (by omega) (by decide) (by decide) hS,
                                  kiReg_ne_isSavedBelow (k := 107) (by omega) (by decide) (by decide) hS⟩))))
                            (fun addr hSM => by
                              rw [hMemRet]; exact (hMemOutH addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)
                                (isSavedMemBelow_not_hub (by omega) hSM)).trans
                                (hMemOutH0 addr (isSavedMemBelow_not_stageBank j (le_refl _) hSM)))
                            (by dsimp [parentReserve] at hTimeH ⊢; omega)
                        · simp only [hLen', ↓reduceIte] at hCLJ'
                          obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, htAb, _⟩ := hCLJ'
                          simp only [hLen', ↓reduceDIte]; rw [hsAb]
                          exact hAbortCoup caps' c_ab hGAb hpcAb (by omega))
                    convert hRes using 2; funext res rCaps''; cases res <;> rfl)
            -- `hExit` at `L.doneEntryPC`
            (fun b st caps_d c_done hGDone hPDone hCapDone hpcDone _ hIcoAP hDecB hTimeDone => by
              obtain ⟨c_lf, hsLF, hGLF, hpcLF, hBitLF, hMemLF, htLF, hFrLF⟩ :=
                kiClose_doneExit_exec (spec := MPrimGA ℓ Pt) (maxTime := T₂) j G_geom hPDE1 hPDE2
                  c_done hGDone hpcDone hIcoAP hDecB (by dsimp [parentReserve, finRes4] at hTimeDone; omega)
              obtain ⟨hK3, hW1, hM, _, _, _, hPR', _, _, _, hPRL', hRegs', hMem', hInLen', hInBits', _, hFits', hLoop'⟩ := hPDone
              have hFinH : RAMPhaseHaltsAt primSpec w RAMMacros.none R.finishP R.tFin qFin Sp₀ primAnsBudget
                  (fun outBits snap'' => (∀ a ∈ snap''.touched, a < Sp₀) ∧
                    (∃ out tail, ws.cOut.decode outBits = some (out, tail)))
                  st.2.2.2 (b :: BitCodec.encode x₂) := by
                have hB : (ws.cAOut.encode b).length ≤ n := by rw [hCAOut b]; simp [hnGe1]
                have h0 := match st.1, hLoop' with | 0, h => h b hB | _ + 1, h => h.1 b hB
                rwa [hCAOut b, hCIn₂, List.singleton_append] at h0
              rw [hsLF]; dsimp only [ki2FinishAbort]
              exact hRunLoadFin b st.2.2.1 st.2.2.2 caps_d c_lf hGLF hpcLF
                ((hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans hK3)
                ((hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans hW1)
                ((hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans hM)
                ((hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans hPR') hPRL' hBitLF
                (fun cls => (hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans (hCapDone cls))
                (fun i => (hFrLF _ (reg_ne_of_val (by ki2l_reg_val))).trans (hRegs' i))
                (fun u hu => by rw [hMemLF]; exact hMem' u hu)
                (by rw [hMemLF]; exact hInLen') (by rw [hMemLF]; exact hInBits') hFits' hFinH
                (by dsimp [parentReserve, finRes4] at hTimeDone; omega))
            kq cont bRem ctx
            ⟨(keyIndGame S).decR kq respBits, shortAnsAt_keyInd_of_enc hLen hPostR.2.1⟩
            respBits (qFuel₂, kRem, rCaps₁, ⟨c_r1.data, c_r1.touched⟩) caps₁ cRet0
            (by change BitCodec.encode kq ++ BitCodec.encode ((keyIndGame S).decR kq respBits) =
                  BitCodec.encode kq ++ respBits; rw [← hPostR.2.1])
            hLen hGRet0 hPRet0 hPausedRet0
            (fun cls => (hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans (hCap0 cls))
            hpcRet0 ((hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))).trans hAL0)
            (by rw [hMemRet0, hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))]; exact hUnp0)
            (by rw [hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))]; exact hAPGe0)
            (Or.inl (by rw [hFrRet0 _ (reg_ne_of_val (by ki2l_reg_val))]; omega))
            (by dsimp [parentReserve] at hTime0 ⊢; omega)
        · simp only [hLen, ↓reduceIte] at hCLJ
          obtain ⟨c_ab, hsAb, hGAb, hpcAb, _, htAb, _⟩ := hCLJ
          simp only [hLen, ↓reduceDIte]; rw [hsAb]
          exact hAbortCoup caps₁ c_ab hGAb hpcAb (by omega))
    convert hRes using 2; funext res rCaps₁; cases res <;> rfl

end Stage2Exec

/-! ## §5. Arithmetic Time Bounds & Top-Level Flat Multi-Stage `KemShCr` Closer -/

section TopLevel

set_option maxHeartbeats 1200000 in
/-- **Flat Multi-Stage 2-Stage `KemShCr` Closer (`flatLink_kemShCr_mprim`):**
for ANY `KiInnerSub` (depth `j.val < 7`) and 2-stage `R_shcr : TwoStageRAMTransducer`, produces a
`KemShCrAdv` within `KemShCrMPrimRAMWithin` at time `T₁ + T₂` and additive description size
`2 * natFieldBits r_A + 2 * sub.instrBitsBound + relocTransducer2BitsTight R_shcr + 2000 * sub.numCallers + 900000`
(exponent **1** on `ramLinkFactor`, zero nested `1024×` blowup!). -/
theorem flatLink_kemShCr_mprim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {r_A w slotWords : ℕ} (j : Fin 8) (hj7 : j.val < 7)
    (G_geom : BankGeom w slotWords)
    {initP0 : (ℕ → ℕ) → (Fin r_A → ℕ) → Prop}
    (hInitP0 : ∀ m r, (∀ a < 4 * bankSz w, m a = 0) → (∀ k, r k = 0) → initP0 m r)
    {b : QueryBudget} {D_ki n cAdvK cExec q_prim T₁ T₂ : ℕ}
    (hcExec : cExec ≤ cAdvK)
    (R_shcr : TwoStageRAMTransducer)
    (hRed : RAMRed2ForAbstract D_ki S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b)
      ShcrIn₁Honest ShcrIn₂Honest q_prim (shcrWire (keyIndGame S)) R_shcr
      (fun _ => True) (KeyIndAdvOK S b))
    (B : BoundedAdv (KeyIndAdversary S) b)
    (hFitB : AllQueriesFit n B.1.run)
    {g_B : OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) Bool}
    (hSimB : B.1.run = simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B)
    (sub : KiInnerSub (kiPrimEnv_shcr ℓ Pt) (fun _ => n) n (fun _ => True)
      Unit r_A w slotWords initP0 j.val)
    (hAInLen : sub.aInLen = 0)
    (hEqSub : eqOnAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n)) (sub.comp ()) g_B)
    (hSubQB : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
          (ansBudgetSum (mprimAnsBudget ℓ) (fun _ => n))) (sub.comp ()))
      (fun q => q matches .inr (.inl _)) cExec)
    (hInBank2 : 2 + wordsFor w ramWireMin ≤ bankSz w)
    (hSlotIn : 1 + wordsFor w ramWireMin ≤ slotWords)
    (hSlotN : wordsFor w n ≤ slotWords)
    (hnMin : ramWireMin ≤ n)
    (hFitN : Fits w n) (hFitQF : Fits w b.q_total)
    (hFitC0 : Fits w (keyIndKindCounts b 0)) (hFitC1 : Fits w (keyIndKindCounts b 1))
    (hFitP : Fits w q_prim) (hFitCap0 : Fits w (q_prim + cExec)) (hFitCap1 : Fits w cExec)
    (hSubCallFit : Fits w sub.numCallers) (hSubCall64 : sub.numCallers < 2 ^ 64)
    (hTInitBank : R_shcr.tInit ≤ bankSz w)
    (hTPreBank : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      min R_shcr.tPre (R_shcr.tPreK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTCDBank : R_shcr.tCD ≤ bankSz w) (hTResBank : R_shcr.tRes ≤ bankSz w)
    (hTPostBank : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      min R_shcr.tPost (R_shcr.tPostK.getD k.val 0 + ramKindIO w n) ≤ bankSz w)
    (hTFinBank : R_shcr.tFin ≤ bankSz w)
    (hWTInit : w * R_shcr.tInit + 1 < 2 ^ w)
    (hWTPre : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      w * min R_shcr.tPre (R_shcr.tPreK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTCD : w * R_shcr.tCD + 1 < 2 ^ w) (hWTRes : w * R_shcr.tRes + 1 < 2 ^ w)
    (hWTPost : ∀ k : Fin 2, 0 < keyIndKindCounts b k →
      w * min R_shcr.tPost (R_shcr.tPostK.getD k.val 0 + ramKindIO w n) + 1 < 2 ^ w)
    (hWTFin : w * R_shcr.tFin + 1 < 2 ^ w)
    (hSitesI : (advQuerySitesAux 0 R_shcr.initP).length < 2 ^ w)
    (hSitesPr : (advQuerySitesAux 0 R_shcr.handlePreP).length < 2 ^ w)
    (hSitesC : (advQuerySitesAux 0 R_shcr.chDoneP).length < 2 ^ w)
    (hSitesR : (advQuerySitesAux 0 R_shcr.resumeP).length < 2 ^ w)
    (hSitesPo : (advQuerySitesAux 0 R_shcr.handlePostP).length < 2 ^ w)
    (hSitesF : (advQuerySitesAux 0 R_shcr.finishP).length < 2 ^ w)
    (hEnd1 : 8 + queryDispatchLen .twoSum + (448 + 2 * sub.numCallers) + 82 +
      queryDispatchLen .twoSum + 113 + sub.codeLen + stageUnitLen2 r_A j hRed.res.r_le R_shcr.initP + 55 +
      stageUnitLen2 r_A j hRed.res.r_le R_shcr.handlePreP + 127 +
      stageUnitLen2 r_A j hRed.res.r_le R_shcr.chDoneP + 20 < immCapC)
    (hEnd2 : 8 + queryDispatchLen .twoSum + (448 + 2 * sub.numCallers) + 82 +
      queryDispatchLen .twoSum + 130 + stageUnitLen2 r_A j hRed.res.r_le R_shcr.resumeP + 3 +
      sub.codeLen + 54 + stageUnitLen2 r_A j hRed.res.r_le R_shcr.handlePostP + 98 +
      stageUnitLen2 r_A j hRed.res.r_le R_shcr.finishP + 20 < immCapC)
    (hSpBank : ∀ T_u T_s,
      2 * T_u + 64 ≤ pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 64 ≤ pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) →
      min T_u T_s + keyIndNIO n + 2 ≤ bankSz w)
    {df : ℕ}
    (hDfI : advDispFuel (advQuerySitesAux 0 R_shcr.initP).length ≤ df)
    (hDfPr : advDispFuel (advQuerySitesAux 0 R_shcr.handlePreP).length ≤ df)
    (hDfC : advDispFuel (advQuerySitesAux 0 R_shcr.chDoneP).length ≤ df)
    (hDfR : advDispFuel (advQuerySitesAux 0 R_shcr.resumeP).length ≤ df)
    (hDfPo : advDispFuel (advQuerySitesAux 0 R_shcr.handlePostP).length ≤ df)
    (hDfF : advDispFuel (advQuerySitesAux 0 R_shcr.finishP).length ≤ df)
    (hTime : ∀ T_u T_s qInit qCD qRes qFin (qPreK qPostK : Fin 2 → ℕ),
      2 * T_u + 16 * (qInit + b.q_total * max (qPreK 0) (qPreK 1) + qCD +
        qRes + b.q_total * max (qPostK 0) (qPostK 1) + qFin) + 64 ≤
        pqxdhRAMTime S b (keyIndNIO n) →
      2 * T_s + 16 * (qInit + keyIndKindCounts b 0 * max (qPreK 0) (qPostK 0) +
        keyIndKindCounts b 1 * max (qPreK 1) (qPostK 1) + qCD + qRes + qFin) + 64 ≤
        pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO n) →
      RAMTwoStageTotalTime R_shcr b.q_total T_u →
      RAMKindBudget2 R_shcr w n 2 (keyIndKindCounts b) T_s →
      ki2Stage1TimeReq4 w n df b.q_total (keyIndKindCounts b) R_shcr qInit qCD qPreK sub.timeBudget ≤ 4 * T₁ ∧
      ki2Stage2TimeReq4 w n df b.q_total (keyIndKindCounts b) R_shcr qRes qFin qPostK sub.timeBudget ≤ 4 * T₂) :
    ∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ q_prim + cAdvK) ∧
      KemShCrMPrimRAMWithin ℓ Pt MP.sP w (T₁ + T₂)
        (2 * natFieldBits r_A + 2 * sub.instrBitsBound + relocTransducer2BitsTight R_shcr +
          2000 * sub.numCallers + 900000) cAdvK shcrNat ∧
      KemShCr MP.P (shcrAdvOf w R_shcr (keyIndGame S) B.1.run b.q_total q_prim) ≤
        KemShCr MP.P shcrNat := by
  have hw64 := G_geom.hw_lo
  have hw0 : 0 < w := by omega
  have hPow192 : 2 ^ w ≤ immCapC := by
    unfold immCapC; exact Nat.pow_le_pow_right (by decide) (by have := G_geom.hw_hi; omega)
  obtain ⟨T_u, T_s, qInit, qCD, qRes, qFin, qPreK, qPostK, hTu, hTs, _, _, hTUnif, hKindB, hChainRaw⟩ :=
    hRed.res.budgetAndChain
  rw [pqPrimAnsBudget_eq_primAnsBudget] at hChainRaw
  have hSp0 : min T_u T_s + keyIndNIO n + 2 ≤ bankSz w := hSpBank T_u T_s (by omega) (by omega)
  have ⟨hTime1, hTime2⟩ := hTime T_u T_s qInit qCD qRes qFin qPreK qPostK hTu hTs hTUnif hKindB
  let p₁ := kiClose2Prog1 w slotWords j R_shcr hRed.res.r_le sub.codeLen sub.entryOff sub.qRetOff
    sub.numCallers sub.mkCode sub.mkRetTargets n b.q_total (keyIndKindCounts b 0)
    (keyIndKindCounts b 1) q_prim cExec
  let p₂ := kiClose2Prog2 w slotWords j R_shcr hRed.res.r_le sub.codeLen sub.qRetOff
    sub.numCallers sub.mkCode sub.mkRetTargets n b.q_total q_prim cExec
  let chooseW : (Bytes × Bytes) → OracleComp (unifSpec + MPrimGA ℓ Pt)
      (Bytes × RAMSnapshot (linkRegs rChain r_A)) := fun x₁ =>
    (fun o => (decodeOrDefault ([] : Bytes) o.1, o.2)) <$>
      evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₁ T₁ (RAMSnapshot.empty _) (BitCodec.encode x₁)
  let findW : RAMSnapshot (linkRegs rChain r_A) → (Bytes × Bytes) →
      OracleComp (unifSpec + MPrimGA ℓ Pt) Bytes := fun st x₂ =>
    (fun o => decodeOrDefault ([] : Bytes) o.1) <$>
      evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₂ T₂ st (BitCodec.encode x₂)
  let shcrNat : KemShCrAdv :=
    { State := RAMSnapshot (linkRegs rChain r_A)
      choosePk := fun pk sk => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (chooseW (pk, sk))
      findCollision := fun st ss ct => simulateQ (routeMPrimToPrimBase ℓ Pt MP.sP) (findW st (ss, ct))
      q_prim := q_prim + cExec }
  have hQB1 : ∀ (cls : Fin 2) (x₁ : Bytes × Bytes),
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₁ T₁
        (RAMSnapshot.empty _) (BitCodec.encode x₁))
        (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
        ((![q_prim + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := fun cls x₁ =>
    kiClose2Prog1_queryBound (ℓ := ℓ) (Pt := Pt) j R_shcr hRed.res.r_le sub.codeLen sub.entryOff
      sub.qRetOff sub.numCallers sub.mkCode sub.mkRetTargets sub.hRetLen sub.hRetBounds sub.hProgAllowed
      n b.q_total (keyIndKindCounts b 0) (keyIndKindCounts b 1) q_prim cExec T₁ (by omega) cls (BitCodec.encode x₁)
  have hQB2 : ∀ (cls : Fin 2) (st : RAMSnapshot (linkRegs rChain r_A)) (x₂ : Bytes × Bytes),
      IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₂ T₂ st (BitCodec.encode x₂))
        (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
        ((![q_prim + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := fun cls st x₂ =>
    kiClose2Prog2_queryBound (ℓ := ℓ) (Pt := Pt) j R_shcr hRed.res.r_le sub.codeLen sub.qRetOff
      sub.numCallers sub.mkCode sub.mkRetTargets sub.hRetLen sub.hRetBounds sub.hProgAllowed
      n b.q_total q_prim cExec T₂ (by omega) cls st (BitCodec.encode x₂)
  have hQB1Map : ∀ (cls : Fin 2) (x₁ : Bytes × Bytes),
      IsQueryBoundP (chooseW x₁)
        (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
        ((![q_prim + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := fun cls x₁ =>
    isQueryBoundP_map_of _ (hQB1 cls x₁)
  have hQB2Map : ∀ (cls : Fin 2) (st : RAMSnapshot (linkRegs rChain r_A)) (x₂ : Bytes × Bytes),
      IsQueryBoundP (findW st x₂)
        (fun t => liftPred (clsPredTwoSum ⟨cls.val, by omega⟩) t = true)
        ((![q_prim + cExec, cExec, 0, 0] : Fin 4 → ℕ) ⟨cls.val, by omega⟩) := fun cls st x₂ =>
    isQueryBoundP_map_of _ (hQB2 cls st x₂)
  have hBnd : shcrNat.Bounded :=
    ⟨fun pk sk => isQueryBoundP_routeMPrimToPrimBase_prim_of MP.sP (chooseW (pk, sk))
        (isQueryBoundP_mono_pred _ (fun q hq => by
          rcases q with _ | (_ | _) <;> (simp only [liftPred, clsPredTwoSum, Fin.val_zero] at hq ⊢; try cases hq; try rfl))
          (hQB1Map 0 (pk, sk))),
     fun st ss ct => isQueryBoundP_routeMPrimToPrimBase_prim_of MP.sP (findW st (ss, ct))
        (isQueryBoundP_mono_pred _ (fun q hq => by
          rcases q with _ | (_ | _) <;> (simp only [liftPred, clsPredTwoSum, Fin.val_zero] at hq ⊢; try cases hq; try rfl))
          (hQB2Map 0 st (ss, ct)))⟩
  have hSess1 : ∀ ps, IsQueryBoundP (chooseW ps) (fun q => q matches .inr (.inr _)) cAdvK := fun ps =>
    isQueryBoundP_mono_nat
      (isQueryBoundP_mono_pred _ (fun q hq => by
        rcases q with _ | (_ | _) <;> (simp only [liftPred, clsPredTwoSum, Fin.val_one] at hq ⊢; try cases hq; try rfl))
        (hQB1Map 1 ps)) hcExec
  have hSess2 : ∀ st sc, IsQueryBoundP (findW st sc) (fun q => q matches .inr (.inr _)) cAdvK := fun st sc =>
    isQueryBoundP_mono_nat
      (isQueryBoundP_mono_pred _ (fun q hq => by
        rcases q with _ | (_ | _) <;> (simp only [liftPred, clsPredTwoSum, Fin.val_one] at hq ⊢; try cases hq; try rfl))
        (hQB2Map 1 st sc)) hcExec
  have hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) :=
    mprim_shortAns_nonempty ℓ Pt hPt MP hP hSpqr
  have hLoadOf := mkLoad_of_le_ramWireMin (r := linkRegs rChain r_A) G_geom (by omega)
  have hQB1Tot : ∀ x₁, IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₁ T₁
      (RAMSnapshot.empty _) (BitCodec.encode x₁))
      (fun q : (unifSpec + MPrimGA ℓ Pt).Domain => q.isRight = true) (q_prim + cExec + cAdvK) := fun x₁ => by
    have h01 := isQueryBoundP_add_of_or _ (fun _ h => h) (hQB1 0 x₁) (hQB1 1 x₁)
    refine isQueryBoundP_mono_nat (isQueryBoundP_mono_pred _ (fun q hq => ?_) h01)
      (by simp only [Fin.val_zero, Fin.val_one]; dsimp; omega)
    rcases q with _ | (_ | _)
    · cases hq
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hQB2Tot : ∀ st x₂, IsQueryBoundP (evalRAMPhase (spec := MPrimGA ℓ Pt) w RAMMacros.none p₂ T₂
      st (BitCodec.encode x₂))
      (fun q : (unifSpec + MPrimGA ℓ Pt).Domain => q.isRight = true) (q_prim + cExec + cAdvK) := fun st x₂ => by
    have h01 := isQueryBoundP_add_of_or _ (fun _ h => h) (hQB2 0 st x₂) (hQB2 1 st x₂)
    refine isQueryBoundP_mono_nat (isQueryBoundP_mono_pred _ (fun q hq => ?_) h01)
      (by simp only [Fin.val_zero, Fin.val_one]; dsimp; omega)
    rcases q with _ | (_ | _)
    · cases hq
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hDescBnd : ramProgramBits p₁ + ramProgramBits p₂ +
      (BitCodec.encode ([] : Bytes)).length + (BitCodec.encode ([] : Bytes)).length ≤
      2 * natFieldBits r_A + 2 * sub.instrBitsBound + relocTransducer2BitsTight R_shcr +
        2000 * sub.numCallers + 900000 := by
    have h0 := kiClose2Prog12_ramProgramBits_le j G_geom R_shcr hRed.res.r_le sub.codeLen
      sub.entryOff sub.qRetOff sub.numCallers sub.instrBitsBound sub.mkCode sub.mkRetTargets
      sub.hRetLen sub.hRetBounds sub.hCodeLen sub.hEntryOff sub.hQRetOff sub.hInstrBits
      (cExec := cExec)
      (lt_of_lt_of_le hFitN hPow192) (lt_of_lt_of_le hFitQF hPow192) (lt_of_lt_of_le hFitQF hPow192)
      (lt_of_lt_of_le hFitC0 hPow192) (lt_of_lt_of_le hFitC1 hPow192) (lt_of_lt_of_le hFitP hPow192)
      hSubCall64 hEnd1 hEnd2
    have hE : (BitCodec.encode ([] : Bytes)).length = 1 := rfl
    change ramProgramBits p₁ + ramProgramBits p₂ + 2 ≤ _ at h0
    omega
  -- Stage-1 & Stage-2 halting + `TargetRAMWithin2`
  have hTarget2 : TargetRAMWithin2 (MPrimGA ℓ Pt) w ramWireMin ramWireMin (mprimAnsBudget ℓ)
      (T₁ + T₂) (shcrNat.q_prim + cAdvK)
      (2 * natFieldBits r_A + 2 * sub.instrBitsBound + relocTransducer2BitsTight R_shcr +
        2000 * sub.numCallers + 900000) chooseW findW := by
    refine ⟨linkRegs rChain r_A, p₁, p₂, ([] : Bytes), ([] : Bytes), id, T₁, T₂, 15 * bankSz w,
      le_refl _, hDescBnd, fun x₁ hX₁Len => ⟨?_, ?_⟩, fun _ _ _ => rfl⟩
    · obtain ⟨c₀, hLoad⟩ := hLoadOf (RAMSnapshot.empty _) (BitCodec.encode x₁) hX₁Len
      have hC1 := kiClose2_stage1_exec j hj7 G_geom hInitP0 (shcrWire (keyIndGame S)) rfl
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) R_shcr hRed.res.r_le hKindB.1 sub hAInLen hSubQB
        hChainRaw (by omega) hSlotIn hSlotN hSp0 hnMin hFitN hFitQF hFitC0 hFitC1 hFitP hFitCap0 hFitCap1
        hSubCallFit hTInitBank hTPreBank hTCDBank hWTInit hWTPre hWTCD hSitesI hSitesPr hSitesC
        hDfI hDfPr hDfC hTime1 x₁ hX₁Len hLoad
      obtain ⟨J1, hJ1_1, _, hJ1_R⟩ := hC1
      refine ramPhaseHaltsStepAt_of_coup_noQ hNE hLoad (hQB1Tot x₁) fun o ho => ?_
      unfold supportAnsAt at ho; dsimp only [p₁] at ho
      rw [← hJ1_1, support_map, Set.mem_image] at ho
      obtain ⟨pr, hpr, rfl⟩ := ho
      obtain ⟨outBits, c_end, ch', rem, hEq1, htE, hTcE, hDecE, _, hSnapInv⟩ := hJ1_R pr hpr
      refine ⟨outBits, c_end, hEq1, htE, hTcE, ⟨ch', rem, hDecE⟩, fun x₂ hX₂Len => ?_⟩
      obtain ⟨c₀₂, hLoad2⟩ := hLoadOf ⟨c_end.data, c_end.touched⟩ (BitCodec.encode x₂) hX₂Len
      have hC2 := kiClose2_stage2_exec j hj7 G_geom (shcrWire (keyIndGame S)) rfl
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) R_shcr hRed.res.r_le hKindB.2.1 sub
        hInBank2 hSlotIn hSlotN hSp0 hnMin hFitN hFitQF hFitC0 hFitC1 hFitP hFitCap0 hFitCap1
        hSubCallFit hTResBank hTPostBank hTFinBank hWTRes hWTPost hWTFin hSitesR hSitesPo hSitesF
        hDfR hDfPo hDfF hTime2 hSnapInv x₂ hX₂Len hLoad2
      obtain ⟨J2, hJ2_1, _, hJ2_R⟩ := hC2
      refine ramPhaseHaltsStepAt_of_coup_noQ hNE hLoad2 (hQB2Tot _ x₂) fun o2 ho2 => ?_
      unfold supportAnsAt at ho2; dsimp only [p₂] at ho2
      rw [← hJ2_1, support_map, Set.mem_image] at ho2
      obtain ⟨pr2, hpr2, rfl⟩ := ho2
      obtain ⟨outBits2, c_end2, y', rem2, hEq2, htE2, hTcE2, hDecE2, _⟩ := hJ2_R pr2 hpr2
      exact ⟨outBits2, c_end2, hEq2, htE2, hTcE2, y', rem2, hDecE2⟩
    · dsimp only [chooseW, eqOnAnsAt, id]
      have hId : (fun cs : Bytes × RAMSnapshot (linkRegs rChain r_A) => (cs.1, cs.2)) = id := by
        funext cs; cases cs; rfl
      rw [hId, id_map]
  -- Honest-oracle advantage preservation via `kemShCr_adv_le_of_mprimStage12`!
  let Sp₀ := min T_u T_s + keyIndNIO n + 2
  let RelMach : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r →
      RAMSnapshot (linkRegs rChain r_A) → Prop := fun mid snapMach =>
    ∃ (midX midG : Ki2MidAbort ℓ Pt S R_shcr.r),
      Ki2SnapInv j R_shcr hRed.res.r_le n b.q_total q_prim cExec qRes qFin Sp₀
        (keyIndKindCounts b) qPostK (shcrWire (keyIndGame S)) sub midX snapMach ∧
      Ki2MidEqAt ℓ Pt n midX midG ∧
      Ki2MidHonest ℓ Pt MP R_shcr w n b.q_total qRes qFin qPostK Sp₀ (shcrWire (keyIndGame S))
        ShcrIn₂Honest [] midG mid
  have hAdvBnd : AdvGameBounded (keyIndGame S) b.q_total (keyIndKindCounts b) n
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by
    rw [← hSimB]; exact keyIndBoundedAdv_advGameBounded B hFitB
  have hAdvOK : KeyIndAdvOK S b (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) := by
    rw [← hSimB]; exact B.2
  have hStage1Mach : ∀ ps : Bytes × Bytes, ShcrIn₁Honest ps → (BitCodec.encode ps).length ≤ ramWireMin →
      CoupPure (fun x y => x.1 = y.1 ∧ RelMach x.2 y.2)
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (mprimStage1 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) g_B ps b.q_total))
        (simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (chooseW ps)) := by
    intro ps hHonPs hPsLen
    obtain ⟨c₀, hLoad⟩ := hLoadOf (RAMSnapshot.empty _) (BitCodec.encode ps) hPsLen
    have hC1 := kiClose2_stage1_exec j hj7 G_geom hInitP0 (shcrWire (keyIndGame S)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) R_shcr hRed.res.r_le hKindB.1 sub hAInLen hSubQB
      hChainRaw (by omega) hSlotIn hSlotN hSp0 hnMin hFitN hFitQF hFitC0 hFitC1 hFitP hFitCap0 hFitCap1
      hSubCallFit hTInitBank hTPreBank hTCDBank hWTInit hWTPre hWTCD hSitesI hSitesPr hSitesC
      hDfI hDfPr hDfC hTime1 ps hPsLen hLoad
    have hC1H := coupPure_simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) hC1
    have hCEqH := coupPure_simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
      (mprimStage1Abort_coup_eqOnAnsAt ℓ Pt R_shcr w n b.q_total (keyIndKindCounts b)
        ![q_prim, 0, 0, 0] hEqSub ps)
    have hRQB : ∀ x₂ : Bytes × Bytes, (BitCodec.encode x₂).length ≤ keyIndNIO n →
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := primSpec) primAnsBudget) do
            let (_, mid) ← R_shcr.eval1Kernel w RAMMacros.none (shcrWire (keyIndGame S))
              (fun _ => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) ps b.q_total
            R_shcr.eval2Kernel w RAMMacros.none (shcrWire (keyIndGame S)) mid x₂ b.q_total)
          (fun t => t.isRight = true) q_prim := fun x₂ hx₂ => by
      have h0 := hRed.res.queryCaps ps x₂ (le_trans hPsLen (by unfold keyIndNIO; omega)) hx₂
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) g_B) hAdvBnd hAdvOK
      rwa [pqPrimAnsBudget_eq_primAnsBudget] at h0
    have hCHon := mprimStage1Abort_honest_coup ℓ Pt hP hSpqr R_shcr w n b.q_total b.q_total
      (by unfold ramWireMin at hnMin; omega) (le_refl _) (keyIndKindCounts b) q_prim qInit qCD qRes qFin
      qPreK qPostK Sp₀ (shcrWire (keyIndGame S)) rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl
      (fun _ => rfl) ShcrIn₁Honest ShcrIn₂Honest (fun _ => True) hChainRaw hRed.res.honestResp
      g_B hAdvBnd ps hHonPs (le_trans hPsLen (by unfold keyIndNIO; omega)) hRQB
    have hComp12 := coupPure_trans hC1H hCEqH
    have hComp := coupPure_trans hComp12 hCHon
    -- Flip coupling `(ramExec, mprimStage1)` → `(mprimStage1, chooseW)`!
    obtain ⟨J, hJ1, hJ2, hJR⟩ := hComp
    rw [restrictHonest_eq_unbounded] at hJ2
    refine ⟨(fun pr => (pr.2, match pr.1 with
        | some (bs, c) => (decodeOrDefault ([] : Bytes) bs, ⟨c.data, c.touched⟩)
        | none => ([], RAMSnapshot.empty _))) <$> J,
      by rw [Functor.map_map]; exact hJ2, ?_, ?_⟩
    · rw [Functor.map_map]
      have hChooseSim : simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (chooseW ps) =
          (fun o => match o with
            | some (bs, c) => (decodeOrDefault ([] : Bytes) bs, ⟨c.data, c.touched⟩)
            | none => ([], RAMSnapshot.empty _)) <$>
          simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
            (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
              (ramExec (spec := MPrimGA ℓ Pt) w p₁ T₁ c₀)) := by
        dsimp only [chooseW, restrictAnsToHonestMPrim]
        rw [simulateQ_restrictAnsToHonest_restrictAnsAt]
        unfold evalRAMPhase
        rw [ramRunPhase_eq_ramExec, hLoad]
        dsimp only; rw [simulateQ_map, simulateQ_bind, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
        refine bind_congr fun o => by
          rcases o with _ | ⟨bs, c⟩
          · simp only [simulateQ_pure, pure_bind, Function.comp_apply, decodeOrDefault]; rfl
          · simp
      rw [hChooseSim, ← hJ1, Functor.map_map]
    · intro pr hpr
      rw [support_map, Set.mem_image] at hpr
      obtain ⟨⟨oL, om⟩, hMemJ, rfl⟩ := hpr
      obtain ⟨oG, ⟨oX, hRX, hEqXG⟩, hHonG⟩ := hJR (oL, om) hMemJ
      obtain ⟨outBits, c_end, ch', rem, rfl, _, _, hDecE, hChE, hSnapInv⟩ := hRX
      obtain ⟨hEq1, hEqMid⟩ := hEqXG
      obtain ⟨hChG, hMidHon⟩ := hHonG
      refine ⟨?_, oX.2, oG.2, hSnapInv, hEqMid, ?_⟩
      · dsimp only
        have hChEq := hChE om.1 (hEq1.trans hChG)
        unfold decodeOrDefault; rw [hDecE, hChEq]
      · -- `ShcrIn₂Honest` ignores its first argument (`ch`), so `Ki2MidHonest` transfers from `om.1` to `[]`!
        rcases oG with ⟨oG1, oG2⟩; rcases om with ⟨om1, om2⟩; dsimp only at hMidHon ⊢
        rcases oG2 with _ | _ | _ <;> rcases om2 with _ | _ <;> exact hMidHon
  have hStage2Mach : ∀ (ps : Bytes × Bytes) (pk' : Bytes)
      (mid : RAMTransducerMid (MPrimGA ℓ Pt + keyIndSpec S) Bool R_shcr.r)
      (st : shcrNat.State) (sc : Bytes × Bytes),
      ShcrIn₁Honest ps → (BitCodec.encode ps).length ≤ ramWireMin →
      ShcrIn₂Honest pk' sc → (BitCodec.encode sc).length ≤ ramWireMin →
      RelMach mid st →
      simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP))
          (mprimStage2 ℓ Pt R_shcr w (shcrWire (keyIndGame S)) mid sc b.q_total) =
        simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (findW st sc) := by
    intro ps pk' mid st sc _ _ hHonSc hScLen hRel
    obtain ⟨midX, midG, hSnapInv, hEqMid, hMidHon⟩ := hRel
    obtain ⟨c₀₂, hLoad2⟩ := hLoadOf st (BitCodec.encode sc) hScLen
    have hC2 := kiClose2_stage2_exec j hj7 G_geom (shcrWire (keyIndGame S)) rfl
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) R_shcr hRed.res.r_le hKindB.2.1 sub
      hInBank2 hSlotIn hSlotN hSp0 hnMin hFitN hFitQF hFitC0 hFitC1 hFitP hFitCap0 hFitCap1
      hSubCallFit hTResBank hTPostBank hTFinBank hWTRes hWTPost hWTFin hSitesR hSitesPo hSitesF
      hDfR hDfPo hDfF hTime2 hSnapInv sc hScLen hLoad2
    rw [mprimStage2Abort_congr_mid ℓ Pt R_shcr w n b.q_total hEqMid sc] at hC2
    have hC2H := coupPure_simulateQ (restrictAnsToHonestMPrim ℓ Pt MP) hC2
    have hHonEq := mprimStage2Abort_honest_eq ℓ Pt hP hSpqr R_shcr w n b.q_total qRes qFin
      (by unfold ramWireMin at hnMin; omega) qPostK Sp₀ (shcrWire (keyIndGame S)) rfl
      (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) ShcrIn₂Honest [] hMidHon sc hHonSc
      (le_trans hScLen (by unfold keyIndNIO; omega))
    rw [hHonEq, restrictHonest_eq_unbounded] at hC2H
    have hSimEq : simulateQ (restrictHonest (MPrimAnsHonest ℓ Pt MP)) (findW st sc) =
        (fun o => match o with | some (bs, _) => decodeOrDefault ([] : Bytes) bs | none => []) <$>
        simulateQ (restrictAnsToHonestMPrim ℓ Pt MP)
          (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt) (mprimAnsBudget ℓ))
            (ramExec (spec := MPrimGA ℓ Pt) w p₂ T₂ c₀₂)) := by
      dsimp only [findW, restrictAnsToHonestMPrim]
      rw [simulateQ_restrictAnsToHonest_restrictAnsAt]; unfold evalRAMPhase
      rw [ramRunPhase_eq_ramExec, hLoad2]
      dsimp only; rw [simulateQ_map, simulateQ_bind, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc]
      refine bind_congr fun o => by
        rcases o with _ | ⟨bs, c⟩
        · simp only [simulateQ_pure, pure_bind, Function.comp_apply, decodeOrDefault]; rfl
        · simp
    rw [hSimEq]; dsimp only [p₂]
    obtain ⟨J, hJ1, hJ2, hJR⟩ := hC2H
    convert (kiClose_honest_eq_of_coup_some (dOut := ([] : Bytes))
      ⟨J, hJ1, hJ2, fun pr hpr => by
        obtain ⟨outBits, c_end, y', rem, hO1, _, _, hDecE, hEqY⟩ := hJR pr hpr
        exact ⟨outBits, c_end, y', rem, hO1, hDecE, hEqY⟩⟩).symm using 1
    congr 1; funext o; rcases o with _ | ⟨_, _⟩ <;> rfl
  refine ⟨shcrNat, ⟨hBnd, by dsimp [shcrNat]; omega⟩,
    ⟨chooseW, findW, hSess1, hSess2, hTarget2,
     fun pk sk _ => by
       have hId : (fun cs : Bytes × shcrNat.State => (cs.1, cs.2)) = id := by funext cs; cases cs; rfl
       rw [hId, id_map],
     fun _ _ _ _ => rfl⟩, ?_⟩
  exact kemShCr_adv_le_of_mprimStage12 ℓ Pt hPt hP hSpqr B hFitB rfl hSimB hRed
    (fun pk sk _ => by
      have hId : (fun cs : Bytes × shcrNat.State => (cs.1, cs.2)) = id := by funext cs; cases cs; rfl
      rw [hId, id_map])
    (fun _ _ _ _ => rfl) RelMach hStage1Mach hStage2Mach

end TopLevel

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndClose2Link
