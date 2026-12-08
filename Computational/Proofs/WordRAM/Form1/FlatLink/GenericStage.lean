/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import AdvKMPrimLinkBSlackSharedRoPureAt, KeyIndMPrimRAMWithinWords, bhAnsBudgetTight appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import bankSz appears in public gs_* helpers
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import liftPred appears in public gs_bhTargetAdvPerInstanceBounded_to_flat
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.M4ReductionsIface
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg
import Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight
import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds
import Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Caps
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Exec
import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat
import Computational.Proofs.WordRAM.Form1.KindFuel
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerLink2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Flat-Link Arithmetic Helpers & Model Clause-1 Engine (`GenericStage`)

Untrusted, proofs only (`0` `sorry`, `std3` axioms only). Provides:
1. **§1. Shared Flat-Link Arithmetic & Query-Bound Helpers (`gs_*`):**
   shared between Model Clause-1 (`flatLink_model_clause1_keyInd_closed`) and CLI Clause-1
   (`FlatCliModelInstBank3`).
2. **§2. Concrete `#66 kindRed` Low-PC Bound (`≤ 118.6M` bits) & Model Clause-1 Closer:**
   drives `FlatModel1Exec.flatModel1_keyInd_link_slack_sharedRo` directly to close
   `flatLink_model_clause1_keyInd_closed : AdvKMPrimLinkBSlackSharedRoPureAt modelAdviceBudget S ℓ`
   (drop-in for `ModelHeadlineClosed.modelSecureAbstract_closed`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.GenericStage

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec
  OracleRAMTransducer RAMCfg RAMMacros RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram
  RAMSnapshot RAMWidthOK RAMWordWindow linkOverhead ramCanonQueriesWhere ramInstrBits ramLinkFactor
  ramProgramBits ramQueryIOK ramTime ramTime0 ramTimeK restrictAnsAt wordsFor)
open _root_.SignalPqxdh (QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget)
open CryptoVerification.E2E (bhKindCounts bhQueryKind keyIndReductionBudget)
open CryptoVerification.E2E.RAM (BhG kindWire modelRAMTime modelRAMTimeByKind)
open CryptoVerification.E2E.Abstract (BhGA KeyIndMPrimRAMWithin ModelPrimBundle modelAddrBudget
  modelAdviceBudget modelStepCostMin modelTimeKi sessionAnsSlack sessionGameAnsBound sessionIOBound
  simMPrimAdv)
open _root_.ReductionDsl (atomicPureOps)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
  (AdvKMPrimLinkBSlackSharedRoPureAt KeyIndMPrimRAMWithinWords bhAnsBudgetTight deqOnAnsAt
  keyIndMPrimSharedRoWitness_mono_D)
open Computational.Proofs.WordRAM.Form1.Composition.CompPlainProg (PlainExt PlainGen QueryCountsOK
  compilePhase_counts_le kindMTag kindQTag plainExt_compFullEMFInst plainGen_atomicSampCodeR
  plainProg_compFinishPC plainProg_compHandlePC plainProg_compInitPC
  queryCountsOK_compKindQueryCode17)
open Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight (progHaltCount progQueryCount)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds (compQW
  kindTransducer_raw_stats_of_uCompG)
open Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits (redsHalted_kindRed_cresLe)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle
  ramPhaseHaltsStepAt_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
  (HaltedKindRedCodeResidualWide compTwoOpsInst haltedKindWideBaseTransducer
  haltedKindWideTransducer haltedKindWideTransducer_bundle haltedKindWideTransducer_noHkdf
  mprimMinBudget mprimMinBudget_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst (kindNatRC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Close
  (haltedKindResidualWide17_of_obligations haltedKindResidualWide17_of_obligations_rc)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Closed (kindP6Obligations_spec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatFB compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindSampCode hwPos zeroStepAtZero)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz immCapC)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (wordsFor_le_self wordsFor_mono)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (isQueryBoundP_mono_nat liftPred)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery (aflIsQueryBoundP_mono_pred)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortCore (FB3AGeom)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatBank3AbortGlue (capsFiveOK_of_resamp)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Caps (FlatModel1Params
  relocPhaseBitsLowPC relocTransducer1BitsLowPC)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatModel1Exec
  (flatModel1_keyInd_link_slack_sharedRo m1StepGlueA m1TotalTime)

/-! ## §1. Shared Flat-Link Arithmetic & Query-Bound Helpers (`gs_*`) -/

section SharedHelpers

theorem gs_ramWidthOK_lt_two_pow {w M nIO : ℕ} (hW : RAMWidthOK w M nIO) :
    (M + nIO + 1) * (w + 1) < 2 ^ w :=
  (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))).1 (Nat.lt_of_succ_le hW)

theorem gs_ramWidthOK_mono {w M₁ M₂ nIO : ℕ} (hM : M₁ ≤ M₂)
    (hW : RAMWidthOK w M₂ nIO) : RAMWidthOK w M₁ nIO :=
  le_trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))) 1) hW

theorem gs_ramTime_mono_c {c₁ c₂ q n : ℕ} (h : c₁ ≤ c₂) :
    ramTime c₁ q n ≤ ramTime c₂ q n := by
  unfold ramTime ramTimeK ramQueryIOK ramTime0
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _

theorem gs_bankSz_mul_16 {w : ℕ} (hw64 : 64 ≤ w) : 16 * bankSz w = 2 ^ w := by
  unfold bankSz
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]

theorem gs_bhAnsBudgetTight_le_sessionGameAnsBound (S : Setup) (ℓ qep n : ℕ)
    (q : (BhG S ℓ).Domain) : bhAnsBudgetTight S ℓ q ≤ sessionGameAnsBound ℓ qep n := by
  unfold sessionGameAnsBound sessionAnsSlack
  rcases q with (_ | _) | ⟨_, (((_ | _) | _) | _) | _⟩ <;> (dsimp only [bhAnsBudgetTight]; omega)

theorem gs_model_ramWidthOK_kind
    {S : Setup} {w ℓ qep : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {T_B n : ℕ}
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) (sessionIOBound ℓ qep n)) :
    RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n) := by
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  let c₁ := CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ
  let c₂ := CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
  have hT₁ : modelRAMTime S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO :=
    gs_ramTime_mono_c (Nat.le_add_right _ _)
  have hT₂ : modelRAMTimeByKind S ℓ qep b qStart qs nIO ≤ ramTime (c₁ + c₂) qTot nIO :=
    gs_ramTime_mono_c (Nat.le_add_left _ _)
  refine gs_ramWidthOK_mono ?_ hW
  dsimp only [c₁, c₂, qTot, qDR, qInst, nIO] at hT₁ hT₂ ⊢
  unfold modelAddrBudget; dsimp only; omega

theorem gs_model_nIO_lt_bankSz (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w T_B n : ℕ) (hw64 : 64 ≤ w)
    (hW : RAMWidthOK w (16 * modelAddrBudget S ℓ qep b qStart qs T_B n) (sessionIOBound ℓ qep n)) :
    16 * sessionIOBound ℓ qep n + 16 < bankSz w := by
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let nIO := sessionIOBound ℓ qep n
  have hPow := gs_bankSz_mul_16 hw64
  have hWVal := gs_ramWidthOK_lt_two_pow hW
  have hRamGe : 1024 * ((qTot + 1) * (nIO + 1)) ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
    unfold modelRAMTime ramTime ramTimeK ramQueryIOK ramTime0
    dsimp only [qTot, qDR, nIO]; omega
  have hModGe : modelRAMTime S ℓ qep b qStart qs nIO ≤ modelAddrBudget S ℓ qep b qStart qs T_B n := by
    have hM : modelRAMTime S ℓ qep b qStart qs nIO ≤
        ramTime (CryptoVerification.E2E.bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ +
          CryptoVerification.E2E.bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ) qTot nIO :=
      gs_ramTime_mono_c (Nat.le_add_right _ _)
    unfold modelAddrBudget; dsimp only [qTot, qDR, qInst, nIO] at hM ⊢; omega
  have hN1 : nIO + 1 ≤ (qTot + 1) * (nIO + 1) := by
    calc nIO + 1 = 1 * (nIO + 1) := (Nat.one_mul _).symm
      _ ≤ (qTot + 1) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
  have hMul : 16 * (1024 * (nIO + 1)) ≤
      (16 * modelAddrBudget S ℓ qep b qStart qs T_B n + nIO + 1) * (w + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  dsimp only [nIO] at hMul hWVal ⊢; omega

theorem gs_model_sr2_le_bankSz {S : Setup} {ℓ qep : ℕ} {b : QueryBudget}
    {qStart : ℕ} {qs : ℕ → ℕ} {w n S_R2 : ℕ} (hw64 : 64 ≤ w)
    (hW_kind : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hSR2 : S_R2 ≤
      2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
        sessionIOBound ℓ qep n + 2) :
    S_R2 ≤ bankSz w := by
  have hPow := gs_bankSz_mul_16 hw64
  have hWVal := gs_ramWidthOK_lt_two_pow hW_kind
  have hPos : 2 ≤ 2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) := by
    have hM1 : 1 ≤ modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) := by
      unfold modelRAMTime ramTime ramTimeK ramQueryIOK ramTime0; dsimp only; omega
    omega
  have hMul : 16 * S_R2 ≤ (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)) +
      sessionIOBound ℓ qep n + 1) * 32 := by omega
  have h1 := le_trans hMul (Nat.mul_le_mul_left _ (by omega : 32 ≤ w + 1))
  omega

theorem gs_model_capsFit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (w n c2_exec : ℕ) (hw64 : 64 ≤ w)
    (hW_kind : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hc2Le : c2_exec ≤ modelStepCostMin S ℓ qep b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let b_ki := keyIndReductionBudget S qStart b
    c2_exec < 2 ^ w ∧
    min b_ki.q_ro b_ki.q_total < 2 ^ w ∧ min S.N_send_tot b_ki.q_total < 2 ^ w ∧
    min S.N_recv_tot b_ki.q_total < 2 ^ w ∧ min b_ki.q_on b_ki.q_total < 2 ^ w ∧
    b_ki.q_total < 2 ^ w ∧ qTot < 2 ^ w ∧
    bhKindCounts b qStart qDR 0 < 2 ^ w ∧ bhKindCounts b qStart qDR 1 < 2 ^ w := by
  intro qDR qTot b_ki
  let nIO := sessionIOBound ℓ qep n
  have hPow := gs_bankSz_mul_16 hw64
  have hWVal := gs_ramWidthOK_lt_two_pow hW_kind
  have hMRamLt : modelRAMTime S ℓ qep b qStart qs nIO < bankSz w := by
    have hM : 16 * modelRAMTime S ℓ qep b qStart qs nIO ≤
        (2 * (modelRAMTime S ℓ qep b qStart qs nIO +
          modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 1) * (w + 1) := by
      have : 16 * modelRAMTime S ℓ qep b qStart qs nIO ≤
          modelRAMTime S ℓ qep b qStart qs nIO * (w + 1) := by
        calc 16 * modelRAMTime S ℓ qep b qStart qs nIO
            = modelRAMTime S ℓ qep b qStart qs nIO * 16 := Nat.mul_comm _ _
          _ ≤ modelRAMTime S ℓ qep b qStart qs nIO * (w + 1) := Nat.mul_le_mul_left _ (by omega)
      exact le_trans this (Nat.mul_le_mul_right _ (by omega))
    dsimp only [nIO] at hM ⊢; omega
  have hQTotLt : qTot < bankSz w := by
    have h1 : qTot + 1 ≤ modelRAMTime S ℓ qep b qStart qs nIO := by
      have hMul : qTot + 1 ≤ (qTot + 1) * (nIO + 1) := Nat.le_mul_of_pos_right _ (by omega)
      unfold modelRAMTime ramTime ramTimeK ramQueryIOK ramTime0; dsimp only [qTot, qDR, nIO] at hMul ⊢; omega
    omega
  have hC2Lt : c2_exec < bankSz w := by
    have h1 : c2_exec ≤ ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO := by
      have hC : modelStepCostMin S ℓ qep b qStart qs ≤
          ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO := by
        unfold ramTime ramTimeK ramQueryIOK ramTime0; omega
      exact le_trans hc2Le hC
    have h2 : ramTime (modelStepCostMin S ℓ qep b qStart qs) qTot nIO ≤
        modelRAMTime S ℓ qep b qStart qs nIO :=
      gs_ramTime_mono_c (Nat.min_le_left _ _)
    omega
  have hBkiTot : b_ki.q_total ≤ 2 * qTot := by
    dsimp [b_ki, qTot]; unfold keyIndReductionBudget; dsimp only
    have := Nat.min_le_left qStart S.N_send_tot; omega
  have hCnt0 : bhKindCounts b qStart qDR 0 ≤ qTot := by dsimp [bhKindCounts, qTot]; omega
  have hCnt1 : bhKindCounts b qStart qDR 1 ≤ qTot := by dsimp [bhKindCounts, qTot]; omega
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem gs_isQueryBoundP_min {ι : Type} {T : OracleSpec ι} {α : Type}
    {P : ι → Prop} [DecidablePred P] {X : OracleComp T α} {a b : ℕ}
    (ha : IsQueryBoundP X P a) (hb : IsQueryBoundP X P b) :
    IsQueryBoundP X P (min a b) := by
  by_cases h : a ≤ b
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right (le_of_not_ge h)]

theorem gs_isQueryBoundP_or_add {ι : Type} {T : OracleSpec ι}
    {P₁ P₂ P₃ : ι → Prop} [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (hImp : ∀ t, P₁ t → P₂ t ∨ P₃ t) {α : Type} (X : OracleComp T α) {a b : ℕ}
    (ha : IsQueryBoundP X P₂ a) (hb : IsQueryBoundP X P₃ b) :
    IsQueryBoundP X P₁ (a + b) := by
  induction X using OracleComp.inductionOn generalizing a b with
  | pure _ => simp
  | query_bind t mx ih =>
      rw [isQueryBoundP_query_bind_iff] at ha hb ⊢
      have hStep : ∀ (P : ι → Prop) [DecidablePred P] {n : ℕ},
          (∀ u, IsQueryBoundP (mx u) P (if P t then n - 1 else n)) →
          ∀ u, IsQueryBoundP (mx u) P n := fun P _ _ h u => by
        by_cases hp : P t
        · exact isQueryBoundP_mono_nat (by simpa only [hp, ↓reduceIte] using h u) (Nat.sub_le _ _)
        · simpa only [hp, ↓reduceIte] using h u
      by_cases h1 : P₁ t
      · rcases hImp t h1 with h2 | h3
        · have haPos : 1 ≤ a := by rcases ha.1 with hn | hp; exact absurd h2 hn; omega
          refine ⟨Or.inr (by omega), fun u => ?_⟩
          simp only [h1, ↓reduceIte]
          exact isQueryBoundP_mono_nat
            (ih u (by simpa only [h2, ↓reduceIte] using ha.2 u) (hStep P₃ hb.2 u)) (by omega)
        · have hbPos : 1 ≤ b := by rcases hb.1 with hn | hp; exact absurd h3 hn; omega
          refine ⟨Or.inr (by omega), fun u => ?_⟩
          simp only [h1, ↓reduceIte]
          exact isQueryBoundP_mono_nat
            (ih u (hStep P₂ ha.2 u) (by simpa only [h3, ↓reduceIte] using hb.2 u)) (by omega)
      · refine ⟨Or.inl h1, fun u => ?_⟩
        simp only [h1, ↓reduceIte]
        exact ih u (hStep P₂ ha.2 u) (hStep P₃ hb.2 u)

theorem gs_bhTargetAdvPerInstanceBounded_to_flat {S : Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    IsQueryBoundP B_A (fun q => liftPred (fun _ => true) q = true) qTot ∧
    IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true)
      (bhKindCounts b qStart qDR 0) ∧
    IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true)
      (bhKindCounts b qStart qDR 1) := by
  intro qDR qTot
  have hTotG : IsQueryBoundP B_A (fun q => liftPred (fun _ => true) q = true) qTot :=
    gs_isQueryBoundP_or_add
      (fun q hq => by
        rcases q with u | ((kq | cq) | ⟨i, sq⟩)
        · simp [liftPred] at hq
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr rfl)
      B_A (gs_isQueryBoundP_or_add (fun _ h => h) B_A hBh.tot hBh.start) hBh.dr
  have hK1 : IsQueryBoundP B_A
      (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true)
      (bhKindCounts b qStart qDR 1) := by
    refine gs_isQueryBoundP_min
      (aflIsQueryBoundP_mono_pred (fun q hq => ?_) B_A hBh.ro)
      (aflIsQueryBoundP_mono_pred (fun q hq => ?_) B_A hBh.tot)
    · rcases q with u | ((kq | cq) | ⟨i, sq⟩)
      · simp [liftPred] at hq
      · cases kq <;> first | rfl | simp [bhQueryKind, liftPred] at hq
      · simp [bhQueryKind, liftPred] at hq
      · simp [bhQueryKind, liftPred] at hq
    · rcases q with u | ((kq | cq) | ⟨i, sq⟩)
      · simp [liftPred] at hq
      · rfl
      · simp [bhQueryKind, liftPred] at hq
      · simp [bhQueryKind, liftPred] at hq
  have hKiOnMin : IsQueryBoundP B_A
      (fun q => CryptoVerification.E2E.bhClassifyTarget
        (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true)
      (min b.q_on b.q_total) :=
    gs_isQueryBoundP_min hBh.on
      (aflIsQueryBoundP_mono_pred (fun q hq => by
        rcases q with u | ((kq | cq) | ⟨i, sq⟩)
        · cases hq
        · rfl
        · cases hq
        · cases hq) B_A hBh.tot)
  have hK0 : IsQueryBoundP B_A
      (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true)
      (bhKindCounts b qStart qDR 0) := by
    refine gs_isQueryBoundP_or_add
      (P₂ := fun q =>
        CryptoVerification.E2E.bhClassifyTarget
          (fun kq => !(kq matches .roQuery _)) (fun _ => false) (fun _ => false) q = true ∨
        CryptoVerification.E2E.bhClassifyTarget
          (fun _ => false) (fun _ => true) (fun _ => false) q = true)
      (fun q hq => ?_) B_A
      (gs_isQueryBoundP_or_add (fun _ h => h) B_A hKiOnMin hBh.start) hBh.dr
    rcases q with u | ((kq | cq) | ⟨i, sq⟩)
    · simp [liftPred] at hq
    · left; left; cases kq <;> first | rfl | simp [bhQueryKind, liftPred] at hq
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr rfl
  exact ⟨hTotG, hK0, hK1⟩

theorem gs_keyIndMPrimRAMWithin_mono_D {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {w n T D₁ D₂ q_ki q_mp : ℕ} {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
    (hD : D₁ ≤ D₂) (h : KeyIndMPrimRAMWithin ℓ Pt S MP w n T D₁ q_ki q_mp oa) :
    KeyIndMPrimRAMWithin ℓ Pt S MP w n T D₂ q_ki q_mp oa := by
  obtain ⟨⟨g, hq1, hq2, ⟨Sp, r, prog, dOut, hBits, hRun⟩, hEq⟩, hFit⟩ := h
  exact ⟨⟨g, hq1, hq2, ⟨Sp, r, prog, dOut, le_trans hBits hD, hRun⟩, hEq⟩, hFit⟩

theorem gs_keyIndMPrimRAMWithinWords_mono_D {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {w n T D₁ D₂ q_ki q_mp W : ℕ} {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
    (hD : D₁ ≤ D₂) (h : KeyIndMPrimRAMWithinWords ℓ S MP w n T D₁ q_ki q_mp W oa) :
    KeyIndMPrimRAMWithinWords ℓ S MP w n T D₂ q_ki q_mp W oa := by
  obtain ⟨⟨g, hq1, hq2, ⟨Sp, r, prog, dOut, hBits, hRun⟩, hEq⟩, hFit⟩ := h
  exact ⟨⟨g, hq1, hq2, ⟨Sp, r, prog, dOut, le_trans hBits hD, hRun⟩, hEq⟩, hFit⟩

theorem gs_ramProgram_len_le_bits {r : ℕ} (p : RAMProgram r) : p.length ≤ ramProgramBits p := by
  unfold ramProgramBits
  suffices p.length ≤ (p.map ramInstrBits).sum by omega
  induction p with
  | nil => simp
  | cons ins rest ih =>
      have hPos : 1 ≤ ramInstrBits ins := by
        cases ins with
        | branch cnd _ => cases cnd <;> (dsimp [ramInstrBits]; omega)
        | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | rand _ _
        | query _ _ _ _ | «macro» _ _ _ _ _ | halt _ _ => dsimp [ramInstrBits]; omega
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem gs_ramCanonQueriesWhere_mono {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {P₁ P₂ : ℕ → List Bool → Prop} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    (hImp : ∀ rawLen bs, P₁ rawLen bs → P₂ rawLen bs) :
    ∀ (fuel : ℕ) {c : RAMCfg r},
      ramCanonQueriesWhere W w P₁ p T ansW fuel c →
      ramCanonQueriesWhere W w P₂ p T ansW fuel c
  | 0, _, _ => trivial
  | fuel + 1, c, h => by
      dsimp only [ramCanonQueriesWhere] at h ⊢
      refine ⟨?_, fun st hst => ?_⟩
      · cases hpc : p[c.pc]? with
        | none => trivial
        | some ins =>
            cases ins with
            | query _ _ _ _ => intro hPre; rw [hpc] at h; exact hImp _ _ (h.1 hPre)
            | _ => trivial
      · have hst' := h.2 st hst
        cases st with
        | next _ => exact gs_ramCanonQueriesWhere_mono hImp fuel hst'
        | fault => trivial
        | halt _ _ => trivial

theorem gs_ramPhaseCanonQueriesWhere_mono {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} {P₁ P₂ : ℕ → List Bool → Prop} {p : RAMProgram r} {ansW : W.Domain → ℕ}
    {snap : RAMSnapshot r} {inp : List Bool}
    (hImp : ∀ rawLen bs, P₁ rawLen bs → P₂ rawLen bs)
    (h : RAMPhaseCanonQueriesWhere W w P₁ p T ansW snap inp) :
    RAMPhaseCanonQueriesWhere W w P₂ p T ansW snap inp :=
  fun c₀ hL => gs_ramCanonQueriesWhere_mono hImp T (h c₀ hL)

end SharedHelpers

/-! ## §2. Concrete `#66 kindRed` Low-PC Bound & Model Clause-1 Closer (`≤ 2 ^ 28`) -/

section ConcreteModelClause1

private theorem advQuerySitesAux_length_eq_progQueryCount_gs {r : ℕ} :
    ∀ (pc₀ : ℕ) (p : RAMProgram r), (advQuerySitesAux pc₀ p).length = progQueryCount p
  | _, [] => rfl
  | pc₀, ins :: rest => by
      have ih := advQuerySitesAux_length_eq_progQueryCount_gs (pc₀ + 1) rest
      cases ins <;> simp [advQuerySitesAux, progQueryCount, List.countP_cons,
        Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isQueryInstr, ih]

private theorem advHaltSitesAux_length_eq_progHaltCount_gs {r : ℕ} :
    ∀ (pc₀ : ℕ) (p : RAMProgram r), (advHaltSitesAux pc₀ p).length = progHaltCount p
  | _, [] => rfl
  | pc₀, ins :: rest => by
      have ih := advHaltSitesAux_length_eq_progHaltCount_gs (pc₀ + 1) rest
      cases ins <;> simp [advHaltSitesAux, progHaltCount, List.countP_cons,
        Computational.Proofs.WordRAM.Form1.Composition.CompRelocWeight.isHaltInstr, ih]

private theorem zeroStepAtZero_apply_eq_gs (qTot : ℕ) (R : OracleRAMTransducer)
    (f : OracleRAMTransducer → ℕ) (h : f { R with tStep := 0 } = f R) :
    f (zeroStepAtZero qTot R) = f R := by
  unfold zeroStepAtZero
  by_cases hq : qTot = 0 <;> simp only [hq, ↓reduceIte]
  exact h

/-- Exact low-PC (`< 2 ^ 25`) relocation bit bound for `#66 kindRed` (`≤ 118,600,000` bits). -/
private theorem haltedKindWideTransducer_relocBitsLowPC_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (res : HaltedKindRedCodeResidualWide S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW))
    (hrc : res.rc = kindNatRC S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW)) :
    let R_kind := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs
      (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW) res
    relocTransducer1BitsLowPC R_kind ≤ 118600000 ∧
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 := by
  dsimp only [haltedKindWideTransducer, haltedKindWideBaseTransducer]
  rw [hrc]
  let qDR := ∑ i ∈ Finset.range qStart, qs i
  let qInst := Finset.sup (Finset.range qStart) qs
  let qTot := b.q_total + qStart + qDR
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  let Rk := haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart qDR qInst
  let E := compFullEMF ℓ Pt w (extraTblOfTwoOps twoOps)
  let EC := concreteExtCodeC (O := atomicPureOps ℓ Pt)
    (compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) qcs.qc
  let rc := kindNatRC S ℓ MP qep w n hWin b qStart qs twoOps qcs
  let R_kind := zeroStepAtZero qTot (withKindFuels (compileRedB 35 w E EC Rk rc) [res.f0, res.f1])
  change relocTransducer1BitsLowPC R_kind ≤ 118600000 ∧
    R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203
  obtain ⟨hLen, _, hDesc, hQW⟩ := kindTransducer_raw_stats_of_uCompG S ℓ MP qep w n hWin hLaw
    hPtW b qStart qs hW qTot res.f0 res.f1
    (redsHalted_kindRed_cresLe (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
      b qStart qDR qInst)
  change R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length ≤ 600203 at hLen
  change R_kind.descBits ≤ 64030312 at hDesc
  have hE : PlainExt E := plainExt_compFullEMFInst ℓ Pt w hWin
  have hS : ∀ s, PlainGen
      ((compKindSampCode S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).gS s) :=
    fun s => plainGen_atomicSampCodeR (hwPos hWin) rfl s
  have hQ : QueryCountsOK qcs.qc
      (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin))
      (kindMTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) :=
    queryCountsOK_compKindQueryCode17 S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin) (hwFour hWin)
  have hP1 := plainProg_compInitPC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compNatHB (sessionIOBound ℓ qep n)) (compReq E EC Rk.init)
    Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst.kindXI
    (compLen E EC Rk.init)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTDI w)
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTSI 3
  have hP2 := plainProg_compHandlePC S ℓ w Pt (hwFour hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rk.handle)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst.kindXS
      ((redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart qDR qInst).kindRed.handle.cost)
      (sessionIOBound ℓ qep n))
    (compLen E EC Rk.handle)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTDS w
      (sessionIOBound ℓ qep n))
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTSS ℓ) 3
  have hP3 := plainProg_compFinishPC ℓ w Pt (hwPos hWin) (compNatFB (sessionIOBound ℓ qep n))
    (compReq E EC Rk.finish)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedKindCostInst.kindXF
      ((redsHalted (Pt := Pt) S ℓ MP.P MP.sP.C MP.sP.K qep MP.sP.decT MP.sP.encT
        b qStart qDR qInst).kindRed.finish.cost))
    (compLen E EC Rk.finish)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTDF w)
    Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers.compNatTSF 3
  obtain ⟨hQ1, hH1, _⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.init hP1.1 hP1.2 Rk.init
  obtain ⟨hQ2, hH2, _⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.step hP2.1 hP2.2 Rk.handle
  obtain ⟨hQ3, hH3, _⟩ := compilePhase_counts_le w E hE _ hS qcs.qc _ _ _ hQ rc.fin hP3.1 hP3.2 Rk.finish
  have hQSum := hQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) 1 1
    (fun _ _ => le_rfl) (fun _ => le_rfl)
  change compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.init +
      compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.handle +
      compQW (kindQTag S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)) Rk.finish ≤ 80 * 1 + 3 * 1 at hQSum
  have hQ1eq : progQueryCount R_kind.initP = progQueryCount (compilePhase w E EC rc.init Rk.init) :=
    zeroStepAtZero_apply_eq_gs qTot _ (fun X => progQueryCount X.initP) rfl
  have hQ2eq : progQueryCount R_kind.handleP = progQueryCount (compilePhase w E EC rc.step Rk.handle) :=
    zeroStepAtZero_apply_eq_gs qTot _ (fun X => progQueryCount X.handleP) rfl
  have hQ3eq : progQueryCount R_kind.finishP = progQueryCount (compilePhase w E EC rc.fin Rk.finish) :=
    zeroStepAtZero_apply_eq_gs qTot _ (fun X => progQueryCount X.finishP) rfl
  have hH1eq : progHaltCount R_kind.initP = progHaltCount (compilePhase w E EC rc.init Rk.init) :=
    zeroStepAtZero_apply_eq_gs qTot _ (fun X => progHaltCount X.initP) rfl
  have hH2eq : progHaltCount R_kind.handleP = progHaltCount (compilePhase w E EC rc.step Rk.handle) :=
    zeroStepAtZero_apply_eq_gs qTot _ (fun X => progHaltCount X.handleP) rfl
  have hH3eq : progHaltCount R_kind.finishP = progHaltCount (compilePhase w E EC rc.fin Rk.finish) :=
    zeroStepAtZero_apply_eq_gs qTot _ (fun X => progHaltCount X.finishP) rfl
  have hQI := advQuerySitesAux_length_eq_progQueryCount_gs 0 R_kind.initP
  have hQH := advQuerySitesAux_length_eq_progQueryCount_gs 0 R_kind.handleP
  have hQF := advQuerySitesAux_length_eq_progQueryCount_gs 0 R_kind.finishP
  have hHI := advHaltSitesAux_length_eq_progHaltCount_gs 0 R_kind.initP
  have hHH := advHaltSitesAux_length_eq_progHaltCount_gs 0 R_kind.handleP
  have hHF := advHaltSitesAux_length_eq_progHaltCount_gs 0 R_kind.finishP
  have hRelEq : relocTransducer1BitsLowPC R_kind =
      R_kind.descBits + 90 * (R_kind.initP.length + R_kind.handleP.length + R_kind.finishP.length) +
      4929 * ((advQuerySitesAux 0 R_kind.initP).length + (advQuerySitesAux 0 R_kind.handleP).length +
        (advQuerySitesAux 0 R_kind.finishP).length) +
      1100 * ((advHaltSitesAux 0 R_kind.initP).length + (advHaltSitesAux 0 R_kind.handleP).length +
        (advHaltSitesAux 0 R_kind.finishP).length) + 360 := by
    unfold relocTransducer1BitsLowPC relocPhaseBitsLowPC OracleRAMTransducer.descBits; ring
  dsimp only [EC] at hQ1eq hQ2eq hQ3eq hH1eq hH2eq hH3eq
  exact ⟨by omega, hLen⟩

/-- Arithmetic helper: Bank-`0..3` 1-stage Model execution time + `64 * c_exec + 12 * W_exec`
fits inside `modelTimeKi`. -/
private theorem m1TimeSlack_le_modelTimeKi (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (w n T_B T_R2_tot c2_exec W_R2_tot : ℕ) (hw192 : w ≤ 192)
    (hR2_slack : 2 * T_R2_tot + 12 * W_R2_tot + 128 * c2_exec ≤
      4 * ramTime (modelStepCostMin S ℓ qep b qStart qs)
        (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) (sessionIOBound ℓ qep n) +
      2 ^ 17 * modelStepCostMin S ℓ qep b qStart qs) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    let b_ki := keyIndReductionBudget S qStart b
    m1TotalTime T_B nIO nAns w qTot T_R2_tot c2_exec b_ki.q_total +
      64 * c2_exec + 12 * W_R2_tot ≤ modelTimeKi S ℓ qep b qStart qs T_B n := by
  intro qDR qTot nAns nIO b_ki
  have hAnsLeIO : nAns ≤ nIO := by dsimp [nAns, nIO]; unfold sessionIOBound; omega
  have hBkiTot : b_ki.q_total ≤ 2 * qTot := by
    dsimp [b_ki, qTot]; unfold keyIndReductionBudget; dsimp only
    have := Nat.min_le_left qStart S.N_send_tot; omega
  have hGlue : m1StepGlueA nIO nAns w * qTot ≤ (84 * nIO + 444) * qTot :=
    Nat.mul_le_mul_right qTot (by unfold m1StepGlueA; omega)
  have hOvh : (84 * nIO + 444) * qTot + 280 * qTot + 42 * nIO + 150 ≤ linkOverhead qTot nIO := by
    unfold linkOverhead
    have h1 : 1 ≤ nIO + 1 := by omega
    have h2 : 1 ≤ qTot + 1 := by omega
    have h3 : qTot * nIO + qTot + nIO + 1 = (qTot + 1) * (nIO + 1) := by ring
    nlinarith
  unfold modelTimeKi m1TotalTime
  dsimp only [qDR, qTot, nIO] at hR2_slack hGlue hOvh hBkiTot ⊢
  omega

/-- **Exact Drop-In Closed Model Clause-1 Linker at `modelAdviceBudget = 2 ^ 28` (`32 MiB`):**
directly satisfies `ModelHeadlineClosed.modelSecureAbstract_closed`'s Clause-1 requirement
(`AdvKMPrimLinkBSlackSharedRoPureAt (Pt := Pt) modelAdviceBudget S ℓ`) via the low-PC flat
Bank-`0..3` engine (`FlatModel1Exec`, exact raw cap `512 * D_B_in + 118,740,000 ≤ ramLinkFactor * D_B_in + 2 ^ 28`). -/
theorem flatLink_model_clause1_keyInd_closed {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (S : Setup) (ℓ : ℕ) :
    AdvKMPrimLinkBSlackSharedRoPureAt (Pt := Pt) modelAdviceBudget S ℓ := by
  intro hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh hP hSpqr hSG b qStart qs hqs
    w n T_B D_B_in ansB hWin nAns nIO D_B hnMin hW hFitsD hAnsGe _hAnsLe
    qDR qInst qTot MP b_ki T_ki cAdvK Re B_A hBh hFitIO hFitKi hB_ram
  have hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
    obtain ⟨k, hk, hEq⟩ := hPtW; intro p; rw [hEq p]; exact hk
  have ⟨hw64, hw192⟩ := hWin
  have hW_kind := gs_model_ramWidthOK_kind hW
  obtain ⟨⟨Sp_A, r_A, p_A, dOut_A, hProgBits, hCompA⟩, _⟩ := hB_ram
  obtain ⟨hHaltsA0, hCanonA0, hEqA⟩ := hCompA () (by simp)
  have hHaltsA : RAMPhaseHaltsStepAt (BhGA S ℓ) w p_A T_B qTot Sp_A ansB
      (fun s => ∀ a ∈ s, a < 2 * bankSz w)
      (fun out _ => ∃ y rem, BitCodec.decode (α := Bool) out = some (y, rem))
      (RAMSnapshot.empty r_A) (BitCodec.encode ()) :=
    ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) (fun _ _ h => h) hHaltsA0
  have hCanonA : RAMPhaseCanonQueriesWhere (BhGA S ℓ) w
      (fun rawLen bs => rawLen ≤ nIO ∧ ∃ gq : (BhGA S ℓ).Domain, bs = BitCodec.encode gq)
      p_A T_B ansB (RAMSnapshot.empty r_A) (BitCodec.encode ()) :=
    gs_ramPhaseCanonQueriesWhere_mono
      (fun _ _ ⟨hL, hG⟩ => ⟨hL.trans (by dsimp [nIO]; unfold sessionIOBound sessionGameAnsBound; omega), hG⟩)
      hCanonA0
  -- Concrete `#66 kindRed` transducer (`haltedKindWideTransducer`) & low-PC bit bound (`≤ 118.6M`)
  let twoOps := compTwoOpsInst ℓ Pt w hWin
  let qcs := compKindQueryCodecSpec17 S ℓ qep w n (mpArgsOfBundle MP) hWin hLaw hPtW
  have hObl := @kindP6Obligations_spec17 Pt _ _ _ _ _ S ℓ MP qep w n hWin b qStart qs
    hLaw hPtW hS hW_kind hSG.plain_bound
  let res2 := haltedKindResidualWide17_of_obligations S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtW hS hW_kind hObl
  have hrc2 := haltedKindResidualWide17_of_obligations_rc S ℓ MP qep w n hWin b qStart qs twoOps
    hLaw hPtW hS hW_kind hObl
  let R₂ := haltedKindWideTransducer S ℓ MP qep w n hWin b qStart qs twoOps qcs res2
  obtain ⟨S_R2, T_R2_tot, c2_exec, W_R2_tot, hr₂, hSR2, hc2Le, hBudR2, hChain0, hObs0, hB2⟩ :=
    haltedKindWideTransducer_bundle S ℓ hLaw hPtW hS P C K qep decT encT Dh encPt δ_dh
      hP hSpqr hSG b qStart qs hqs w n hWin hnMin hW_kind qcs res2
  obtain ⟨hRelocR2, hL2Tot⟩ :=
    haltedKindWideTransducer_relocBitsLowPC_le S ℓ MP qep w n hWin hLaw hPtW b qStart qs
      hW_kind res2 hrc2
  -- Geometry & numeric side conditions
  have hPow := gs_bankSz_mul_16 hw64
  have hNIOLt := gs_model_nIO_lt_bankSz S ℓ qep b qStart qs w T_B n hw64 hW
  have hnLeAns : n ≤ nAns := by dsimp [nAns, sessionGameAnsBound]; omega
  have hAnsLeIO : nAns ≤ nIO := by dsimp [nIO, nAns, sessionIOBound]; omega
  let slotWords : ℕ := max (wordsFor w (nIO + nAns) + 1) 4
  have hSlotFit : 8 * slotWords ≤ bankSz w := by
    have hW1 : wordsFor w (nIO + nAns) ≤ nIO + nAns := wordsFor_le_self w (nIO + nAns)
    have hBank64 : 32 ≤ bankSz w := by
      have : 2 ^ 60 ≤ bankSz w := Nat.pow_le_pow_right (by decide) (by omega); omega
    dsimp only [slotWords]; clear * - hW1 hBank64 hNIOLt hAnsLeIO; omega
  let G_geom : FB3AGeom w slotWords := ⟨hw64, hw192, le_max_right _ _, hSlotFit⟩
  have hSR2Le : S_R2 ≤ bankSz w := gs_model_sr2_le_bankSz hw64 hW_kind hSR2
  let M : FlatModel1Params :=
    { w := w, slotWords := slotWords, n_ki := n, nIO := nIO, nAns := nAns
      c_R2_cap := c2_exec
      q_ro_cap := min b_ki.q_ro b_ki.q_total
      q_send_cap := min S.N_send_tot b_ki.q_total
      q_recv_cap := min S.N_recv_tot b_ki.q_total
      q_on_cap := min b_ki.q_on b_ki.q_total
      q_tot_cap := b_ki.q_total
      qTot_bh_cap := qTot
      cnt0_cap := bhKindCounts b qStart qDR 0
      cnt1_cap := bhKindCounts b qStart qDR 1
      r_A := r_A, p_A := p_A, R₂ := R₂, hr₂ := hr₂ }
  -- Execution time & split-aware slack inside `modelTimeKi`
  let T_exec := m1TotalTime T_B nIO nAns w qTot T_R2_tot c2_exec b_ki.q_total
  have hT_sl : T_exec + 64 * c2_exec + 12 * W_R2_tot ≤ T_ki :=
    m1TimeSlack_le_modelTimeKi S ℓ qep b qStart qs w n T_B T_R2_tot c2_exec W_R2_tot hw192 hBudR2
  have hTLe : T_exec ≤ T_ki := by clear * - hT_sl; omega
  have hcLe : c2_exec ≤ cAdvK := le_trans hc2Le (Nat.min_le_left _ _)
  -- Adversary `B_A` query counts & `M1CapsFiveOK`
  obtain ⟨hBhTot, hBhK0, hBhK1⟩ := gs_bhTargetAdvPerInstanceBounded_to_flat hBh
  obtain ⟨oa_resamp, hQB_res, hFit_res, hEq_res, hDeqRe⟩ := hB2 B_A hBh hFitIO hFitKi
  have hCaps5_init := capsFiveOK_of_resamp b_ki n c2_exec oa_resamp
    (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
      (R₂.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot))
    hQB_res hFit_res hEq_res
  -- Program length, low-PC (< 2 ^ 25), `immCapC`, and description cap (`≤ ramLinkFactor * D_B_in + 2 ^ 28`)
  have hLenA : p_A.length < 2 ^ w := by
    have h1 := gs_ramProgram_len_le_bits p_A
    dsimp only [D_B] at hFitsD; unfold Fits ramLinkFactor modelAdviceBudget at hFitsD
    clear * - h1 hProgBits hFitsD; omega
  change R₂.initP.length + R₂.handleP.length + R₂.finishP.length ≤ 600203 at hL2Tot
  have hLowPC : 27 * (R₂.initP.length + R₂.handleP.length + R₂.finishP.length) + 1000 < 2 ^ 25 := by
    clear * - hL2Tot; omega
  have hPCImm : 27 * (R₂.initP.length + R₂.handleP.length + R₂.finishP.length) + 12 * D_B_in + 1000 < immCapC := by
    have hPow192 : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by decide) hw192
    dsimp only [D_B] at hFitsD; unfold Fits ramLinkFactor modelAdviceBudget at hFitsD; unfold immCapC
    clear * - hL2Tot hFitsD hPow192; omega
  have hDB_le : 512 * D_B_in + relocTransducer1BitsLowPC R₂ + 140000 ≤ D_B := by
    change relocTransducer1BitsLowPC R₂ ≤ 118600000 at hRelocR2
    dsimp only [D_B]; unfold ramLinkFactor modelAdviceBudget
    clear * - hRelocR2; omega
  have hCapsFit := gs_model_capsFit S ℓ qep b qStart qs w n c2_exec hw64 hW_kind hc2Le
  have hNoChainR2 := haltedKindWideTransducer_noHkdf S ℓ MP qep w n hWin b qStart qs hW_kind qcs res2
  -- Drive `flatModel1_keyInd_link_slack_sharedRo` directly
  obtain ⟨advK_ram, hAdvK_words, hAdvK_mprim, _, hDeqKernel, hShared⟩ :=
    flatModel1_keyInd_link_slack_sharedRo (D_A := D_B_in) (D_B := D_B)
      M G_geom hPt MP hP hSpqr b_ki ansB hAnsGe S_R2 hSR2Le
      (le_trans (Nat.le_add_right _ _) hProgBits) hLowPC hPCImm hDB_le hLenA
      ⟨by dsimp only [M]; clear * - hL2Tot; omega,
       by dsimp only [M]; clear * - hL2Tot; omega,
       by dsimp only [M]; clear * - hL2Tot; omega⟩
      (by dsimp only [M]; clear * - hPow hNIOLt hnLeAns hAnsLeIO; omega)
      (by dsimp only [M]; clear * - hPow hNIOLt hAnsLeIO; omega)
      (fun gq => gs_bhAnsBudgetTight_le_sessionGameAnsBound S ℓ qep n gq)
      (le_trans (Nat.add_le_add_right (wordsFor_mono w (Nat.le_add_right nIO nAns)) 1) (le_max_left _ _))
      hCapsFit
      ⟨Nat.min_le_left _ _, Nat.min_le_left _ _, Nat.min_le_left _ _, le_rfl, Nat.min_le_left _ _⟩
      dOut_A hTLe hcLe hChain0 hObs0
      (mprimMinBudget ℓ) (fun _ => Nat.min_le_right _ _)
      (mprimMinBudget_shortAnsAt ℓ Pt hPt MP hP hSpqr) hNoChainR2
      B_A hHaltsA hCanonA hEqA hBhTot hBhK0 hBhK1 hFitIO hCaps5_init le_rfl
  exact ⟨T_exec, c2_exec, W_R2_tot, advK_ram, hT_sl, hcLe, hAdvK_mprim, hAdvK_words,
    hDeqRe.trans ((deqOnAnsAt.of_eqOnAnsAt hEq_res).trans hDeqKernel), hShared⟩

end ConcreteModelClause1

end Computational.Proofs.WordRAM.Form1.FlatLink.GenericStage
