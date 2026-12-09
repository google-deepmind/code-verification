/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ConcreteBenchmark
public import Computational.Specifications.LibsignalCli.HeadlineKeygenClean
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
import Computational.Proofs.LibsignalCli.ConcreteX25519Hop2
import Computational.Proofs.LibsignalCli.ProcessWellBehaved
import Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs

/-!
# Concrete `Assumptions → Guarantees` Benchmark Proofs (`ConcreteBenchmarkProofs`)

**Checked by Lean.** Proof-side companion to
`Computational/Specifications/LibsignalCli/ConcreteBenchmark.lean`:

1. Proves `SetupMatchesKeygen benchmarkSetup`, monotonicity of `cliKeygenAddrBudget` and
   `sessionIOBound` in `ℓ`, concrete `RAMWidthOK 128` at `ℓ = 1024, T_A = 2 ^ 64, D_A = 2 ^ 32`
   (yielding `benchmarkBudget ℓ hℓ` for every `ℓ ≤ 1024`), and explicit concrete step/advice
   ceilings (`T_ki ≤ 2^65`, `T_prim ≤ 2^66`, `T_sess ≤ 2^65`, `D_B, D_prim, D_sessH ≤ 2^43`).
2. Reuses `#1696`'s unconditional X25519 hop-2 subgroup collision bounds (`ConcreteX25519Hop2`)
   and L4-decoupled process well-behavedness theorem (`cliProcessWellBehaved_of_elfCorrect` in
   `ProcessWellBehaved.lean`) with `0 sorry` and strictly `std3` axioms.
3. Proves the concrete Clause 1 and Clause 2 total numerical bounds `≤ 1 / 4` (actual total
   `≈ 2^-17.95`) and derives `cli_benchmark_clause1` and `cli_benchmark_clause2` (plus
   `_of_elfCorrect` and `_of_wellBehaved` variants) from `CliPqxdhBinaryCorrect` and
   `CliBinaryKeygenSecure`.
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

open Arm64.Process (ElfImage)
open MainSecurity (Fits linkOverhead ramLinkFactor)
open MainSecurity.RAMBound (RAMWidthOK ramQueryIOK ramTime ramTime0 ramTimeK ramWireMax)
open MainSecurity.Complexity (AdmissibleBudget CliAdvice ramWidthOK_iff_lt_pow)
open SignalPqxdh (QueryBudget Setup pqxdhKeyIndBoundActive)
open SignalPqxdh.Security (kemDecapsFailureTermActive pqxdhKeyIndAdvantageBoundActiveδ
  stepCostBudgetRAM)
open SignalPqxdh.Security.Abstract (SetupFits32 pqxdhAddrBudget pqxdhTimeH)
open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (macForgeryProb)
open CryptoGames.Ratchet.LibsignalSim (forgedEpochStartSpuriousStepTerm
  rootKdfForgedEpochStartUnit rootKdfSpuriousStepUnit spuriousStepTerm)
open CryptoGames.RFC7748 (X25519Pt x25519Delta x25519Dh x25519EncPt)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoVerification.LibsignalSession (fsSlotCount macForgeryTerm)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect CliPqxdhElfCorrect
  CliReachesSampleNttStuckKeygen cliRun realPEParamsWithKeygen)
open CryptoVerification.E2E (SetupMatchesKeygen bhAdapterCostBudget bhAdapterCostBudgetByKind
  bhE2ECostBudget bhE2ECostBudgetByKindN bhE2ECostBudgetMin bhE2ECostBudgetMin_le_unsplit
  bhE2ECostBudgetSplit epoch0ChainForgeryTerm eps0IdealUnit hop2CreateCollTerm
  keyIndReductionBudget refineConst spkSwapCreationPointHitTerm spkSwapHiddenScalarGuessTerm
  spkSwapHybridCount spkSwapSpuriousStepTerm)
open CryptoVerification.E2E.Abstract (KeygenCliScenario MultiSessionQueryProfile
  cliAdapterStepCostMin cliAddrBudget cliKeygenAdapterStepCostMin cliKeygenAddrBudget
  cliKeygenTimeAdapted cliKeygenTimeKi cliKeygenTimeSess cliTimeAdapted cliTimeKi cliTimeSess
  fig8AuthScalarBound fig8PrivScalarBound fsAuthSlotScalarBound
  fsPrivScalarBound fsRatchetCostBudgetA hiddenSaltScalarBound modelAddrBudget
  modelStepCostMin modelTimeKi modelTimeSess ratchetCostBudgetA ratchetFsAdapterBudgetA
  sessionAbstractBound sessionAnsSlack sessionCostSum sessionGameAnsBound sessionIOBound
  sessionPrimCap sessionStepTimeMax sessionTimeH spkHopBudgetA spkLeakRedUBudgetA)
open CryptoVerification.LibsignalCli.Abstract (CliBinaryKeygenSecure)
open CryptoVerification.LibsignalCli.Readable (CliProcessWellBehaved)
open CryptoVerification.LibsignalCli.Concrete (PqxdhMPrimConcreteAssumptions
  SessionMPrimConcreteAssumptions)
open CryptoVerification.LibsignalCli.Benchmark (BenchmarkClause1Assumptions
  BenchmarkClause2Assumptions BenchmarkKemStatisticalAssumptions BenchmarkMacRegularityAssumptions
  BenchmarkSampleNttRare CliBinaryBenchmarkClause1 CliBinaryBenchmarkClause2
  benchmarkAdvice benchmarkDB benchmarkDPrim benchmarkDSessH benchmarkEpsKeyIndReal
  benchmarkEpsRo benchmarkEpsTarget benchmarkKemNoiseGap benchmarkMacUnitBound
  benchmarkMaxMsgLen benchmarkN benchmarkPqxdhEps benchmarkQep benchmarkQueries
  benchmarkSampleNttCap benchmarkSessEps benchmarkSetup benchmarkSpqrKemDelta
  benchmarkSteps benchmarkTKi benchmarkTPrim benchmarkTSess benchmarkW)
open Computational.Proofs.LibsignalCli.ConcreteX25519Hop2 (
  hop2CreateCollTerm_x25519_le spkSwapCreationPointHitTerm_x25519_le
  spkSwapHiddenScalarGuessTerm_x25519_le
)
open Computational.Proofs.LibsignalCli.ProcessWellBehaved (cliProcessWellBehaved_of_elfCorrect)
open Computational.Proofs.WordRAM.Abstract.ConcreteProfileProofs (
  cliBinaryKeygen_concrete_secure_clause1 cliBinaryKeygen_concrete_secure_clause2
  pqxdhAddrBudget_le_unsplit)

namespace Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs

/-! ## 1. Setup validity, `ℓ`-monotonicity, concrete `RAMWidthOK 128`, and budget ceilings -/

theorem benchmarkSetup_matchesKeygen : SetupMatchesKeygen benchmarkSetup := by
  dsimp [SetupMatchesKeygen, SetupFits32, benchmarkSetup]
  omega

private theorem sessionIOBound_mono_ell {ℓ₁ ℓ₂ qep n : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    sessionIOBound ℓ₁ qep n ≤ sessionIOBound ℓ₂ qep n := by
  dsimp only [sessionIOBound, sessionGameAnsBound, sessionAnsSlack]
  omega

private theorem ramTime_mono {c₁ c₂ q n₁ n₂ : ℕ} (hc : c₁ ≤ c₂) (hn : n₁ ≤ n₂) :
    ramTime c₁ q n₁ ≤ ramTime c₂ q n₂ := by
  dsimp only [ramTime]
  gcongr

private theorem linkOverhead_mono {q n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    linkOverhead q n₁ ≤ linkOverhead q n₂ := by
  dsimp only [linkOverhead]
  gcongr

private theorem bhAdapterCostBudget_mono_ell (S : Setup) (b : QueryBudget) (qStart qDR : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    bhAdapterCostBudget S b qStart qDR ℓ₁ ≤ bhAdapterCostBudget S b qStart qDR ℓ₂ := by
  dsimp only [bhAdapterCostBudget]
  gcongr

private theorem bhAdapterCostBudgetByKind_mono_ell (S : Setup) (b : QueryBudget) (qStart qDR : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    bhAdapterCostBudgetByKind S b qStart qDR ℓ₁ ≤ bhAdapterCostBudgetByKind S b qStart qDR ℓ₂ := by
  dsimp only [bhAdapterCostBudgetByKind]
  gcongr

private theorem cliKeygenAdapterStepCostMin_mono_ell (S : Setup) (b : QueryBudget) (qStart qDR : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    cliKeygenAdapterStepCostMin S ℓ₁ b qStart qDR ≤
      cliKeygenAdapterStepCostMin S ℓ₂ b qStart qDR :=
  min_le_min (bhAdapterCostBudget_mono_ell S b qStart qDR h)
    (bhAdapterCostBudgetByKind_mono_ell S b qStart qDR h)

private theorem cliKeygenTimeAdapted_mono_ell (S : Setup) (qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    cliKeygenTimeAdapted S ℓ₁ qep b qStart qs T_A n ≤
      cliKeygenTimeAdapted S ℓ₂ qep b qStart qs T_A n := by
  dsimp only [cliKeygenTimeAdapted, cliTimeAdapted]
  have hc := cliKeygenAdapterStepCostMin_mono_ell S b qStart (∑ k ∈ Finset.range qStart, qs k) h
  dsimp only [cliKeygenAdapterStepCostMin] at hc
  have hn := sessionIOBound_mono_ell (qep := qep) (n := n) h
  have hr := ramTime_mono (q := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) hc hn
  have hl := linkOverhead_mono (q := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) hn
  gcongr

private theorem bhE2ECostBudget_mono_ell (S : Setup) (b : QueryBudget) (qStart qDR qInst qep : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    bhE2ECostBudget S b qStart qDR qInst qep ℓ₁ ≤ bhE2ECostBudget S b qStart qDR qInst qep ℓ₂ := by
  dsimp only [bhE2ECostBudget]
  gcongr

private theorem bhE2ECostBudgetSplit_mono_ell (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ₁ ≤
      bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ₂ := by
  dsimp only [bhE2ECostBudgetSplit]
  gcongr

private theorem bhE2ECostBudgetMin_mono_ell (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ₁ ≤
      bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ₂ :=
  min_le_min (bhE2ECostBudget_mono_ell S b qStart qDR qInst qep h)
    (bhE2ECostBudgetSplit_mono_ell S b qStart qDR qInst qep h)

private theorem bhE2ECostBudgetByKindN_mono_ell (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ₁ ≤
      bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ₂ := by
  dsimp only [bhE2ECostBudgetByKindN]
  gcongr

private theorem spkHopBudgetA_mono_ell (q qep : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    spkHopBudgetA q qep ℓ₁ ≤ spkHopBudgetA q qep ℓ₂ := by
  dsimp only [spkHopBudgetA]
  refine min_le_min le_rfl ?_
  gcongr

private theorem sessionCostSum_mono_ell (qep q : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    sessionCostSum ℓ₁ qep q ≤ sessionCostSum ℓ₂ qep q := by
  dsimp only [sessionCostSum]
  have hs := spkHopBudgetA_mono_ell q qep h
  omega

private theorem sessionTimeH_mono_ell (qep q : ℕ) {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (n : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    sessionTimeH ℓ₁ qep q T₁ n ≤ sessionTimeH ℓ₂ qep q T₂ n := by
  dsimp only [sessionTimeH, sessionStepTimeMax, sessionPrimCap]
  have hc := sessionCostSum_mono_ell qep q h
  have hn := sessionIOBound_mono_ell (qep := qep) (n := n) h
  have hr := ramTime_mono (q := q + 2) hc hn
  have hl := linkOverhead_mono (q := q + 2) hn
  gcongr

private theorem cliKeygenAddrBudget_mono_ell (S : Setup) (qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    cliKeygenAddrBudget S ℓ₁ qep b qStart qs T_A n ≤
      cliKeygenAddrBudget S ℓ₂ qep b qStart qs T_A n := by
  dsimp only [cliKeygenAddrBudget, cliAddrBudget, modelAddrBudget]
  have hAd := cliKeygenTimeAdapted_mono_ell S qep b qStart qs T_A n h
  dsimp only [cliKeygenTimeAdapted] at hAd
  have hMin := bhE2ECostBudgetMin_mono_ell S b qStart (∑ k ∈ Finset.range qStart, qs k)
    (Finset.sup (Finset.range qStart) qs) qep h
  have hKind := bhE2ECostBudgetByKindN_mono_ell S b qStart (∑ k ∈ Finset.range qStart, qs k)
    (Finset.sup (Finset.range qStart) qs) qep h
  have hBoth : bhE2ECostBudgetMin S b qStart (∑ k ∈ Finset.range qStart, qs k)
        (Finset.sup (Finset.range qStart) qs) qep ℓ₁ +
      bhE2ECostBudgetByKindN S b qStart (∑ k ∈ Finset.range qStart, qs k)
        (Finset.sup (Finset.range qStart) qs) qep ℓ₁ ≤
      bhE2ECostBudgetMin S b qStart (∑ k ∈ Finset.range qStart, qs k)
        (Finset.sup (Finset.range qStart) qs) qep ℓ₂ +
      bhE2ECostBudgetByKindN S b qStart (∑ k ∈ Finset.range qStart, qs k)
        (Finset.sup (Finset.range qStart) qs) qep ℓ₂ :=
    Nat.add_le_add hMin hKind
  have hn := sessionIOBound_mono_ell (qep := qep) (n := n) h
  have hr := ramTime_mono (q := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) hBoth hn
  have hl := linkOverhead_mono (q := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k) hn
  have hSess := sessionTimeH_mono_ell qep (Finset.sup (Finset.range qStart) qs) (le_refl 0) n h
  gcongr

private theorem ramWidthOK_mono {w T₁ T₂ n₁ n₂ : ℕ} (hT : T₁ ≤ T₂) (hn : n₁ ≤ n₂)
    (hOK : RAMWidthOK w T₂ n₂) :
    RAMWidthOK w T₁ n₁ := by
  rw [ramWidthOK_iff_lt_pow] at hOK ⊢
  exact lt_of_le_of_lt
    (Nat.mul_le_mul_right (w + 1) (Nat.add_le_add_right (Nat.add_le_add hT hn) 1)) hOK

private theorem cliKeygenAddrBudget_le_unsplit (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let b_ki := keyIndReductionBudget S qStart b
    let nIO := sessionIOBound ℓ qep n
    let cAdapt := bhAdapterCostBudget S b qStart qDR ℓ
    let tAdapt := 4 * ramTime cAdapt qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * cAdapt
    let cBoth := bhE2ECostBudget S b qStart qDR qInst qep ℓ +
      bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ
    let tCompBoth := 4 * ramTime cBoth qTot nIO + linkOverhead qTot nIO + 2 ^ 17 * cBoth
    let cPq := stepCostBudgetRAM S b_ki
    let pqAddr := 4 * ramTime cPq b_ki.q_total (n + 2 ^ 18) +
      linkOverhead b_ki.q_total (n + 2 ^ 18) + cPq * ((n + 2 ^ 18) + 64)
    cliKeygenAddrBudget S ℓ qep b qStart qs T_A n ≤
      (T_A + tAdapt) + tCompBoth + pqAddr + sessionTimeH ℓ qep qInst 0 n := by
  dsimp only [cliKeygenAddrBudget, cliAddrBudget, modelAddrBudget, cliKeygenTimeAdapted,
    cliTimeAdapted, cliKeygenAdapterStepCostMin, cliAdapterStepCostMin]
  have hAdapt :
      min (bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ)
          (bhAdapterCostBudgetByKind S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ) ≤
        bhAdapterCostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k) ℓ :=
    Nat.min_le_left _ _
  have hE2E :
      bhE2ECostBudgetMin S b qStart (∑ k ∈ Finset.range qStart, qs k)
          (Finset.sup (Finset.range qStart) qs) qep ℓ ≤
        bhE2ECostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k)
          (Finset.sup (Finset.range qStart) qs) qep ℓ :=
    bhE2ECostBudgetMin_le_unsplit _ _ _ _ _ _ _
  have hPq := pqxdhAddrBudget_le_unsplit S (keyIndReductionBudget S qStart b) 0 (n + 2 ^ 18)
  dsimp only [ramTime] at hPq ⊢
  have hA1 := Nat.mul_le_mul_left ramTimeK hAdapt
  have hC1 := Nat.mul_le_mul_left ramTimeK (Nat.add_le_add_right hE2E
    (bhE2ECostBudgetByKindN S b qStart (∑ k ∈ Finset.range qStart, qs k)
      (Finset.sup (Finset.range qStart) qs) qep ℓ))
  omega

/-- Concrete transdichotomous addressability `RAMWidthOK 128` at the benchmark maximum
(`ℓ = 1024, T_A = 2 ^ 64, D_A = 2 ^ 32, n = 2 ^ 16`, `lhs = 76 ≤ 128`). -/
theorem benchmarkCli_widthOK128_max :
    RAMWidthOK benchmarkW
      (16 * cliKeygenAddrBudget benchmarkSetup benchmarkMaxMsgLen benchmarkQep
        benchmarkQueries.b benchmarkQueries.qStart benchmarkQueries.qs
        benchmarkSteps benchmarkN)
      (sessionIOBound benchmarkMaxMsgLen benchmarkQep benchmarkN) := by
  refine ramWidthOK_mono
    (Nat.mul_le_mul_left 16 (cliKeygenAddrBudget_le_unsplit benchmarkSetup benchmarkMaxMsgLen
      benchmarkQep benchmarkQueries.b benchmarkQueries.qStart benchmarkQueries.qs
      benchmarkSteps benchmarkN))
    le_rfl ?_
  rw [ramWidthOK_iff_lt_pow]
  have hLog16 : Nat.log 2 16 = 4 := by decide
  have hLog17 : Nat.log 2 17 = 4 := by decide
  have hLog65 : Nat.log 2 65 = 6 := by decide
  have hLog1024 : Nat.log 2 1024 = 10 := by decide
  have hLog3617 : Nat.log 2 3617 = 11 := by decide
  have hLog4096 : Nat.log 2 4096 = 12 := by decide
  have hLog8192 : Nat.log 2 8192 = 13 := by decide
  have hLog12288 : Nat.log 2 12288 = 13 := by decide
  have hLog20480 : Nat.log 2 20480 = 14 := by decide
  have hLog30720 : Nat.log 2 30720 = 14 := by decide
  have hLog32768 : Nat.log 2 32768 = 15 := by decide
  have hSum : ∑ _k ∈ Finset.range 16, (64 : ℕ) = 1024 := by norm_num
  have hSup : Finset.sup (Finset.range 16) (fun _ : ℕ => (64 : ℕ)) = 64 := by
    rw [Finset.sup_const (by decide)]
  dsimp only [bhAdapterCostBudget, bhE2ECostBudget, bhE2ECostBudgetByKindN, stepCostBudgetRAM,
    keyIndReductionBudget, sessionTimeH, sessionStepTimeMax, sessionPrimCap, sessionCostSum,
    ratchetCostBudgetA, ratchetFsAdapterBudgetA, fsRatchetCostBudgetA, spkHopBudgetA,
    spkLeakRedUBudgetA, sessionIOBound, sessionGameAnsBound, sessionAnsSlack,
    ramTime, ramTimeK, ramTime0, ramQueryIOK, linkOverhead, maxForwardJumps,
    SignalPqxdh.authMaxWireLen, benchmarkSetup, benchmarkQueries, benchmarkMaxMsgLen,
    benchmarkQep, benchmarkW, benchmarkN, benchmarkSteps,
    SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_no_opk_tot,
    SignalPqxdh.Setup.N_recv_tot, SignalPqxdh.Setup.N_send_opk_tot,
    SignalPqxdh.Setup.N_send_no_opk_tot, SignalPqxdh.Setup.N_send_tot,
    SignalPqxdh.Setup.N_sess_tot, SignalPqxdh.Setup.N_dh]
  rw [hSum, hSup]
  norm_num [hLog16, hLog17, hLog65, hLog1024, hLog3617, hLog4096, hLog8192, hLog12288, hLog20480,
    hLog30720, hLog32768]

/-- Construct the concrete `KeygenCliScenario benchmarkSetup ℓ` from
`BenchmarkKemStatisticalAssumptions` for any `ℓ ≤ benchmarkMaxMsgLen`. -/
noncomputable def benchmarkScenario (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen)
    (hKem : BenchmarkKemStatisticalAssumptions) :
    KeygenCliScenario benchmarkSetup ℓ where
  hSetup := benchmarkSetup_matchesKeygen
  hℓ := by dsimp [benchmarkMaxMsgLen] at hℓ; omega
  qep := benchmarkQep
  hKemColl := hKem.1
  ε := benchmarkKemNoiseGap
  hGap := hKem.2.1
  δ_spqr := benchmarkSpqrKemDelta
  hSpqrKem := hKem.2.2

/-- Construct the concrete `AdmissibleBudget` at `(w = 128, n = 2^16, T_A = 2^64, D_A = 2^32)`
for every plaintext length `ℓ ≤ 1024`. -/
noncomputable def benchmarkBudget (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen)
    (hKem : BenchmarkKemStatisticalAssumptions) :
    AdmissibleBudget
      ((benchmarkScenario ℓ hℓ hKem).machineReq CliAdvice.default benchmarkQueries) where
  w := benchmarkW
  n := benchmarkN
  steps := benchmarkSteps
  advice := benchmarkAdvice
  hWindow := ⟨by norm_num [benchmarkW], by norm_num [benchmarkW]⟩
  hWireMin := le_rfl
  hWidthOK :=
    ramWidthOK_mono
      (Nat.mul_le_mul_left 16 (cliKeygenAddrBudget_mono_ell _ _ _ _ _ _ _ hℓ))
      (sessionIOBound_mono_ell hℓ)
      benchmarkCli_widthOK128_max
  hAdviceFits := by
    change ramLinkFactor * benchmarkAdvice + CliAdvice.default.cli < 2 ^ benchmarkW
    dsimp [ramLinkFactor, CliAdvice.default, benchmarkW, benchmarkAdvice]
    norm_num

/-! ### Explicit concrete reduction step & advice ceilings (`ℓ ≤ 1024`) -/

private theorem benchmarkTKi_mono {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    benchmarkTKi ℓ₁ ≤ benchmarkTKi ℓ₂ := by
  dsimp only [benchmarkTKi, cliKeygenTimeKi, cliTimeKi, modelTimeKi, modelStepCostMin]
  have hAd := cliKeygenTimeAdapted_mono_ell benchmarkSetup benchmarkQep benchmarkQueries.b
    benchmarkQueries.qStart benchmarkQueries.qs benchmarkSteps benchmarkN h
  dsimp only [cliKeygenTimeAdapted] at hAd
  have hC := min_le_min
    (bhE2ECostBudgetMin_mono_ell benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
      (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
      (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs) benchmarkQep h)
    (bhE2ECostBudgetByKindN_mono_ell benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
      (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
      (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs) benchmarkQep h)
  have hn := sessionIOBound_mono_ell (qep := benchmarkQep) (n := benchmarkN) h
  have hr := ramTime_mono (q := benchmarkQueries.b.q_total + benchmarkQueries.qStart +
    ∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k) hC hn
  have hl := linkOverhead_mono (q := benchmarkQueries.b.q_total + benchmarkQueries.qStart +
    ∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k) hn
  gcongr

private theorem benchmarkTSess_mono {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    benchmarkTSess ℓ₁ ≤ benchmarkTSess ℓ₂ := by
  dsimp only [benchmarkTSess, cliKeygenTimeSess, cliTimeSess, modelTimeSess]
  exact sessionTimeH_mono_ell benchmarkQep
    (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs)
    (benchmarkTKi_mono h) benchmarkN h

private theorem benchmarkTPrim_mono {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    benchmarkTPrim ℓ₁ ≤ benchmarkTPrim ℓ₂ := by
  dsimp only [benchmarkTPrim, pqxdhTimeH]
  have hKi := benchmarkTKi_mono h
  gcongr

private theorem benchmarkAddrBudget_max_le :
    cliKeygenAddrBudget benchmarkSetup benchmarkMaxMsgLen benchmarkQep
      benchmarkQueries.b benchmarkQueries.qStart benchmarkQueries.qs
      benchmarkSteps benchmarkN ≤ 19 * 2 ^ 60 := by
  refine (cliKeygenAddrBudget_le_unsplit _ _ _ _ _ _ _ _).trans ?_
  have hLog16 : Nat.log 2 16 = 4 := by decide
  have hLog17 : Nat.log 2 17 = 4 := by decide
  have hLog65 : Nat.log 2 65 = 6 := by decide
  have hLog1024 : Nat.log 2 1024 = 10 := by decide
  have hLog3617 : Nat.log 2 3617 = 11 := by decide
  have hLog4096 : Nat.log 2 4096 = 12 := by decide
  have hLog8192 : Nat.log 2 8192 = 13 := by decide
  have hLog12288 : Nat.log 2 12288 = 13 := by decide
  have hLog20480 : Nat.log 2 20480 = 14 := by decide
  have hLog30720 : Nat.log 2 30720 = 14 := by decide
  have hLog32768 : Nat.log 2 32768 = 15 := by decide
  have hSum : ∑ _k ∈ Finset.range 16, (64 : ℕ) = 1024 := by norm_num
  have hSup : Finset.sup (Finset.range 16) (fun _ : ℕ => (64 : ℕ)) = 64 := by
    rw [Finset.sup_const (by decide)]
  dsimp only [bhAdapterCostBudget, bhE2ECostBudget, bhE2ECostBudgetByKindN, stepCostBudgetRAM,
    keyIndReductionBudget, sessionTimeH, sessionStepTimeMax, sessionPrimCap, sessionCostSum,
    ratchetCostBudgetA, ratchetFsAdapterBudgetA, fsRatchetCostBudgetA, spkHopBudgetA,
    spkLeakRedUBudgetA, sessionIOBound, sessionGameAnsBound, sessionAnsSlack,
    ramTime, ramTimeK, ramTime0, ramQueryIOK, linkOverhead, maxForwardJumps,
    SignalPqxdh.authMaxWireLen, benchmarkSetup, benchmarkQueries, benchmarkMaxMsgLen,
    benchmarkQep, benchmarkN, benchmarkSteps,
    SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_no_opk_tot,
    SignalPqxdh.Setup.N_recv_tot, SignalPqxdh.Setup.N_send_opk_tot,
    SignalPqxdh.Setup.N_send_no_opk_tot, SignalPqxdh.Setup.N_send_tot,
    SignalPqxdh.Setup.N_sess_tot, SignalPqxdh.Setup.N_dh]
  rw [hSum, hSup]
  norm_num [hLog16, hLog17, hLog65, hLog1024, hLog3617, hLog4096, hLog8192, hLog12288, hLog20480,
    hLog30720, hLog32768]

private theorem benchmarkTKi_max_le_addr :
    benchmarkTKi benchmarkMaxMsgLen ≤
      cliKeygenAddrBudget benchmarkSetup benchmarkMaxMsgLen benchmarkQep
        benchmarkQueries.b benchmarkQueries.qStart benchmarkQueries.qs
        benchmarkSteps benchmarkN := by
  dsimp only [benchmarkTKi, cliKeygenTimeKi, cliTimeKi, modelTimeKi, cliKeygenAddrBudget,
    cliAddrBudget, modelAddrBudget, modelStepCostMin]
  have hC :
      min (bhE2ECostBudgetMin benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
            (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
            (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs)
            benchmarkQep benchmarkMaxMsgLen)
          (bhE2ECostBudgetByKindN benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
            (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
            (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs)
            benchmarkQep benchmarkMaxMsgLen) ≤
        bhE2ECostBudgetMin benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
            (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
            (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs)
            benchmarkQep benchmarkMaxMsgLen +
          bhE2ECostBudgetByKindN benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
            (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
            (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs)
            benchmarkQep benchmarkMaxMsgLen :=
    (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
  have hr := ramTime_mono (q := benchmarkQueries.b.q_total + benchmarkQueries.qStart +
    ∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
    (n₁ := sessionIOBound benchmarkMaxMsgLen benchmarkQep benchmarkN)
    (n₂ := sessionIOBound benchmarkMaxMsgLen benchmarkQep benchmarkN) hC le_rfl
  omega

theorem benchmarkTKi_le (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) :
    benchmarkTKi ℓ ≤ 2 ^ 65 :=
  (benchmarkTKi_mono hℓ).trans (benchmarkTKi_max_le_addr.trans
    (benchmarkAddrBudget_max_le.trans (by norm_num)))

theorem benchmarkTSess_le (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) :
    benchmarkTSess ℓ ≤ 2 ^ 65 := by
  refine (benchmarkTSess_mono hℓ).trans ?_
  have hLe : benchmarkTSess benchmarkMaxMsgLen ≤
      cliKeygenAddrBudget benchmarkSetup benchmarkMaxMsgLen benchmarkQep
        benchmarkQueries.b benchmarkQueries.qStart benchmarkQueries.qs
        benchmarkSteps benchmarkN := by
    dsimp only [benchmarkTSess, cliKeygenTimeSess, cliTimeSess, modelTimeSess, sessionTimeH,
      cliKeygenAddrBudget, cliAddrBudget, modelAddrBudget, modelTimeKi, modelStepCostMin]
    have hC :
        min (bhE2ECostBudgetMin benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
              (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
              (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs)
              benchmarkQep benchmarkMaxMsgLen)
            (bhE2ECostBudgetByKindN benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
              (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
              (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs)
              benchmarkQep benchmarkMaxMsgLen) ≤
          bhE2ECostBudgetMin benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
              (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
              (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs)
              benchmarkQep benchmarkMaxMsgLen +
            bhE2ECostBudgetByKindN benchmarkSetup benchmarkQueries.b benchmarkQueries.qStart
              (∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
              (Finset.sup (Finset.range benchmarkQueries.qStart) benchmarkQueries.qs)
              benchmarkQep benchmarkMaxMsgLen :=
      (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
    have hr := ramTime_mono (q := benchmarkQueries.b.q_total + benchmarkQueries.qStart +
      ∑ k ∈ Finset.range benchmarkQueries.qStart, benchmarkQueries.qs k)
      (n₁ := sessionIOBound benchmarkMaxMsgLen benchmarkQep benchmarkN)
      (n₂ := sessionIOBound benchmarkMaxMsgLen benchmarkQep benchmarkN) hC le_rfl
    omega
  exact hLe.trans (benchmarkAddrBudget_max_le.trans (by norm_num))

theorem benchmarkTPrim_le (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen) :
    benchmarkTPrim ℓ ≤ 2 ^ 66 := by
  refine (benchmarkTPrim_mono hℓ).trans ?_
  have hKi : benchmarkTKi benchmarkMaxMsgLen ≤ 19 * 2 ^ 60 :=
    benchmarkTKi_max_le_addr.trans benchmarkAddrBudget_max_le
  dsimp only [benchmarkTPrim]
  have hPq : pqxdhTimeH benchmarkSetup (benchmarkQueries.b_ki benchmarkSetup)
      (benchmarkQueries.b_ki benchmarkSetup).q_ro (benchmarkTKi benchmarkMaxMsgLen)
      (benchmarkN + 2 ^ 18) ≤
      19 * 2 ^ 60 + 4 * ramTime (stepCostBudgetRAM benchmarkSetup
        (benchmarkQueries.b_ki benchmarkSetup)) (benchmarkQueries.b_ki benchmarkSetup).q_total
        (benchmarkN + 2 ^ 18) +
        linkOverhead (benchmarkQueries.b_ki benchmarkSetup).q_total (benchmarkN + 2 ^ 18) +
        stepCostBudgetRAM benchmarkSetup (benchmarkQueries.b_ki benchmarkSetup) *
          (benchmarkN + 2 ^ 18 + 64) := by
    have h0 := pqxdhAddrBudget_le_unsplit benchmarkSetup (benchmarkQueries.b_ki benchmarkSetup)
      (benchmarkTKi benchmarkMaxMsgLen) (benchmarkN + 2 ^ 18)
    have hEq : pqxdhTimeH benchmarkSetup (benchmarkQueries.b_ki benchmarkSetup)
        (benchmarkQueries.b_ki benchmarkSetup).q_ro (benchmarkTKi benchmarkMaxMsgLen)
        (benchmarkN + 2 ^ 18) =
        pqxdhAddrBudget benchmarkSetup (benchmarkQueries.b_ki benchmarkSetup)
          (benchmarkTKi benchmarkMaxMsgLen) (benchmarkN + 2 ^ 18) := by
      dsimp [pqxdhAddrBudget, MultiSessionQueryProfile.b_ki, keyIndReductionBudget, benchmarkQueries]
    rw [hEq]
    exact h0.trans (by gcongr)
  refine (Nat.mul_le_mul_left 3 hPq).trans ?_
  have hLog30720 : Nat.log 2 30720 = 14 := by decide
  have hLog32768 : Nat.log 2 32768 = 15 := by decide
  dsimp only [MultiSessionQueryProfile.b_ki, keyIndReductionBudget, stepCostBudgetRAM,
    ramTime, ramTimeK, ramTime0, ramQueryIOK, linkOverhead, SignalPqxdh.authMaxWireLen,
    benchmarkSetup, benchmarkQueries, benchmarkN,
    SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_no_opk_tot,
    SignalPqxdh.Setup.N_recv_tot, SignalPqxdh.Setup.N_send_opk_tot,
    SignalPqxdh.Setup.N_send_no_opk_tot, SignalPqxdh.Setup.N_send_tot,
    SignalPqxdh.Setup.N_sess_tot, SignalPqxdh.Setup.N_dh]
  norm_num [hLog30720, hLog32768]

theorem benchmarkDB_le : benchmarkDB ≤ 2 ^ 43 := by
  dsimp [benchmarkDB, ramLinkFactor, benchmarkAdvice, CliAdvice.default]
  norm_num

theorem benchmarkDPrim_le : benchmarkDPrim ≤ 2 ^ 43 := by
  dsimp [benchmarkDPrim, ramLinkFactor, benchmarkAdvice, CliAdvice.default]
  norm_num

theorem benchmarkDSessH_le : benchmarkDSessH ≤ 2 ^ 43 := by
  dsimp [benchmarkDSessH, ramLinkFactor, benchmarkAdvice, CliAdvice.default]
  norm_num

/-- Non-vacuity of the concrete `T_A = 2 ^ 64, w = 128, n = 2 ^ 16, D_A = 2 ^ 32` Word-RAM
budget witness for every plaintext length `ℓ ≤ 1024`. -/
theorem benchmarkBudget_nonempty (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen)
    (hKem : BenchmarkKemStatisticalAssumptions) :
    Nonempty (AdmissibleBudget
      ((benchmarkScenario ℓ hℓ hKem).machineReq CliAdvice.default benchmarkQueries)) :=
  ⟨benchmarkBudget ℓ hℓ hKem⟩

/-! ## 2. Concrete numerical bound arithmetic (`≤ 1 / 4` in both Clause 1 and Clause 2)

Unconditional X25519 hop-2 subgroup collision bounds (`hop2CreateCollTerm_x25519_le`,
`spkSwapCreationPointHitTerm_x25519_le`, `spkSwapHiddenScalarGuessTerm_x25519_le`) are imported
directly from `Computational.Proofs.LibsignalCli.ConcreteX25519Hop2`. -/

private theorem card_admissibleLastLeakGuesses_le (Δ tStar : ℕ) :
    (admissibleLastLeakGuesses Δ tStar).card ≤ tStar + 2 := by
  unfold admissibleLastLeakGuesses
  have h1 := Finset.card_insert_le (none : Option ℕ)
    ((Finset.range (tStar + 1 - Δ)).image some)
  have h2 := Finset.card_image_le (s := Finset.range (tStar + 1 - Δ)) (f := some)
  rw [Finset.card_range] at h2
  omega

private theorem card_ico_le (a b : ℕ) : (Finset.Ico a b).card ≤ b := by
  rw [Nat.card_Ico]
  omega

private theorem ennr_pow_div_eq {a b : ℕ} (h : a ≤ b) :
    (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ a = ((2 ^ (b - a) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ b)⁻¹ := by
  have hb : (2 : ℝ≥0∞) ^ b = (2 : ℝ≥0∞) ^ (b - a) * (2 : ℝ≥0∞) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [one_div, hb, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  push_cast
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem benchmark_fsAuth_le :
    fsAuthSlotScalarBound (min (2 * 64) (64 + 2)) benchmarkSessEps ≤
      1 / (2 : ℝ≥0∞) ^ 38 := by
  unfold fsAuthSlotScalarBound fsSlotCount maxForwardJumps benchmarkSessEps
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hMin : min (2 * 64) (64 + 2) = 66 := by decide
  rw [hMin, ennr_pow_div_eq (a := 64) (b := 64) le_rfl,
      ennr_pow_div_eq (a := 40) (b := 64) (by decide),
      ennr_pow_div_eq (a := 38) (b := 64) (by decide)]
  rw [show ((2 * 66 + (25000 + 1) : ℕ) : ℝ≥0∞) *
        (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ +
          2 * (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)) +
        2 * (((2 ^ (64 - 40) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) =
      (((2 * 66 + (25000 + 1)) * 3 + 2 * 2 ^ 24 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ by
    push_cast; ring]
  gcongr
  exact_mod_cast (by norm_num : (2 * 66 + (25000 + 1)) * 3 + 2 * 2 ^ 24 ≤ 2 ^ (64 - 38))

private theorem benchmark_macTerm_le (hMac : BenchmarkMacRegularityAssumptions) :
    macForgeryTerm realPEParamsWithKeygen.base.C 64 ≤ (64 : ℝ≥0∞) * benchmarkMacUnitBound := by
  unfold macForgeryTerm
  push_cast
  gcongr
  exact hMac.1

private theorem benchmark_fsPriv_le (hMac : BenchmarkMacRegularityAssumptions) :
    fsPrivScalarBound realPEParamsWithKeygen.base.C (min (2 * 64) (64 + 2)) 64 benchmarkSessEps ≤
      1 / (2 : ℝ≥0∞) ^ 36 := by
  unfold fsPrivScalarBound
  have h1 : 2 * fsAuthSlotScalarBound (min (2 * 64) (64 + 2)) benchmarkSessEps ≤
      2 * (1 / (2 : ℝ≥0∞) ^ 38) := by
    gcongr; exact benchmark_fsAuth_le
  have h2 : 4 * ((64 : ℝ≥0∞) * macForgeryProb realPEParamsWithKeygen.base.C.F) ≤
      4 * ((64 : ℝ≥0∞) * benchmarkMacUnitBound) := by
    gcongr; exact hMac.1
  refine (add_le_add h1 h2).trans ?_
  unfold benchmarkMacUnitBound
  rw [ennr_pow_div_eq (a := 38) (b := 48) (by decide),
      ennr_pow_div_eq (a := 48) (b := 48) le_rfl,
      ennr_pow_div_eq (a := 36) (b := 48) (by decide)]
  rw [show 2 * (((2 ^ (48 - 38) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 48)⁻¹) +
        4 * (64 * (((2 ^ (48 - 48) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 48)⁻¹)) =
      ((2 * 2 ^ 10 + 256 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 48)⁻¹ by push_cast; ring]
  gcongr
  exact_mod_cast (by norm_num : 2 * 2 ^ 10 + 256 ≤ 2 ^ (48 - 36))

private theorem benchmark_fig8Auth_le (hMac : BenchmarkMacRegularityAssumptions) :
    fig8AuthScalarBound realPEParamsWithKeygen.base.C benchmarkQep 64 benchmarkSessEps ≤
      1 / (2 : ℝ≥0∞) ^ 20 := by
  unfold fig8AuthScalarBound benchmarkQep
  dsimp only
  have hInner : ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((16 + 1) + 1),
      benchmarkSessEps.cka +
        (∑ _t ∈ Finset.Ico (CryptoGames.SM.Construction.healEpoch tL) ((16 + 1) + 2),
          (2 * benchmarkSessEps.prng +
            ∑ _j ∈ Finset.range (64 + 1),
              fsAuthSlotScalarBound (min (2 * 64) (64 + 2)) benchmarkSessEps)) +
        8 * macForgeryTerm realPEParamsWithKeygen.base.C 64 ≤
      (1 / (2 : ℝ≥0∞) ^ 64) +
        (19 : ℝ≥0∞) * (2 * (1 / (2 : ℝ≥0∞) ^ 64) + 65 * (1 / (2 : ℝ≥0∞) ^ 38)) +
        8 * ((64 : ℝ≥0∞) * benchmarkMacUnitBound) := by
    intro tL _
    have hSumJ :
        (∑ _j ∈ Finset.range (64 + 1),
          fsAuthSlotScalarBound (min (2 * 64) (64 + 2)) benchmarkSessEps) ≤
          65 * (1 / (2 : ℝ≥0∞) ^ 38) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      gcongr
      exact benchmark_fsAuth_le
    have hSumT :
        (∑ _t ∈ Finset.Ico (CryptoGames.SM.Construction.healEpoch tL) ((16 + 1) + 2),
          (2 * benchmarkSessEps.prng +
            ∑ _j ∈ Finset.range (64 + 1),
              fsAuthSlotScalarBound (min (2 * 64) (64 + 2)) benchmarkSessEps)) ≤
          (19 : ℝ≥0∞) * (2 * (1 / (2 : ℝ≥0∞) ^ 64) + 65 * (1 / (2 : ℝ≥0∞) ^ 38)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul' ?_ (add_le_add (by dsimp [benchmarkSessEps]; exact le_rfl) hSumJ)
      exact_mod_cast card_ico_le (CryptoGames.SM.Construction.healEpoch tL) 19
    have hM := benchmark_macTerm_le hMac
    have hCka : benchmarkSessEps.cka ≤ 1 / (2 : ℝ≥0∞) ^ 64 := le_rfl
    gcongr
  have hOuter :
      2 * ∑ tL ∈ admissibleLastLeakGuesses (2 + 1) ((16 + 1) + 1),
        (benchmarkSessEps.cka +
          (∑ _t ∈ Finset.Ico (CryptoGames.SM.Construction.healEpoch tL) ((16 + 1) + 2),
            (2 * benchmarkSessEps.prng +
              ∑ _j ∈ Finset.range (64 + 1),
                fsAuthSlotScalarBound (min (2 * 64) (64 + 2)) benchmarkSessEps)) +
          8 * macForgeryTerm realPEParamsWithKeygen.base.C 64) ≤
      2 * ((20 : ℝ≥0∞) *
        ((1 / (2 : ℝ≥0∞) ^ 64) +
          (19 : ℝ≥0∞) * (2 * (1 / (2 : ℝ≥0∞) ^ 64) + 65 * (1 / (2 : ℝ≥0∞) ^ 38)) +
          8 * ((64 : ℝ≥0∞) * benchmarkMacUnitBound))) := by
    gcongr
    refine (Finset.sum_le_sum hInner).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast card_admissibleLastLeakGuesses_le 3 18
  refine hOuter.trans ?_
  unfold benchmarkMacUnitBound
  rw [ennr_pow_div_eq (a := 64) (b := 64) le_rfl,
      ennr_pow_div_eq (a := 38) (b := 64) (by decide),
      ennr_pow_div_eq (a := 48) (b := 64) (by decide),
      ennr_pow_div_eq (a := 20) (b := 64) (by decide)]
  rw [show 2 * (20 * ((((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
        19 * (2 * (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
          65 * (((2 ^ (64 - 38) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)) +
        8 * (64 * (((2 ^ (64 - 48) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)))) =
      ((40 * (1 + 19 * (2 + 65 * 2 ^ 26) + 512 * 2 ^ 16) : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) ^ 64)⁻¹ by push_cast; ring]
  gcongr
  exact_mod_cast (by norm_num : 40 * (1 + 19 * (2 + 65 * 2 ^ 26) + 512 * 2 ^ 16) ≤ 2 ^ (64 - 20))

private theorem benchmark_fig8Priv_le (hMac : BenchmarkMacRegularityAssumptions) :
    fig8PrivScalarBound realPEParamsWithKeygen.base.C benchmarkQep 64 benchmarkSessEps ≤
      1 / (2 : ℝ≥0∞) ^ 28 := by
  unfold fig8PrivScalarBound benchmarkQep
  dsimp only
  have hStep : ∀ i ∈ Finset.range ((16 + 1) + 1),
      (∑ _tL ∈ admissibleLastLeakGuesses (2 + 1) i,
          (2 * benchmarkSessEps.cka + 2 * benchmarkSessEps.cka + 2 * benchmarkSessEps.prng)) +
        fsPrivScalarBound realPEParamsWithKeygen.base.C (min (2 * 64) (64 + 2)) 64 benchmarkSessEps +
        2 * fsPrivScalarBound realPEParamsWithKeygen.base.C (min (2 * 64) (64 + 2)) 64 benchmarkSessEps ≤
      (20 : ℝ≥0∞) * (6 * (1 / (2 : ℝ≥0∞) ^ 64)) + 3 * (1 / (2 : ℝ≥0∞) ^ 36) := by
    intro i hi
    have hiLt : i < 18 := Finset.mem_range.mp hi
    have hCka :
        (∑ _tL ∈ admissibleLastLeakGuesses (2 + 1) i,
          (2 * benchmarkSessEps.cka + 2 * benchmarkSessEps.cka + 2 * benchmarkSessEps.prng)) ≤
        (20 : ℝ≥0∞) * (6 * (1 / (2 : ℝ≥0∞) ^ 64)) := by
      simp only [Finset.sum_const, nsmul_eq_mul, benchmarkSessEps]
      have h6 : 2 * (1 / (2 : ℝ≥0∞) ^ 64) + 2 * (1 / (2 : ℝ≥0∞) ^ 64) + 2 * (1 / (2 : ℝ≥0∞) ^ 64) =
          6 * (1 / (2 : ℝ≥0∞) ^ 64) := by ring
      rw [h6]
      gcongr
      have hc := card_admissibleLastLeakGuesses_le 3 i
      exact_mod_cast (show (admissibleLastLeakGuesses 3 i).card ≤ 20 by omega)
    have hP := benchmark_fsPriv_le hMac
    calc
      _ ≤ (20 : ℝ≥0∞) * (6 * (1 / (2 : ℝ≥0∞) ^ 64)) + (1 / (2 : ℝ≥0∞) ^ 36) +
            2 * (1 / (2 : ℝ≥0∞) ^ 36) := by gcongr
      _ = (20 : ℝ≥0∞) * (6 * (1 / (2 : ℝ≥0∞) ^ 64)) + 3 * (1 / (2 : ℝ≥0∞) ^ 36) := by ring
  have hOuter :
      2 * ∑ i ∈ Finset.range ((16 + 1) + 1),
        ((∑ _tL ∈ admissibleLastLeakGuesses (2 + 1) i,
            (2 * benchmarkSessEps.cka + 2 * benchmarkSessEps.cka + 2 * benchmarkSessEps.prng)) +
          fsPrivScalarBound realPEParamsWithKeygen.base.C (min (2 * 64) (64 + 2)) 64 benchmarkSessEps +
          2 * fsPrivScalarBound realPEParamsWithKeygen.base.C (min (2 * 64) (64 + 2)) 64 benchmarkSessEps) ≤
      2 * (18 * ((20 : ℝ≥0∞) * (6 * (1 / (2 : ℝ≥0∞) ^ 64)) + 3 * (1 / (2 : ℝ≥0∞) ^ 36))) := by
    gcongr
    refine (Finset.sum_le_sum hStep).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact le_rfl
  refine hOuter.trans ?_
  rw [ennr_pow_div_eq (a := 64) (b := 64) le_rfl,
      ennr_pow_div_eq (a := 36) (b := 64) (by decide),
      ennr_pow_div_eq (a := 28) (b := 64) (by decide)]
  rw [show 2 * (18 * (20 * (6 * (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)) +
        3 * (((2 ^ (64 - 36) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹))) =
      ((36 * (120 + 3 * 2 ^ 28) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ by push_cast; ring]
  gcongr
  exact_mod_cast (by norm_num : 36 * (120 + 3 * 2 ^ 28) ≤ 2 ^ (64 - 28))

private theorem benchmark_hiddenSalt_le (hMac : BenchmarkMacRegularityAssumptions) :
    hiddenSaltScalarBound realPEParamsWithKeygen.base.C x25519Dh x25519EncPt
        benchmarkQep 64 x25519Delta benchmarkSessEps ≤
      1 / (2 : ℝ≥0∞) ^ 20 := by
  unfold hiddenSaltScalarBound benchmarkQep spuriousStepTerm x25519Delta
  dsimp only
  have hLoop12 : ∀ a : ℕ,
      (∑ _t ∈ Finset.Ico a ((16 + 1) + 2),
        (benchmarkSessEps.cka + benchmarkSessEps.prng +
          (∑ _j ∈ Finset.range 64,
            fsAuthSlotScalarBound (min (2 * 64) (64 + 2)) benchmarkSessEps) +
          2 * macForgeryTerm realPEParamsWithKeygen.base.C 64)) ≤
      (19 : ℝ≥0∞) * (2 * (1 / (2 : ℝ≥0∞) ^ 64) + 64 * (1 / (2 : ℝ≥0∞) ^ 38) +
        2 * ((64 : ℝ≥0∞) * benchmarkMacUnitBound)) := by
    intro a
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul' (by exact_mod_cast card_ico_le a 19) ?_
    have h2 : benchmarkSessEps.cka + benchmarkSessEps.prng = 2 * (1 / (2 : ℝ≥0∞) ^ 64) := by
      dsimp [benchmarkSessEps]; ring
    rw [h2]
    push_cast
    have hF := benchmark_fsAuth_le
    have hM := benchmark_macTerm_le hMac
    gcongr
  have hLoop3Inner : ∀ tL ∈ admissibleLastLeakGuesses 4 ((16 + 1) + 1),
      (∑ _par ∈ ({false, true} : Finset Bool),
        (benchmarkSessEps.cka +
          (∑ _t ∈ Finset.Ico (CryptoGames.SM.Construction.healEpoch tL) ((16 + 1) + 2),
            (benchmarkSessEps.prng +
              ∑ _j ∈ Finset.range 64,
                2 * fsAuthSlotScalarBound (min (2 * 64) (64 + 2)) benchmarkSessEps)) +
          4 * macForgeryTerm realPEParamsWithKeygen.base.C 64)) ≤
      2 * ((1 / (2 : ℝ≥0∞) ^ 64) +
        (19 : ℝ≥0∞) * ((1 / (2 : ℝ≥0∞) ^ 64) + 64 * (2 * (1 / (2 : ℝ≥0∞) ^ 38))) +
        4 * ((64 : ℝ≥0∞) * benchmarkMacUnitBound)) := by
    intro tL _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hCard2 : (({false, true} : Finset Bool).card : ℝ≥0∞) = 2 := by
      rw [show ({false, true} : Finset Bool).card = 2 by decide]
      norm_num
    rw [hCard2]
    push_cast
    have hCka : benchmarkSessEps.cka ≤ 1 / (2 : ℝ≥0∞) ^ 64 := le_rfl
    have hPrng : benchmarkSessEps.prng ≤ 1 / (2 : ℝ≥0∞) ^ 64 := le_rfl
    have hF := benchmark_fsAuth_le
    have hM := benchmark_macTerm_le hMac
    have hIco : ((Finset.Ico (CryptoGames.SM.Construction.healEpoch tL) (16 + 1 + 2)).card : ℝ≥0∞) ≤ 19 := by
      exact_mod_cast card_ico_le (CryptoGames.SM.Construction.healEpoch tL) 19
    gcongr
  have hLoop3 :
      (∑ tL ∈ admissibleLastLeakGuesses 4 ((16 + 1) + 1),
        ∑ _par ∈ ({false, true} : Finset Bool),
          (benchmarkSessEps.cka +
            (∑ _t ∈ Finset.Ico (CryptoGames.SM.Construction.healEpoch tL) ((16 + 1) + 2),
              (benchmarkSessEps.prng +
                ∑ _j ∈ Finset.range 64,
                  2 * fsAuthSlotScalarBound (min (2 * 64) (64 + 2)) benchmarkSessEps)) +
            4 * macForgeryTerm realPEParamsWithKeygen.base.C 64)) ≤
      (20 : ℝ≥0∞) * (2 * ((1 / (2 : ℝ≥0∞) ^ 64) +
        (19 : ℝ≥0∞) * ((1 / (2 : ℝ≥0∞) ^ 64) + 64 * (2 * (1 / (2 : ℝ≥0∞) ^ 38))) +
        4 * ((64 : ℝ≥0∞) * benchmarkMacUnitBound))) := by
    refine (Finset.sum_le_sum hLoop3Inner).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast card_admissibleLastLeakGuesses_le 4 18
  have hSpur : ((64 * 16 : ℕ) : ℝ≥0∞) *
      rootKdfSpuriousStepUnit realPEParamsWithKeygen.base.C.F x25519EncPt x25519Dh ≤
      (1024 : ℝ≥0∞) * benchmarkMacUnitBound := by
    have h1 := hMac.2.2.1
    rw [show ((64 * 16 : ℕ) : ℝ≥0∞) = 1024 by norm_num]
    gcongr
  have hDelta : ((16 + 1 : ℝ≥0∞) * (16 + 2)) * (1 / (2 : ℝ≥0∞) ^ 250) ≤
      (306 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    have h250 : (1 : ℝ≥0∞) / 2 ^ 250 ≤ 1 / 2 ^ 64 :=
      ENNReal.div_le_div_left (by norm_num) 1
    calc
      (16 + 1 : ℝ≥0∞) * (16 + 2) * (1 / 2 ^ 250)
          = 306 * (1 / 2 ^ 250) := by norm_num
      _ ≤ 306 * (1 / 2 ^ 64) := by gcongr
  refine (add_le_add (add_le_add (add_le_add (add_le_add (hLoop12 2) (hLoop12 3)) hLoop3) hSpur)
    hDelta).trans ?_
  unfold benchmarkMacUnitBound
  rw [ennr_pow_div_eq (a := 64) (b := 64) le_rfl,
      ennr_pow_div_eq (a := 38) (b := 64) (by decide),
      ennr_pow_div_eq (a := 48) (b := 64) (by decide),
      ennr_pow_div_eq (a := 20) (b := 64) (by decide)]
  rw [show 19 * (2 * (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
          64 * (((2 ^ (64 - 38) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
          2 * (64 * (((2 ^ (64 - 48) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹))) +
        19 * (2 * (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
          64 * (((2 ^ (64 - 38) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
          2 * (64 * (((2 ^ (64 - 48) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹))) +
        20 * (2 * ((((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
          19 * ((((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
            64 * (2 * (((2 ^ (64 - 38) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹))) +
          4 * (64 * (((2 ^ (64 - 48) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)))) +
        1024 * (((2 ^ (64 - 48) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
        306 * (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) =
      ((38 * (2 + 64 * 2 ^ 26 + 128 * 2 ^ 16) +
          40 * (1 + 19 * (1 + 128 * 2 ^ 26) + 256 * 2 ^ 16) +
          1024 * 2 ^ 16 + 306 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ by push_cast; ring]
  gcongr
  exact_mod_cast (by
    norm_num : 38 * (2 + 64 * 2 ^ 26 + 128 * 2 ^ 16) +
      40 * (1 + 19 * (1 + 128 * 2 ^ 26) + 256 * 2 ^ 16) +
      1024 * 2 ^ 16 + 306 ≤ 2 ^ (64 - 20))

/-- Single-session `sessionAbstractBound` at `(qep = 16, q = 64)` is at most `1 / 2 ^ 16`. -/
theorem benchmark_sessionAbstractBound_le (hMac : BenchmarkMacRegularityAssumptions) :
    sessionAbstractBound realPEParamsWithKeygen.base.C x25519Dh x25519EncPt
        benchmarkQep 64 x25519Delta benchmarkSessEps ≤
      1 / (2 : ℝ≥0∞) ^ 16 := by
  unfold sessionAbstractBound
  have hFig8A := benchmark_fig8Auth_le hMac
  have hFig8P := benchmark_fig8Priv_le hMac
  have hHid := benchmark_hiddenSalt_le hMac
  have hRef : refineConst realPEParamsWithKeygen.base.C x25519Dh x25519EncPt 64 benchmarkQep
      x25519Delta ≤ (1088 : ℝ≥0∞) * benchmarkMacUnitBound + (1476 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    unfold refineConst forgedEpochStartSpuriousStepTerm spuriousStepTerm benchmarkQep x25519Delta
    have hF : (64 : ℝ≥0∞) *
        rootKdfForgedEpochStartUnit realPEParamsWithKeygen.base.C.F x25519EncPt x25519Dh ≤
        64 * benchmarkMacUnitBound := by gcongr; exact hMac.2.2.2.1
    have hS : ((64 * 16 : ℕ) : ℝ≥0∞) *
        rootKdfSpuriousStepUnit realPEParamsWithKeygen.base.C.F x25519EncPt x25519Dh ≤
        1024 * benchmarkMacUnitBound := by
      rw [show ((64 * 16 : ℕ) : ℝ≥0∞) = 1024 by norm_num]
      gcongr; exact hMac.2.2.1
    have hD : ((16 + 2 : ℝ≥0∞) * (64 + 16 + 2)) * (1 / (2 : ℝ≥0∞) ^ 250) ≤
        1476 * (1 / (2 : ℝ≥0∞) ^ 64) := by
      have h250 : (1 : ℝ≥0∞) / 2 ^ 250 ≤ 1 / 2 ^ 64 := ENNReal.div_le_div_left (by norm_num) 1
      calc
        (16 + 2 : ℝ≥0∞) * (64 + 16 + 2) * (1 / 2 ^ 250) = 1476 * (1 / 2 ^ 250) := by norm_num
        _ ≤ 1476 * (1 / 2 ^ 64) := by gcongr
    calc
      _ ≤ 64 * benchmarkMacUnitBound + 1024 * benchmarkMacUnitBound +
            1476 * (1 / (2 : ℝ≥0∞) ^ 64) := add_le_add (add_le_add hF hS) hD
      _ = 1088 * benchmarkMacUnitBound + 1476 * (1 / (2 : ℝ≥0∞) ^ 64) := by ring
  have hEp0 : epoch0ChainForgeryTerm realPEParamsWithKeygen.base.C.F 64 ≤
      (64 : ℝ≥0∞) * benchmarkMacUnitBound := by
    unfold epoch0ChainForgeryTerm; push_cast; gcongr; exact hMac.2.1
  have hSpkSpur : spkSwapSpuriousStepTerm realPEParamsWithKeygen.base.C.F 64 ≤
      (64 : ℝ≥0∞) * benchmarkMacUnitBound := by
    unfold spkSwapSpuriousStepTerm; push_cast; gcongr; exact hMac.2.2.2.2
  have hX25519Sum :
      hop2CreateCollTerm x25519Dh 64 + spkSwapCreationPointHitTerm x25519Dh 64 +
          spkSwapHiddenScalarGuessTerm x25519Dh 64 ≤
        (3521 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    have h1 := hop2CreateCollTerm_x25519_le 64
    have h2 := spkSwapCreationPointHitTerm_x25519_le 64
    have h3 := spkSwapHiddenScalarGuessTerm_x25519_le 64
    have h250 : (1 : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 250 ≤ 1 / (2 : ℝ≥0∞) ^ 64 :=
      ENNReal.div_le_div_left (by norm_num) 1
    calc
      _ ≤ ((48 * 64 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) +
            ((64 + 1 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) +
            ((6 * 64 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 250) :=
          add_le_add (add_le_add h1 h2) h3
      _ = 3521 * (1 / (2 : ℝ≥0∞) ^ 250) := by push_cast; ring
      _ ≤ 3521 * (1 / (2 : ℝ≥0∞) ^ 64) := by gcongr
  have hHyb :
      (∑ _j ∈ Finset.range spkSwapHybridCount,
        (benchmarkSessEps.expandPrg + benchmarkSessEps.extractPrf)) =
        (18 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    simp only [spkSwapHybridCount, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      benchmarkSessEps]
    ring
  have hTail :
      epoch0ChainForgeryTerm realPEParamsWithKeygen.base.C.F 64 +
          (∑ _j ∈ Finset.range spkSwapHybridCount,
            (benchmarkSessEps.expandPrg + benchmarkSessEps.extractPrf)) +
          hop2CreateCollTerm x25519Dh 64 +
          spkSwapSpuriousStepTerm realPEParamsWithKeygen.base.C.F 64 +
          spkSwapCreationPointHitTerm x25519Dh 64 +
          spkSwapHiddenScalarGuessTerm x25519Dh 64 ≤
        (128 : ℝ≥0∞) * benchmarkMacUnitBound + (3539 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    rw [hHyb]
    calc
      _ = (epoch0ChainForgeryTerm realPEParamsWithKeygen.base.C.F 64 +
            spkSwapSpuriousStepTerm realPEParamsWithKeygen.base.C.F 64) +
          (18 * (1 / (2 : ℝ≥0∞) ^ 64) +
            (hop2CreateCollTerm x25519Dh 64 + spkSwapCreationPointHitTerm x25519Dh 64 +
              spkSwapHiddenScalarGuessTerm x25519Dh 64)) := by ring
      _ ≤ (64 * benchmarkMacUnitBound + 64 * benchmarkMacUnitBound) +
          (18 * (1 / (2 : ℝ≥0∞) ^ 64) + 3521 * (1 / (2 : ℝ≥0∞) ^ 64)) :=
        add_le_add (add_le_add hEp0 hSpkSpur) (add_le_add le_rfl hX25519Sum)
      _ = 128 * benchmarkMacUnitBound + 3539 * (1 / (2 : ℝ≥0∞) ^ 64) := by ring
  have hEps0 : benchmarkSessEps.rootPrg + 64 * eps0IdealUnit realPEParamsWithKeygen.base.C.F ≤
      (1 / (2 : ℝ≥0∞) ^ 64) + 64 * benchmarkMacUnitBound := by
    have hRoot : benchmarkSessEps.rootPrg ≤ 1 / (2 : ℝ≥0∞) ^ 64 := le_rfl
    gcongr
    exact hMac.2.1
  have hAll :
      (2 * fig8AuthScalarBound realPEParamsWithKeygen.base.C benchmarkQep 64 benchmarkSessEps +
          fig8PrivScalarBound realPEParamsWithKeygen.base.C benchmarkQep 64 benchmarkSessEps +
          2 * refineConst realPEParamsWithKeygen.base.C x25519Dh x25519EncPt 64 benchmarkQep
            x25519Delta +
          2 * (benchmarkSessEps.rootPrg + 64 * eps0IdealUnit realPEParamsWithKeygen.base.C.F) +
          2 * hiddenSaltScalarBound realPEParamsWithKeygen.base.C x25519Dh x25519EncPt
            benchmarkQep 64 x25519Delta benchmarkSessEps +
          2 * benchmarkSessEps.rootPrg) +
        2 * benchmarkSessEps.extractPrf +
        2 * benchmarkSessEps.extractPrf +
        2 * (epoch0ChainForgeryTerm realPEParamsWithKeygen.base.C.F 64 +
          (∑ _j ∈ Finset.range spkSwapHybridCount,
            (benchmarkSessEps.expandPrg + benchmarkSessEps.extractPrf)) +
          hop2CreateCollTerm x25519Dh 64 +
          spkSwapSpuriousStepTerm realPEParamsWithKeygen.base.C.F 64 +
          spkSwapCreationPointHitTerm x25519Dh 64 +
          spkSwapHiddenScalarGuessTerm x25519Dh 64) ≤
      2 * (1 / (2 : ℝ≥0∞) ^ 20) + (1 / (2 : ℝ≥0∞) ^ 28) +
        2 * ((1088 : ℝ≥0∞) * benchmarkMacUnitBound + 1476 * (1 / (2 : ℝ≥0∞) ^ 64)) +
        2 * ((1 / (2 : ℝ≥0∞) ^ 64) + 64 * benchmarkMacUnitBound) +
        2 * (1 / (2 : ℝ≥0∞) ^ 20) +
        6 * (1 / (2 : ℝ≥0∞) ^ 64) +
        2 * (128 * benchmarkMacUnitBound + 3539 * (1 / (2 : ℝ≥0∞) ^ 64)) := by
    have h6 : 2 * benchmarkSessEps.rootPrg + 2 * benchmarkSessEps.extractPrf +
        2 * benchmarkSessEps.extractPrf = 6 * (1 / (2 : ℝ≥0∞) ^ 64) := by
      dsimp [benchmarkSessEps]; ring
    calc
      _ = (2 * fig8AuthScalarBound realPEParamsWithKeygen.base.C benchmarkQep 64 benchmarkSessEps +
            fig8PrivScalarBound realPEParamsWithKeygen.base.C benchmarkQep 64 benchmarkSessEps +
            2 * refineConst realPEParamsWithKeygen.base.C x25519Dh x25519EncPt 64 benchmarkQep
              x25519Delta +
            2 * (benchmarkSessEps.rootPrg + 64 * eps0IdealUnit realPEParamsWithKeygen.base.C.F) +
            2 * hiddenSaltScalarBound realPEParamsWithKeygen.base.C x25519Dh x25519EncPt
              benchmarkQep 64 x25519Delta benchmarkSessEps) +
          (2 * benchmarkSessEps.rootPrg + 2 * benchmarkSessEps.extractPrf +
            2 * benchmarkSessEps.extractPrf) +
          2 * (epoch0ChainForgeryTerm realPEParamsWithKeygen.base.C.F 64 +
            (∑ _j ∈ Finset.range spkSwapHybridCount,
              (benchmarkSessEps.expandPrg + benchmarkSessEps.extractPrf)) +
            hop2CreateCollTerm x25519Dh 64 +
            spkSwapSpuriousStepTerm realPEParamsWithKeygen.base.C.F 64 +
            spkSwapCreationPointHitTerm x25519Dh 64 +
            spkSwapHiddenScalarGuessTerm x25519Dh 64) := by ring
      _ ≤ (2 * (1 / (2 : ℝ≥0∞) ^ 20) + (1 / (2 : ℝ≥0∞) ^ 28) +
            2 * ((1088 : ℝ≥0∞) * benchmarkMacUnitBound + 1476 * (1 / (2 : ℝ≥0∞) ^ 64)) +
            2 * ((1 / (2 : ℝ≥0∞) ^ 64) + 64 * benchmarkMacUnitBound) +
            2 * (1 / (2 : ℝ≥0∞) ^ 20)) +
          6 * (1 / (2 : ℝ≥0∞) ^ 64) +
          2 * (128 * benchmarkMacUnitBound + 3539 * (1 / (2 : ℝ≥0∞) ^ 64)) := by
        rw [h6]; gcongr
      _ = _ := by ring
  refine hAll.trans ?_
  unfold benchmarkMacUnitBound
  rw [ennr_pow_div_eq (a := 64) (b := 64) le_rfl,
      ennr_pow_div_eq (a := 20) (b := 64) (by decide),
      ennr_pow_div_eq (a := 28) (b := 64) (by decide),
      ennr_pow_div_eq (a := 48) (b := 64) (by decide),
      ennr_pow_div_eq (a := 16) (b := 64) (by decide)]
  rw [show 2 * (((2 ^ (64 - 20) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
        ((2 ^ (64 - 28) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ +
        2 * (1088 * (((2 ^ (64 - 48) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
          1476 * (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)) +
        2 * ((((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
          64 * (((2 ^ (64 - 48) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)) +
        2 * (((2 ^ (64 - 20) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
        6 * (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
        2 * (128 * (((2 ^ (64 - 48) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
          3539 * (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)) =
      ((4 * 2 ^ 44 + 2 ^ 36 + 2560 * 2 ^ 16 + 10038 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ by
    push_cast; ring]
  gcongr
  exact_mod_cast (by norm_num : 4 * 2 ^ 44 + 2 ^ 36 + 2560 * 2 ^ 16 + 10038 ≤ 2 ^ (64 - 16))

/-- Sum of `sessionAbstractBound` across all `16` promoted benchmark sessions is `≤ 1 / 2 ^ 12`. -/
theorem benchmark_sessionBoundSum_le (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen)
    (hKem : BenchmarkKemStatisticalAssumptions) (hMac : BenchmarkMacRegularityAssumptions) :
    (SessionMPrimConcreteAssumptions.mk (fun _ => benchmarkSessEps)).boundSumKeygen
        (benchmarkScenario ℓ hℓ hKem) benchmarkQueries ≤
      1 / (2 : ℝ≥0∞) ^ 12 := by
  dsimp only [SessionMPrimConcreteAssumptions.boundSumKeygen, benchmarkScenario, benchmarkQueries]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    16 * sessionAbstractBound realPEParamsWithKeygen.base.C x25519Dh x25519EncPt
        benchmarkQep 64 x25519Delta benchmarkSessEps
        ≤ 16 * (1 / (2 : ℝ≥0∞) ^ 16) := by gcongr; exact benchmark_sessionAbstractBound_le hMac
    _ = 1 / (2 : ℝ≥0∞) ^ 12 := by
      rw [ennr_pow_div_eq (a := 16) (b := 16) le_rfl,
          ennr_pow_div_eq (a := 12) (b := 16) (by decide)]
      push_cast; ring

/-- Concrete KEM decapsulation-failure terms (`2 * kemDecapsFailureTermActive + 2 * qDR * δ_spqr`)
are at most `1 / 2 ^ 64`. -/
theorem benchmark_kemFailureTerms_le (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen)
    (hKem : BenchmarkKemStatisticalAssumptions) :
    (benchmarkScenario ℓ hℓ hKem).kemFailureTerms benchmarkQueries ≤ 1 / (2 : ℝ≥0∞) ^ 64 := by
  dsimp only [KeygenCliScenario.kemFailureTerms, KeygenCliScenario.δ_kem,
    kemDecapsFailureTermActive, SignalPqxdh.activeSendCount, SignalPqxdh.activeSpkCount,
    MultiSessionQueryProfile.qDR, benchmarkScenario, benchmarkQueries, benchmarkSetup,
    benchmarkKemNoiseGap, benchmarkSpqrKemDelta,
    SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_send_opk_tot,
    SignalPqxdh.Setup.N_send_no_opk_tot, SignalPqxdh.Setup.N_spk_tot]
  have hSum : ∑ _k ∈ Finset.range 16, (64 : ℕ) = 1024 := by norm_num
  rw [hSum]
  have hMin1 : min 256 (1024 * 16 + 1024 * 4) = 256 := by decide
  have hMin2 : min 256 (1024 * 1) = 256 := by decide
  rw [hMin1, hMin2,
      ennr_pow_div_eq (a := 112) (b := 128) (by decide),
      ennr_pow_div_eq (a := 128) (b := 128) le_rfl,
      ennr_pow_div_eq (a := 64) (b := 128) (by decide)]
  rw [show 2 * (((256 : ℕ) : ℝ≥0∞) * ((256 : ℕ) : ℝ≥0∞) *
        (((2 ^ (128 - 112) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ +
          ((2 ^ (128 - 112) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹)) +
        2 * ((1024 : ℕ) : ℝ≥0∞) * (((2 ^ (128 - 128) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹) =
      ((2 * 256 * 256 * (2 * 2 ^ 16) + 2048 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 128)⁻¹ by
    push_cast; ring]
  gcongr
  exact_mod_cast (by norm_num : 2 * 256 * 256 * (2 * 2 ^ 16) + 2048 ≤ 2 ^ (128 - 64))

/-- Concrete Clause-2 PQXDH bound `benchmarkPqxdhEps.totalBoundKeygen` is at most `1 / 2 ^ 32`. -/
theorem benchmark_pqxdhTotalBound_le (ℓ : ℕ) (hℓ : ℓ ≤ benchmarkMaxMsgLen)
    (hKem : BenchmarkKemStatisticalAssumptions) :
    benchmarkPqxdhEps.totalBoundKeygen (benchmarkScenario ℓ hℓ hKem) benchmarkQueries ≤
      1 / (2 : ℝ≥0∞) ^ 32 := by
  dsimp only [PqxdhMPrimConcreteAssumptions.totalBoundKeygen, pqxdhKeyIndAdvantageBoundActiveδ,
    pqxdhKeyIndBoundActive, kemDecapsFailureTermActive, KeygenCliScenario.δ_kem,
    MultiSessionQueryProfile.b_ki, keyIndReductionBudget,
    SignalPqxdh.activeIdCount, SignalPqxdh.activeSpkCount, SignalPqxdh.activeOpkCount,
    SignalPqxdh.activeSendCount, SignalPqxdh.activeSendOpkCount, SignalPqxdh.activeDhCount,
    benchmarkPqxdhEps, benchmarkScenario, benchmarkQueries, benchmarkSetup, benchmarkKemNoiseGap,
    SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_no_opk_tot,
    SignalPqxdh.Setup.N_recv_tot, SignalPqxdh.Setup.N_send_opk_tot,
    SignalPqxdh.Setup.N_send_no_opk_tot, SignalPqxdh.Setup.N_send_tot,
    SignalPqxdh.Setup.N_sess_tot, SignalPqxdh.Setup.N_dh]
  have hQon : 256 + 2 * min 16 (1024 * 16 + 1024 * 4) = 288 := by decide
  have hM1 : min 288 1024 = 288 := by decide
  have hM3 : min 288 (1024 * 1 * 8) = 288 := by decide
  have hM4 : min 288 (1024 * 16 + 1024 * 4) = 288 := by decide
  have hM5 : min 288 (1024 * 16) = 288 := by decide
  have hM6 : min 288 (1024 + 1024 * 1 + 1024 * 1 * 8 + (1024 * 16 + 1024 * 4)) = 288 := by decide
  simp only [hQon, hM1, hM3, hM4, hM5, hM6]
  have hEC : ((288 * (288 - 1) + 288 * (288 - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 ≤
      (165312 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    have h251 : (1 : ℝ≥0∞) / 2 ^ 251 ≤ 1 / 2 ^ 64 := ENNReal.div_le_div_left (by norm_num) 1
    rw [show (288 * (288 - 1) + 288 * (288 - 1) : ℕ) = 165312 by decide,
        ENNReal.div_eq_inv_mul, mul_comm _ ((165312 : ℕ) : ℝ≥0∞), ← one_div]
    push_cast
    gcongr
  have hKC : ((288 * (288 - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 ≤
      (82656 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    have h256 : (1 : ℝ≥0∞) / 2 ^ 256 ≤ 1 / 2 ^ 64 := ENNReal.div_le_div_left (by norm_num) 1
    rw [show (288 * (288 - 1) : ℕ) = 82656 by decide,
        ENNReal.div_eq_inv_mul, mul_comm _ ((82656 : ℕ) : ℝ≥0∞), ← one_div]
    push_cast
    gcongr
  have hKF : ((288 : ℕ) : ℝ≥0∞) * ((288 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 112 + 1 / (2 : ℝ≥0∞) ^ 112) ≤
      (165888 : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    have h112 : (1 : ℝ≥0∞) / 2 ^ 112 ≤ 1 / 2 ^ 64 := ENNReal.div_le_div_left (by norm_num) 1
    calc
      ((288 : ℕ) : ℝ≥0∞) * ((288 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 112 + 1 / 2 ^ 112) =
          165888 * (1 / 2 ^ 112) := by push_cast; ring
      _ ≤ 165888 * (1 / 2 ^ 64) := by gcongr
  have hSum :
      ((288 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 64) +
        ((288 * (288 - 1) + 288 * (288 - 1) : ℕ) : ℝ≥0∞) / 2 ^ 251 +
        ((288 : ℕ) : ℝ≥0∞) * ((288 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 64) +
        ((288 * (288 - 1) : ℕ) : ℝ≥0∞) / 2 ^ 256 +
        2 * (((288 : ℕ) : ℝ≥0∞) * (((288 : ℕ) : ℝ≥0∞) + ((288 : ℕ) : ℝ≥0∞)) +
          ((288 : ℕ) : ℝ≥0∞) * ((288 : ℕ) : ℝ≥0∞) +
          ((288 : ℕ) : ℝ≥0∞) * ((288 : ℕ) : ℝ≥0∞)) * (1 / 2 ^ 64) +
        ((288 : ℕ) : ℝ≥0∞) * ((288 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 112 + 1 / 2 ^ 112) ≤
      ((288 + 165312 + 82944 + 82656 + 663552 + 165888 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
    calc
      _ ≤ ((288 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 64) + 165312 * (1 / 2 ^ 64) +
            ((288 : ℕ) : ℝ≥0∞) * ((288 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 64) +
            82656 * (1 / 2 ^ 64) +
            2 * (((288 : ℕ) : ℝ≥0∞) * (((288 : ℕ) : ℝ≥0∞) + ((288 : ℕ) : ℝ≥0∞)) +
              ((288 : ℕ) : ℝ≥0∞) * ((288 : ℕ) : ℝ≥0∞) +
              ((288 : ℕ) : ℝ≥0∞) * ((288 : ℕ) : ℝ≥0∞)) * (1 / 2 ^ 64) +
            165888 * (1 / 2 ^ 64) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hEC) le_rfl) hKC) le_rfl) hKF
      _ = ((288 + 165312 + 82944 + 82656 + 663552 + 165888 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ 64) := by
        push_cast; ring
  refine hSum.trans ?_
  rw [ennr_pow_div_eq (a := 64) (b := 64) le_rfl,
      ennr_pow_div_eq (a := 32) (b := 64) (by decide)]
  rw [show ((288 + 165312 + 82944 + 82656 + 663552 + 165888 : ℕ) : ℝ≥0∞) *
        (((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) =
      ((288 + 165312 + 82944 + 82656 + 663552 + 165888 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ by
    push_cast; ring]
  gcongr
  exact_mod_cast (by norm_num : 288 + 165312 + 82944 + 82656 + 663552 + 165888 ≤ 2 ^ (64 - 32))

private theorem benchmark_clause1_arith_le :
    2 * benchmarkEpsKeyIndReal +
        (1 / (2 : ℝ≥0∞) ^ 12 + 1 / (2 : ℝ≥0∞) ^ 64 + 2 * benchmarkSampleNttCap) ≤
      benchmarkEpsTarget := by
  unfold benchmarkEpsKeyIndReal benchmarkSampleNttCap benchmarkEpsTarget
  have hQ : (1 : ℝ≥0∞) / 4 = ((2 ^ 62 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 2 := by norm_num
    rw [h4]
    exact ennr_pow_div_eq (a := 2) (b := 64) (by decide)
  rw [ennr_pow_div_eq (a := 32) (b := 64) (by decide),
      ennr_pow_div_eq (a := 12) (b := 64) (by decide),
      ennr_pow_div_eq (a := 64) (b := 64) le_rfl,
      ennr_pow_div_eq (a := 40) (b := 64) (by decide), hQ]
  rw [show 2 * (((2 ^ (64 - 32) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
        (((2 ^ (64 - 12) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ +
          ((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ +
          2 * (((2 ^ (64 - 40) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)) =
      ((2 * 2 ^ 32 + 2 ^ 52 + 1 + 2 * 2 ^ 24 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ by
    push_cast; ring]
  gcongr
  exact_mod_cast (by norm_num : 2 * 2 ^ 32 + 2 ^ 52 + 1 + 2 * 2 ^ 24 ≤ 2 ^ 62)

private theorem benchmark_clause2_arith_le :
    2 * (1 / (2 : ℝ≥0∞) ^ 32 + benchmarkEpsRo) +
        (1 / (2 : ℝ≥0∞) ^ 12 + 1 / (2 : ℝ≥0∞) ^ 64 + 2 * benchmarkSampleNttCap) ≤
      benchmarkEpsTarget := by
  unfold benchmarkEpsRo benchmarkSampleNttCap benchmarkEpsTarget
  have hQ : (1 : ℝ≥0∞) / 4 = ((2 ^ 62 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 2 := by norm_num
    rw [h4]
    exact ennr_pow_div_eq (a := 2) (b := 64) (by decide)
  rw [ennr_pow_div_eq (a := 32) (b := 64) (by decide),
      ennr_pow_div_eq (a := 12) (b := 64) (by decide),
      ennr_pow_div_eq (a := 64) (b := 64) le_rfl,
      ennr_pow_div_eq (a := 40) (b := 64) (by decide), hQ]
  rw [show 2 * (((2 ^ (64 - 32) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ +
          ((2 ^ (64 - 32) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹) +
        (((2 ^ (64 - 12) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ +
          ((2 ^ (64 - 64) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ +
          2 * (((2 ^ (64 - 40) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹)) =
      ((4 * 2 ^ 32 + 2 ^ 52 + 1 + 2 * 2 ^ 24 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64)⁻¹ by
    push_cast; ring]
  gcongr
  exact_mod_cast (by norm_num : 4 * 2 ^ 32 + 2 ^ 52 + 1 + 2 * 2 ^ 24 ≤ 2 ^ 62)

/-! ## 3. Main `Assumptions → Guarantees` benchmark theorems -/

/-- **Concrete Benchmark Theorem (Clause 1, standard model, zero ROM, from `CliProcessWellBehaved`):**
derives `CliBinaryBenchmarkClause1 bytes` from `CliBinaryKeygenSecure bytes` plus an explicit
L4-decoupled `CliProcessWellBehaved` witness. -/
theorem cli_benchmark_clause1_of_wellBehaved {bytes : List (BitVec 8)}
    (hWB : ∀ elf, ElfImage.parse bytes = .ok elf → CliProcessWellBehaved elf)
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryBenchmarkClause1 bytes := by
  rcases cliBinaryKeygen_concrete_secure_clause1 hBin with ⟨elf, hParse, hSec⟩
  intro ⟨hKem, hMac, hKeyInd, hSess⟩ hNtt
  refine ⟨elf, hParse, hWB elf hParse, fun ℓ hℓ A ⟨hBnd, hHC, hRAM⟩ => ?_⟩
  let sc := benchmarkScenario ℓ hℓ hKem
  let res := benchmarkBudget ℓ hℓ hKem
  let sessA : SessionMPrimConcreteAssumptions := ⟨fun _ => benchmarkSessEps⟩
  have hBud :
      2 * benchmarkEpsKeyIndReal +
        (sessA.boundSumKeygen sc benchmarkQueries + sc.kemFailureTerms benchmarkQueries +
          sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A) ≤
        benchmarkEpsTarget := by
    have hS := benchmark_sessionBoundSum_le ℓ hℓ hKem hMac
    have hK := benchmark_kemFailureTerms_le ℓ hℓ hKem
    have hN : sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A ≤
        2 * benchmarkSampleNttCap := by
      dsimp only [KeygenCliScenario.excusedAbortTerm, sc, benchmarkScenario]
      gcongr
      exact hNtt elf hParse ℓ hℓ A ⟨hBnd, hHC, hRAM⟩
    exact (add_le_add le_rfl (add_le_add (add_le_add hS hK) hN)).trans benchmark_clause1_arith_le
  exact hSec benchmarkSetup ℓ sc benchmarkQueries res A hBnd hHC hRAM
    benchmarkEpsKeyIndReal benchmarkEpsTarget sessA
    (hKeyInd ℓ hℓ) (fun _ _ => hSess ℓ hℓ) hBud

/-- **Concrete Benchmark Theorem (Clause 1, standard model, zero ROM, from `CliPqxdhElfCorrect`):**
derives `CliBinaryBenchmarkClause1 bytes` for any binary parsing to a functionally correct `elf`
and satisfying `CliBinaryKeygenSecure bytes`, discharging `CliProcessWellBehaved elf` via
`cliProcessWellBehaved_of_elfCorrect`. -/
theorem cli_benchmark_clause1_of_elfCorrect {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hCorr : CliPqxdhElfCorrect elf)
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryBenchmarkClause1 bytes :=
  cli_benchmark_clause1_of_wellBehaved
    (fun elf' hParse' => by
      have hEq : elf' = elf := Except.ok.inj (hParse'.symm.trans hParse)
      subst hEq
      exact cliProcessWellBehaved_of_elfCorrect hCorr)
    hBin

/-- **Concrete Benchmark Theorem (Clause 1, standard model, zero ROM):**
`CliPqxdhBinaryCorrect bytes → CliBinaryKeygenSecure bytes → CliBinaryBenchmarkClause1 bytes`. -/
theorem cli_benchmark_clause1 {bytes : List (BitVec 8)}
    (hCorr : CliPqxdhBinaryCorrect bytes)
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryBenchmarkClause1 bytes := by
  rcases hCorr with ⟨elf, hParse, hElfCorr⟩
  exact cli_benchmark_clause1_of_elfCorrect hParse hElfCorr hBin

/-- **Concrete Benchmark Theorem (Clause 2, shared lazy RO HKDF `DEV-CLI16`, from
`CliProcessWellBehaved`):** derives `CliBinaryBenchmarkClause2 bytes` from
`CliBinaryKeygenSecure bytes` plus an explicit L4-decoupled `CliProcessWellBehaved` witness. -/
theorem cli_benchmark_clause2_of_wellBehaved {bytes : List (BitVec 8)}
    (hWB : ∀ elf, ElfImage.parse bytes = .ok elf → CliProcessWellBehaved elf)
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryBenchmarkClause2 bytes := by
  rcases cliBinaryKeygen_concrete_secure_clause2 hBin with ⟨elf, hParse, hSec⟩
  intro ⟨hKem, hMac, hPqAll, hSess⟩ hNtt
  refine ⟨elf, hParse, hWB elf hParse, fun ℓ hℓ A ⟨hBnd, hHC, hRAM⟩ => ?_⟩
  let sc := benchmarkScenario ℓ hℓ hKem
  let res := benchmarkBudget ℓ hℓ hKem
  let sessA : SessionMPrimConcreteAssumptions := ⟨fun _ => benchmarkSessEps⟩
  have hWire : res.n ≤ ramWireMax := by
    dsimp [res, benchmarkBudget, benchmarkN, ramWireMax]
    norm_num
  rcases hPqAll ℓ hℓ with ⟨hRo, hSig, hKemSh, hDh⟩
  have hBud :
      2 * (benchmarkPqxdhEps.totalBoundKeygen sc benchmarkQueries + benchmarkEpsRo) +
        (sessA.boundSumKeygen sc benchmarkQueries + sc.kemFailureTerms benchmarkQueries +
          sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A) ≤
        benchmarkEpsTarget := by
    have hP := benchmark_pqxdhTotalBound_le ℓ hℓ hKem
    have hS := benchmark_sessionBoundSum_le ℓ hℓ hKem hMac
    have hK := benchmark_kemFailureTerms_le ℓ hℓ hKem
    have hN : sc.excusedAbortTerm (cliRun elf) (some (CliReachesSampleNttStuckKeygen elf)) A ≤
        2 * benchmarkSampleNttCap := by
      dsimp only [KeygenCliScenario.excusedAbortTerm, sc, benchmarkScenario]
      gcongr
      exact hNtt elf hParse ℓ hℓ A ⟨hBnd, hHC, hRAM⟩
    exact (add_le_add (mul_le_mul_right (add_le_add hP le_rfl) 2)
      (add_le_add (add_le_add hS hK) hN)).trans benchmark_clause2_arith_le
  exact hSec benchmarkSetup ℓ sc benchmarkQueries res hWire A hBnd hHC hRAM
    benchmarkEpsRo benchmarkEpsTarget benchmarkPqxdhEps sessA
    hRo ⟨hSig, hKemSh, hDh⟩ (fun _ _ => hSess ℓ hℓ) hBud

/-- **Concrete Benchmark Theorem (Clause 2, shared lazy RO HKDF `DEV-CLI16`, from
`CliPqxdhElfCorrect`):** derives `CliBinaryBenchmarkClause2 bytes` for any binary parsing to a
functionally correct `elf` and satisfying `CliBinaryKeygenSecure bytes`. -/
theorem cli_benchmark_clause2_of_elfCorrect {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hCorr : CliPqxdhElfCorrect elf)
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryBenchmarkClause2 bytes :=
  cli_benchmark_clause2_of_wellBehaved
    (fun elf' hParse' => by
      have hEq : elf' = elf := Except.ok.inj (hParse'.symm.trans hParse)
      subst hEq
      exact cliProcessWellBehaved_of_elfCorrect hCorr)
    hBin

/-- **Concrete Benchmark Theorem (Clause 2, shared lazy RO HKDF `DEV-CLI16`):**
`CliPqxdhBinaryCorrect bytes → CliBinaryKeygenSecure bytes → CliBinaryBenchmarkClause2 bytes`. -/
theorem cli_benchmark_clause2 {bytes : List (BitVec 8)}
    (hCorr : CliPqxdhBinaryCorrect bytes)
    (hBin : CliBinaryKeygenSecure bytes) :
    CliBinaryBenchmarkClause2 bytes := by
  rcases hCorr with ⟨elf, hParse, hElfCorr⟩
  exact cli_benchmark_clause2_of_elfCorrect hParse hElfCorr hBin

end Computational.Proofs.WordRAM.Abstract.ConcreteBenchmarkProofs
