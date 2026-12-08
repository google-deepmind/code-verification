/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.CliBudgets
public import Computational.Proofs.WordRAM.Form1.Cli.Link -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.HeadlinePqCliClosed
import Computational.Proofs.LibsignalCli.MainHaltedAdapterBound
import Computational.Proofs.LibsignalCli.MainHaltedCompBound
import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.Oom.PatchRun
import Computational.Proofs.LibsignalCli.Oom.Transfer
import Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge
import Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip

/-!
# Generalized Raw Clause-1 ELF Bridge for CLI (`ClampOutBh`, SC6)

Untrusted, proofs only (`Computational/Proofs/`). Provides `bhTargetAdvPerInstanceBounded_of_target`,
`CliHaltedPointwiseCoupled`, `cliDslRawClause1_elf_of_coupled`, and `cliDslRawClause1_elf_of_BA`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KemDeltaCorrect KeyInd1KeyRealAdvantage
  KeyIndAdversary QueryBounded QueryBudget Setup pqxdhKeyIndImpl1KeyReal)
open _root_.SignalPqxdh.Security (kemDecapsFailureTerm kemDecapsFailureTermActive)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.LibsignalSpqrV1 (spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (CliReachesSampleNttStuck CliRun
  CliSpecPqxdh CliSpecPqxdhOrExcusedAbort cliRun realPEParams)
open CryptoVerification.E2E (Bytes CliGameAdversary CliGameAdversaryPerInstanceBounded
  CliHonestSendCoins CliKemFailProb CliPqxdhAdvantage CliPqxdhExcusedAbort L_bh PEParams
  UnreachedPqxdhPrimitives bhE2EExpWithKi cliGameAdversaryReassoc cliPqAdapterBoundActiveProp_holds
  configRefuseEarlyBobCorr keyIndReductionBudget modelPrims paramsIdsWithSpqr sessionSchemeFixedSpk
  stageOneAsProbComp withExcusedAbortTerm)
open CryptoVerification.E2E.RAM (BhG)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_commutes x25519Dh_zero x25519EncT_ne_dummyKey x25519RealizesDh_realCrypto)
open Computational.Proofs.LibsignalCli.MainHaltedAdapterBound (cliHaltedAdapterCoupling_tblAtomic)
open Computational.Proofs.LibsignalCli.MainHaltedCompBound (haltedCompositionRedsBound_redsHalted)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded
  kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhE2EExpWithKiSessionTracked
  gameRSessionTracked)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
  (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open Computational.Proofs.LibsignalCli.Oom.PatchRun (cliSpecPq_patchRun patchRun patchRun_eq_of_not)
open Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound (TargetHonestSendCoins
  boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta)
open Computational.Proofs.LibsignalCli.Oom.Transfer (cliPqAdvantage_le_add_badProb
  cliPqAdvantage_le_add_kemFail_and_badProb)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open Computational.Proofs.WordRAM.Form1.Cli.Link (cliDslBA cliDslRe)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedModelBound
  (gameRSessionTracked_kemFailCoreTracker_eq)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)

theorem bhTargetAdvPerInstanceBounded_of_target {S : Setup} {ℓ : ℕ}
    {B_A : OracleComp (unifSpec + BhG S ℓ) Bool}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
    (hTgt : TargetAdvPerInstanceBounded B_A b qStart qs) :
    BhTargetAdvPerInstanceBounded S B_A b qStart qs :=
  ⟨hTgt.1, hTgt.2.1, hTgt.2.2.1, hTgt.2.2.2.1, hTgt.2.2.2.2.1,
   hTgt.2.2.2.2.2.1, hTgt.2.2.2.2.2.2.1, hTgt.2.2.2.2.2.2.2.1, hTgt.2.2.2.2.2.2.2.2⟩


/-! ## 3. Generalized raw Clause-1 ELF bridge (`CliHaltedPointwiseCoupled`, `cliDslRawClause1_elf_of_coupled`) -/

/-- Pointwise non-`KemFailBad` CLI-to-halted-model experiment coupling predicate on a target
`B_A : OracleComp (unifSpec + BhG S ℓ) Bool` (satisfied by `cliDslBA S ℓ A`,
`clampSmIdxBh S ℓ qStart (cliDslBA S ℓ A)`, and `Hop1AdapterList.cliDslBA_hop1 S ℓ b qStart A`). -/
@[expose] def CliHaltedPointwiseCoupled (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (qep : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) : Prop :=
  let P := modelPrims X realPEParams
  ∀ (run₀ : CliRun), CliSpecPqxdh run₀ X realPEParams →
    ∀ (δ_kem : ℝ≥0∞), KemDeltaCorrect P δ_kem →
      ∃ δ_extra : ℝ≥0∞,
        2 * δ_extra ≤ kemDecapsFailureTerm S δ_kem ∧
        ∀ v : Bool,
          Pr{let z ← CryptoVerification.E2E.cliPqxdhExpFlagged S run₀ X realPEParams ℓ qep
              x25519DecT x25519EncT A}[
            z.1 = v ∧
              ¬ (realPEParams.Q.K.KemFailBad
                  (z.2.filterMap CryptoVerification.E2E.cliCoinsTape?) = true)] ≤
              𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
                true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K qep
                x25519DecT x25519EncT B_A] {v} + δ_extra

/-- `cliDslBA S ℓ A` satisfies `CliHaltedPointwiseCoupled` under `CliGameAdversaryPerInstanceBounded`. -/
theorem cliHaltedPointwiseCoupled_cliDslBA (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    CliHaltedPointwiseCoupled S ℓ X qep A (cliDslBA S ℓ A) := by
  intro run₀ hCli₀ δ_kem hKemBin
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := realPEParams.Q.K) rfl
  have hD : ∀ k x, realPEParams.C.D k (realPEParams.C.E k x) = x := aes256Dec_aes256Enc
  exact (cliHaltedAdapterCoupling_tblAtomic (Pt := X25519Pt) S ℓ).2.2 run₀ X realPEParams hCli₀
    hK_tot hP δ_kem hKemBin x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ x25519Dh_commutes
    x25519RealizesDh_realCrypto x25519DecT_x25519EncT x25519EncT_ne_dummyKey x25519Dh_zero hD
    b qStart qs hq32 A hA

/-- Any `B_A` matching `cliDslBA S ℓ A` on `bhE2EExpWithKiSessionTracked` inherits
`CliHaltedPointwiseCoupled`. -/
theorem cliHaltedPointwiseCoupled_of_expEq (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hExpEq :
      bhE2EExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
          true S (modelPrims X realPEParams)
          (pqxdhKeyIndImpl1KeyReal S (modelPrims X realPEParams))
          realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT B_A =
        bhE2EExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
          true S (modelPrims X realPEParams)
          (pqxdhKeyIndImpl1KeyReal S (modelPrims X realPEParams))
          realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT (cliDslBA S ℓ A)) :
    CliHaltedPointwiseCoupled S ℓ X qep A B_A := by
  intro run₀ hCli₀ δ_kem hKemBin
  obtain ⟨δ_extra, hδ_le, hPtwise⟩ :=
    cliHaltedPointwiseCoupled_cliDslBA S ℓ X hP qep hℓ b qStart qs hq32 A hA run₀ hCli₀ δ_kem
      hKemBin
  refine ⟨δ_extra, hδ_le, fun v => ?_⟩
  rw [hExpEq]
  exact hPtwise v

/-- **Generalized raw tracker-halted ELF Clause-1 bound (`cliDslRawClause1_elf_of_coupled`):**
for *any* target computation `B_A : OracleComp (unifSpec + BhG S ℓ) Bool` satisfying
`TargetAdvPerInstanceBounded B_A b qStart qs` and `CliHaltedPointwiseCoupled S ℓ X qep A B_A`,
bounds `CliPqxdhAdvantage` by `2 * KeyInd1KeyRealAdvantage S P ⟨Re.kindRed.eval (fun _ => B_A) ()⟩`
plus the raw `gameRTrackHalted` prefix sum on `B_A`. -/
theorem cliDslRawClause1_elf_of_coupled (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
      (cliRun elf) X realPEParams)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hCoupled : CliHaltedPointwiseCoupled S ℓ X qep A B_A) :
    let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
    let Re := cliDslRe S ℓ X qep b qStart qs
    let advK_B : KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
    QueryBounded advK_B (keyIndReductionBudget S qStart b) ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
        ∀ flip : Bool,
          CryptoGames.SM.MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * KeyInd1KeyRealAdvantage S (modelPrims X realPEParams) advK_B +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
                fun o =>
                  Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
                    realPEParams.C.F realPEParams.Q.K
                    (sessionSchemeFixedSpk
                      (paramsIdsWithSpqr realPEParams.C
                        (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                        o.1.1 o.1.2.1)
                      ℓ o.1.2.2)
                    3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                    ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
            kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT
              A) := by
  intro qTot Re advK_B
  obtain ⟨_hReds_cost, hComp⟩ := haltedCompositionRedsBound_redsHalted (Pt := X25519Pt) S ℓ
  let run := cliRun elf
  let Wp : PEParams := realPEParams
  let exc := CliReachesSampleNttStuck elf
  let run₀ := patchRun exc run X Wp
  have hCli₀ : CliSpecPqxdh run₀ X Wp := cliSpecPq_patchRun hSpec
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := Wp.Q.K) rfl
  have hD : ∀ k x, Wp.C.D k (Wp.C.E k x) = x := aes256Dec_aes256Enc
  obtain ⟨δ_extra, hδ_le, hPtwiseB⟩ := hCoupled run₀ hCli₀ δ_kem hKemBin
  obtain ⟨hQ_ki, hQ_sm, hTel⟩ := hComp X Wp hK_tot hP x25519Dh x25519EncPt x25519EncT x25519DecT
    qep hℓ x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT
    x25519EncT_ne_dummyKey x25519Dh_zero hD b qStart qs B_A hB_qb
  refine ⟨hQ_ki, hQ_sm, ?_⟩
  have hTrans :=
    cliPqAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run₀) X Wp ℓ qep
      x25519DecT x25519EncT A _ δ_extra
      (bad := CliPqxdhExcusedAbort exc run Wp)
      (fun i hi => (patchRun_eq_of_not (run := run) (X := X) hi).symm)
      hPtwiseB
  have hTrackEq :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$>
              gameRSessionTracked
                (kemFailCoreTracker Wp.C.F Wp.Q.K)
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                    o.1.1 o.1.2.1)
                  ℓ o.1.2.2)
                (2 + 1) qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) =
      ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf Wp.C.F Wp.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                  o.1.1 o.1.2.1)
                ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
              ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias := by
    refine Finset.sum_congr rfl fun k _ => iSup_congr fun flip => ?_
    simp only [gameRSessionTracked_kemFailCoreTracker_eq]
  have hBiasH := add_le_add (hTel.trans (le_of_eq (congrArg (_ + ·) hTrackEq))) hδ_le
  exact hTrans.trans (add_le_add (add_le_add hBiasH le_rfl) le_rfl)

/-- Corollary of `cliDslRawClause1_elf_of_coupled` when `B_A` agrees with `cliDslBA S ℓ A` on
`bhE2EExpWithKiSessionTracked (kemFailCoreTracker ...) true`. -/
theorem cliDslRawClause1_elf_of_BA (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
      (cliRun elf) X realPEParams)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hExpEq :
      bhE2EExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
          true S (modelPrims X realPEParams)
          (pqxdhKeyIndImpl1KeyReal S (modelPrims X realPEParams))
          realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT B_A =
        bhE2EExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
          true S (modelPrims X realPEParams)
          (pqxdhKeyIndImpl1KeyReal S (modelPrims X realPEParams))
          realPEParams.C realPEParams.Q.K qep x25519DecT x25519EncT (cliDslBA S ℓ A)) :
    let qTot := b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k
    let Re := cliDslRe S ℓ X qep b qStart qs
    let advK_B : KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
    QueryBounded advK_B (keyIndReductionBudget S qStart b) ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
        ∀ flip : Bool,
          CryptoGames.SM.MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * KeyInd1KeyRealAdvantage S (modelPrims X realPEParams) advK_B +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
                fun o =>
                  Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
                    realPEParams.C.F realPEParams.Q.K
                    (sessionSchemeFixedSpk
                      (paramsIdsWithSpqr realPEParams.C
                        (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                        o.1.1 o.1.2.1)
                      ℓ o.1.2.2)
                    3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                    ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
            kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT
              A) :=
  cliDslRawClause1_elf_of_coupled S ℓ elf X hSpec hP δ_kem hKemBin qep hℓ b qStart qs A B_A
    hB_qb (cliHaltedPointwiseCoupled_of_expEq S ℓ X hP qep hℓ b qStart qs hq32 A hA B_A hExpEq)

/-! ## 4. Honest-send-coins + active-KEM-bound ELF Clause-1 bridge (`CliHonestModelAligned`) -/

/-- Alignment predicate on a model-target adversary `B_A : OracleComp (unifSpec + BhG S ℓ) Bool`
used by the honest-send-coins CLI bridge:
1. preserves honest send coins (`CliHonestSendCoins A → TargetHonestSendCoins B_A`), and
2. matches the canonical CLI-to-model adapter `L_bh` on the unhalted `bhE2EExpWithKi` experiment. -/
@[expose] def CliHonestModelAligned (S : Setup) (ℓ : ℕ) (X : UnreachedPqxdhPrimitives)
    (qep : ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) : Prop :=
  let P := modelPrims X realPEParams
  (CliHonestSendCoins A → TargetHonestSendCoins B_A) ∧
    bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
        x25519DecT x25519EncT B_A =
      bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
        x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc A) ())

/-- **Honest-send-coins + active-KEM-bound raw ELF Clause-1 bridge:** replaces both the static
`kemDecapsFailureTerm S δ_kem` and adversary-dependent `2 * CliKemFailProb` with the tight active
term `2 * kemDecapsFailureTermActive S b.q_on δ_kem` and linear `2 * (qDR : ℝ≥0∞) * δ_spqr`. -/
theorem cliDslRawClause1_elf_honestCoins_of_aligned (S : Setup) (ℓ : ℕ) (elf : ElfImage)
    (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf)
      (cliRun elf) X realPEParams)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (δ_spqr : ℝ≥0∞) (hSpqrKem : realPEParams.Q.K.CorrectWith δ_spqr)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hCoins : CliHonestSendCoins A)
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool)
    (hB_qb : TargetAdvPerInstanceBounded B_A b qStart qs)
    (hAligned : CliHonestModelAligned S ℓ X qep A B_A) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let Re := cliDslRe S ℓ X qep b qStart qs
    let advK_B : KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
    QueryBounded advK_B (keyIndReductionBudget S qStart b) ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
        ∀ flip : Bool,
          CryptoGames.SM.MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
      CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
        withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
          (some (CliReachesSampleNttStuck elf))
          (2 * KeyInd1KeyRealAdvantage S (modelPrims X realPEParams) advK_B +
            (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
                fun o =>
                  Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
                    realPEParams.C.F realPEParams.Q.K
                    (sessionSchemeFixedSpk
                      (paramsIdsWithSpqr realPEParams.C
                        (spqrV1SessionUniformCoins realPEParams.C.F realPEParams.Q.K)
                        o.1.1 o.1.2.1)
                      ℓ o.1.2.2)
                    3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                    ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
            2 * kemDecapsFailureTermActive S b.q_on δ_kem +
            2 * (qDR : ℝ≥0∞) * δ_spqr) := by
  intro qDR qTot Re advK_B
  obtain ⟨_hReds_cost, hComp⟩ := haltedCompositionRedsBound_redsHalted (Pt := X25519Pt) S ℓ
  let run := cliRun elf
  let Wp : PEParams := realPEParams
  let P := modelPrims X Wp
  let exc := CliReachesSampleNttStuck elf
  let run₀ := patchRun exc run X Wp
  have hCli₀ : CliSpecPqxdh run₀ X Wp := cliSpecPq_patchRun hSpec
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := Wp.Q.K) rfl
  have hD : ∀ k x, Wp.C.D k (Wp.C.E k x) = x := aes256Dec_aes256Enc
  have hInjEncT : Function.Injective x25519EncT := fun x y hxy =>
    Option.some.inj ((x25519DecT_x25519EncT x).symm.trans (hxy ▸ x25519DecT_x25519EncT y))
  obtain ⟨hQ_ki, hQ_sm, hTel⟩ := hComp X Wp hK_tot hP x25519Dh x25519EncPt x25519EncT x25519DecT
    qep hℓ x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT
    x25519EncT_ne_dummyKey x25519Dh_zero hD b qStart qs B_A hB_qb
  refine ⟨hQ_ki, hQ_sm, ?_⟩
  have hTrans :=
    cliPqAdvantage_le_add_badProb S (run := run) (run₀ := run₀) X Wp ℓ qep
      x25519DecT x25519EncT A
      (bad := CliPqxdhExcusedAbort exc run Wp)
      (fun i hi => (patchRun_eq_of_not (run := run) (X := X) hi).symm)
  have hAdap :=
    cliPqAdapterBoundActiveProp_holds (Pt := X25519Pt) S ℓ run₀ X Wp hCli₀ hK_tot hP
      δ_kem hKemBin x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
      x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT hInjEncT
      x25519EncT_ne_dummyKey x25519Dh_zero hD b qStart qs hq32 A hA
  change CliPqxdhAdvantage S run₀ X Wp ℓ qep x25519DecT x25519EncT A ≤
      𝒟[bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) Wp.C Wp.Q.K ℓ qep
          x25519DecT x25519EncT
          ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A) ())].boolBias +
        2 * kemDecapsFailureTermActive S b.q_on δ_kem at hAdap
  rw [← hAligned.2] at hAdap
  have hSpqrStep :=
    boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta true S P
      (pqxdhKeyIndImpl1KeyReal S P) Wp.C Wp.Q.K hK_tot.1 hSpqrKem qep x25519DecT x25519EncT
      B_A hB_qb.2.2.2.2.2.2.2.1 (hAligned.1 hCoins)
  rw [← mul_assoc] at hSpqrStep
  have hTrackEq :
      (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$>
              gameRSessionTracked
                (kemFailCoreTracker Wp.C.F Wp.Q.K)
                (sessionSchemeFixedSpk
                  (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                    o.1.1 o.1.2.1)
                  ℓ o.1.2.2)
                (2 + 1) qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) =
      ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
        𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
          fun o =>
            Prod.fst <$> gameRTrackHalted sampledSessionPqrOf Wp.C.F Wp.Q.K
              (sessionSchemeFixedSpk
                (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                  o.1.1 o.1.2.1)
                ℓ o.1.2.2)
              3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
              ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias := by
    refine Finset.sum_congr rfl fun k _ => iSup_congr fun flip => ?_
    simp only [gameRSessionTracked_kemFailCoreTracker_eq]
  have hTel' := hTel.trans (le_of_eq (congrArg (_ + ·) hTrackEq))
  have hRun0 :
      CliPqxdhAdvantage S run₀ X Wp ℓ qep x25519DecT x25519EncT A ≤
        2 * KeyInd1KeyRealAdvantage S P advK_B +
          (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
            𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
              fun o =>
                Prod.fst <$> gameRTrackHalted sampledSessionPqrOf Wp.C.F Wp.Q.K
                  (sessionSchemeFixedSpk
                    (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                      o.1.1 o.1.2.1)
                    ℓ o.1.2.2)
                  3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                  ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem +
          2 * (qDR : ℝ≥0∞) * δ_spqr := by
    calc CliPqxdhAdvantage S run₀ X Wp ℓ qep x25519DecT x25519EncT A
        ≤ 𝒟[bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) Wp.C Wp.Q.K ℓ qep
            x25519DecT x25519EncT B_A].boolBias +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem := hAdap
      _ ≤ (𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker Wp.C.F Wp.Q.K) true S P
            (pqxdhKeyIndImpl1KeyReal S P) Wp.C Wp.Q.K qep x25519DecT x25519EncT B_A].boolBias +
          2 * (qDR : ℝ≥0∞) * δ_spqr) +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem := add_le_add hSpqrStep le_rfl
      _ ≤ ((2 * KeyInd1KeyRealAdvantage S P advK_B +
            ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
              𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
                fun o =>
                  Prod.fst <$> gameRTrackHalted sampledSessionPqrOf Wp.C.F Wp.Q.K
                    (sessionSchemeFixedSpk
                      (paramsIdsWithSpqr Wp.C (spqrV1SessionUniformCoins Wp.C.F Wp.Q.K)
                        o.1.1 o.1.2.1)
                      ℓ o.1.2.2)
                    3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT)
                    ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias) +
          2 * (qDR : ℝ≥0∞) * δ_spqr) +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem :=
          add_le_add (add_le_add hTel' le_rfl) le_rfl
      _ = _ := by ac_rfl
  exact hTrans.trans (add_le_add hRun0 le_rfl)


end Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh
