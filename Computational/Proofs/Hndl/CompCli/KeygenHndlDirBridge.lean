/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygenHndl
public import Computational.Specifications.LibsignalCli.KeygenBudgets
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
-- proof-setup: allow-public-import (BhG, kemFailCoreTracker in CliHaltedPointwiseCoupledKeygenHndl)
public import Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh
-- proof-setup: allow-public-import (bhE2EHndlExpWithKiSessionTracked, pqxdhKeyIndImpl1KeyHndl in CliHaltedPointwiseCoupledKeygenHndl)
public import Computational.Proofs.Hndl.CompCli.Defs
-- proof-setup: allow-public-import (cliDslBA_hop1Keygen in exported theorem statement)
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA
-- proof-setup: allow-public-import (CliSpecDirReadEquivTotal, clampRevDhCli in exported theorem statement)
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
import Computational.Proofs.Hndl.CompCli.AdapterRefinement
import Computational.Proofs.Hndl.CompCli.HndlBadKemBound
import Computational.Proofs.Hndl.CompCli.HndlOomHopA
import Computational.Proofs.Hndl.CompCli.KeygenHndlHonestCoins
import Computational.Proofs.Hndl.CompCli.KeygenHndlOom
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopB
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.Oom.Bias
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.EvalDist.Measure

/-!
# Directory-Opaque `keygen` HNDL CLI Game to `BhG` Pointwise Coupling (`KeygenHndlDirBridge`)

**Not trusted.** Untrusted proof-side module (`Computational/Proofs/`), strictly disjoint from
`CliElfLib`.

Composes:
1. `KeygenHndlOom.cliPqxdhHndlExpFlaggedWithKeygen_eq_stdSm_guardPostCorrCli` (FS-only lockout
   factorization through `guardPostCorrCli A`);
2. `DirBridgeHopA3.hopA_keygen_hndl_to_projCoinLogged` (directory-opaque `keygen` → projected
   model driver under `wkgAdv S ℓ qStart (clampRevDhCli (guardPostCorrCli A))`);
3. `AdapterRefinement.cliPqHndlFullPcsExpProj_boolDist_le_badKem` +
   `HndlBadKemBound.two_mul_cliHndlFullPcsBadKemProb_modelPrims_le_kemCorrTermActive`
   (filterless adapter coupling + active KEM decapsulation-failure bound);
4. `DirBridgeHopB.hopB_Lbh_wkg_hndl_eq_hop1Keygen` (`L_bh ∘ wkgAdv` = `cliDslBA_hop1Keygen`);
5. `KeygenHndlHonestCoins.boolBias_bhE2EHndlExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta`
   (honest-send-coin SPQR failure bound `+ 2 * qDR * δ_spqr`).
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.CompCli.KeygenHndlDirBridge

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KemDeltaCorrect QueryBudget Setup)
open _root_.SignalPqxdh.Security (kemDecapsFailureTermActive)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.E2E (
  CliGameAdversary CliGameAdversaryPerInstanceBounded CliHonestSendCoins
  CliPqxdhHndlWithKeygenAdvantage L_bh MathPqxdhOracles PEParamsWithKeygen SetupMatchesKeygen
  cliGameAdversaryReassoc modelPrimsWithKeygen
)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.E2E.RAM (BhG)
open CryptoVerification.SignalSession (
  CliRun CliSpecPqxdh CliSpecPqxdhKeygen realPEParams realPEParamsWithKeygen
)
open Computational.Proofs.Hndl.CompCli.Defs (
  bhE2EHndlExpWithKiSessionTracked cliHndlE2EExpWithKiCoinLogged cliPqHndlFullPcsExpProjCoinLogged
  guardPostCorrCli pqxdhKeyIndImpl1KeyHndl
)
open Computational.Proofs.Hndl.CompCli.HndlOomHopA (
  cliGameAdversaryPerInstanceBounded_guardPostCorrCli
)
open Computational.Proofs.Hndl.CompCli.AdapterRefinement (
  cliPqHndlFullPcsExpProj_boolDist_le_badKem
)
open Computational.Proofs.Hndl.CompCli.HndlBadKemBound (
  two_mul_cliHndlFullPcsBadKemProb_modelPrims_le_kemCorrTermActive
)
open Computational.Proofs.Hndl.CompCli.KeygenHndlHonestCoins (
  bhE2EHndlExpWithKi boolBias_bhE2EHndlExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta
  fst_cliHndlE2EExpWithKiCoinLogged_eq_bhE2EHndlExpWithKi
)
open Computational.Proofs.Hndl.CompCli.KeygenHndlOom (
  cliHonestSendCoins_guardPostCorrCli cliPqxdhHndlExpFlaggedWithKeygen_eq_stdSm_guardPostCorrCli
  cliPqxdhHndlExpFlaggedWithKeygen_faithful
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (sendTapesOfInputs)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519DecT_x25519EncT x25519Dh_commutes x25519Dh_zero x25519EncT_ne_dummyKey
  x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  CliSpecDirReadEquivTotal clampRevDhCli clampRevDhCli_honestSendCoins
  clampRevDhCli_perInstanceBounded wkgAdv wkgAdv_perInstanceBounded
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3 (hopA_keygen_hndl_to_projCoinLogged)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopB (hopB_Lbh_wkg_hndl_eq_hop1Keygen)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (
  cliDslBA_hop1Keygen cliDslBA_hop1Keygen_perInstanceQueryBounds
  targetHonestSendCoins_cliDslBA_hop1Keygen
)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses (
  encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
)
open Computational.Proofs.LibsignalCli.Oom.Bias (boolBias_le_add_two_mul_of_boolDist_le)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)

/-- Honest-send-coin HNDL advantage coupling between `cliPqHndlExpWithKeygen` under any total
patched runner `run₀` and `bhE2EHndlExpWithKiSessionTracked` over target `BhG S ℓ` adversary `B_A`. -/
@[expose] def CliHaltedPointwiseCoupledKeygenHndl (S : Setup) (ℓ : ℕ)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) : Prop :=
  let X := W.toUnreachedPrims M
  let P := modelPrimsWithKeygen M W
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  ∀ (run₀ : CliRun),
    CliSpecPqxdh run₀ X W.base →
    CliSpecPqxdhKeygen run₀ W.base →
    CliSpecDirReadEquivTotal run₀ W.base →
    ∀ (δ_kem : ℝ≥0∞), KemDeltaCorrect P δ_kem →
    ∀ (δ_spqr : ℝ≥0∞), W.base.Q.K.CorrectWith δ_spqr →
      CliPqxdhHndlWithKeygenAdvantage S run₀ M W ℓ qep x25519DecT x25519EncT A ≤
        𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker W.base.C.F W.base.Q.K)
          true S P (pqxdhKeyIndImpl1KeyHndl S P) W.base.C W.base.Q.K qep
          x25519DecT x25519EncT B_A].boolBias +
        2 * kemDecapsFailureTermActive S b.q_on δ_kem +
        2 * (qDR : ℝ≥0∞) * δ_spqr

private theorem isQueryBoundP_onlineKi_of_perInstance {S : Setup} {ℓ : ℕ}
    {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ} {A : CliGameAdversary S ℓ (BitVec 512)}
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    A.run.IsQueryBoundP
      (fun q => q matches .inl (.inl (.inr _)) && !(q matches .inl (.inl (.inr (.roQuery _)))))
      b.q_on := by
  convert hA.1.2.2.2.2.1 using 1
  funext q
  rcases q with (((_ | kq) | _) | _) <;> first | rfl | (cases kq <;> rfl)

/-- Main HNDL keygen coupling theorem: `cliDslBA_hop1Keygen S ℓ b qStart (clampRevDhCli (guardPostCorrCli A))`
satisfies `CliHaltedPointwiseCoupledKeygenHndl` for every `SetupMatchesKeygen S` and honest-send-coin
bounded adversary `A`. -/
theorem cliHaltedPointwiseCoupledKeygenHndl_cliDslBA_hop1Keygen (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hCoins : CliHonestSendCoins A) :
    CliHaltedPointwiseCoupledKeygenHndl S ℓ realMathOracles realPEParamsWithKeygen qep b qStart qs A
      (cliDslBA_hop1Keygen S ℓ b qStart (clampRevDhCli (guardPostCorrCli A))) := by
  intro run₀ hSpec hKg hDir δ_kem hKemBin δ_spqr hSpqrKem
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  let A_guard := guardPostCorrCli A
  let A_clamp := clampRevDhCli A_guard
  let A_wkg := wkgAdv S ℓ qStart A_clamp
  let B_A := cliDslBA_hop1Keygen S ℓ b qStart A_clamp
  have hA_guard : CliGameAdversaryPerInstanceBounded A_guard b qStart qs :=
    cliGameAdversaryPerInstanceBounded_guardPostCorrCli hA
  have hA_clamp : CliGameAdversaryPerInstanceBounded A_clamp b qStart qs :=
    clampRevDhCli_perInstanceBounded hA_guard
  have hA_wkg : CliGameAdversaryPerInstanceBounded A_wkg b qStart qs :=
    wkgAdv_perInstanceBounded hA_clamp
  have hCoins_clamp : CliHonestSendCoins A_clamp :=
    clampRevDhCli_honestSendCoins (cliHonestSendCoins_guardPostCorrCli hCoins)
  have hB_qb := cliDslBA_hop1Keygen_perInstanceQueryBounds S ℓ A_clamp b qStart qs hA_clamp
  have hB_hc := targetHonestSendCoins_cliDslBA_hop1Keygen S ℓ b qStart A_clamp hCoins_clamp
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
      (K := realPEParams.Q.K) rfl
  have hD : ∀ k x, realPEParams.C.D k (realPEParams.C.E k x) = x :=
    aes256Dec_aes256Enc
  have hAdvEq :
      CliPqxdhHndlWithKeygenAdvantage S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
          x25519DecT x25519EncT A =
        𝒟[Prod.fst <$> cliPqHndlFullPcsExpProjCoinLogged S run₀ X realPEParams ℓ qep
          x25519DecT x25519EncT A_wkg].boolBias := by
    unfold CliPqxdhHndlWithKeygenAdvantage
    rw [← cliPqxdhHndlExpFlaggedWithKeygen_faithful S run₀ realMathOracles realPEParamsWithKeygen
      ℓ qep x25519DecT x25519EncT A,
      cliPqxdhHndlExpFlaggedWithKeygen_eq_stdSm_guardPostCorrCli S run₀ realMathOracles
        realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A]
    have hHopA := hopA_keygen_hndl_to_projCoinLogged S ℓ hSetup hP qep hℓ b qStart qs
      run₀ hSpec hKg hDir A_guard hA_guard
    have hFst :
        (Prod.fst <$>
          Computational.Proofs.Hndl.CompCli.KeygenHndlOom.cliPqxdhHndlStdSmExpFlaggedWithKeygen
            S run₀ realMathOracles realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A_guard) =ᵈ
        (Prod.fst <$>
          cliPqHndlFullPcsExpProjCoinLogged S run₀ X realPEParams ℓ qep x25519DecT x25519EncT A_wkg) := by
      have h1 := hHopA.map Prod.fst
      simpa [Functor.map_map, Function.comp_def, Prod.map] using h1
    exact congrArg MeasureTheory.Measure.boolBias hFst.evalDist_eq
  have hDist :=
    cliPqHndlFullPcsExpProj_boolDist_le_badKem (Pt := X25519Pt) S ℓ run₀ X realPEParams hSpec
      hK_tot hP x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
      x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT
      x25519EncT_ne_dummyKey x25519Dh_zero hD b qStart qs A_wkg hA_wkg
  have hBiasAdap :=
    boolBias_le_add_two_mul_of_boolDist_le
      𝒟[Prod.fst <$> cliPqHndlFullPcsExpProjCoinLogged S run₀ X realPEParams ℓ qep
          x25519DecT x25519EncT A_wkg]
      𝒟[Prod.fst <$> cliHndlE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyHndl S P)
          realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
          ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A_wkg) ())]
      _ hDist
  have hBadKem :=
    two_mul_cliHndlFullPcsBadKemProb_modelPrims_le_kemCorrTermActive S ℓ qep X run₀ realPEParams
      x25519DecT x25519EncT δ_kem hKemBin b.q_on A_wkg
      (isQueryBoundP_onlineKi_of_perInstance hA_wkg)
  have hHopB := hopB_Lbh_wkg_hndl_eq_hop1Keygen S ℓ hSetup hP qep hℓ b qStart qs A_clamp hA_clamp
  have hModelEq :
      𝒟[Prod.fst <$> cliHndlE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyHndl S P)
          realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
          ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A_wkg) ())].boolBias =
        𝒟[bhE2EHndlExpWithKi true S P (pqxdhKeyIndImpl1KeyHndl S P)
            realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT B_A].boolBias := by
    have hFst :
        (Prod.fst <$> cliHndlE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyHndl S P)
            realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
            ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A_wkg) ())) =ᵈ
          (Prod.fst <$> cliHndlE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyHndl S P)
            realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT B_A) :=
      hHopB.map Prod.fst
    rw [fst_cliHndlE2EExpWithKiCoinLogged_eq_bhE2EHndlExpWithKi]
    rw [fst_cliHndlE2EExpWithKiCoinLogged_eq_bhE2EHndlExpWithKi,
      fst_cliHndlE2EExpWithKiCoinLogged_eq_bhE2EHndlExpWithKi] at hFst
    exact congrArg MeasureTheory.Measure.boolBias hFst.evalDist_eq
  have hSpqrStep :=
    boolBias_bhE2EHndlExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta true S P
      (pqxdhKeyIndImpl1KeyHndl S P) realPEParams.C realPEParams.Q.K hK_tot.1 hSpqrKem qep
      x25519DecT x25519EncT B_A hB_qb.2.2.2.2.2.2.2.1 hB_hc
  rw [← mul_assoc] at hSpqrStep
  have hbase : realPEParamsWithKeygen.base = realPEParams := rfl
  simp only [hbase]
  rw [hAdvEq]
  calc 𝒟[Prod.fst <$> cliPqHndlFullPcsExpProjCoinLogged S run₀ X realPEParams ℓ qep
          x25519DecT x25519EncT A_wkg].boolBias
      ≤ 𝒟[Prod.fst <$> cliHndlE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyHndl S P)
            realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
            ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A_wkg) ())].boolBias +
          2 * 𝒟[Computational.Proofs.Hndl.CompCli.Defs.cliHndlFullPcsRunBadKemExp S P run₀
              realPEParams ℓ qep x25519DecT x25519EncT A_wkg] {true} := hBiasAdap
    _ ≤ 𝒟[bhE2EHndlExpWithKi true S P (pqxdhKeyIndImpl1KeyHndl S P)
            realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT B_A].boolBias +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem := by
        rw [hModelEq]; exact add_le_add le_rfl hBadKem
    _ ≤ (𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
            true S P (pqxdhKeyIndImpl1KeyHndl S P) realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT B_A].boolBias +
          2 * ((∑ k ∈ Finset.range qStart, qs k : ℕ) : ℝ≥0∞) * δ_spqr) +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem := add_le_add hSpqrStep le_rfl
    _ = 𝒟[bhE2EHndlExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
            true S P (pqxdhKeyIndImpl1KeyHndl S P) realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT B_A].boolBias +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem +
          2 * ((∑ k ∈ Finset.range qStart, qs k : ℕ) : ℝ≥0∞) * δ_spqr := by ac_rfl

end Computational.Proofs.Hndl.CompCli.KeygenHndlDirBridge
