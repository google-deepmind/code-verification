/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (CliKeygenHndlAbstractLinks in exported theorem signature)
public import Computational.Proofs.Hndl.CompCli.KeygenHndlAbstractBridge
import Computational.Proofs.Hndl.CompCli.KeygenHndlDirBridge
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRam
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMode3MPrimLink
import Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs
import Computational.Proofs.Hndl.WordRAM.CompCli.KeygenHndlHop1Wrap
import Computational.Proofs.Hndl.WordRAM.CompCli.MultiSessLift
import Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker
import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly
import Computational.Proofs.WordRAM.Link.BankedChainExec

/-!
# Closed Word-RAM Link Witness for Promoted `keygen`-Backed Post-Quantum HNDL (`KeygenHndlLinks`)

**Not trusted.** Untrusted proof-side module (`Computational/Proofs/`), rooted in
`Computational.lean` (default target) and strictly disjoint from `CliElfLib`.

Closes `CliKeygenHndlAbstractLinks S ℓ` unconditionally (`cliKeygenHndlAbstractLinks_closed`),
mirroring `Hop1FlatBound.cliKeygenAbstractLinks_closed` for Theorem 2c (`CliSecurePostQuantumHndl`
in `Computational/Theorems/Main.lean`):
1. Instantiates Stage 1 via `KeygenHndlHop1Wrap.hndlKeygenHop1_flatStage1_bundle` (`R_h`,
   `cliDslBA_hop1KeygenHndl`, `≤ 165_000_000` bits, `340 / 155_500 / 114` phase lengths);
2. Discharges `CliHaltedPointwiseCoupledKeygenHndl` via `KeygenHndlDirBridge` +
   `KeygenHndlHop1Wrap.bhE2EHndlExpWithKiSessionTracked_eq_cliDslBA_hop1KeygenHndl`;
3. Discharges the standard-model post-quantum handshake bound via
   `HndlKindRam.flatLink_cli_hndl_keyInd_of_stage1` +
   `HndlMode3MPrimLink.inSecKeyInd1KeyHndlMPrim_le_bound`;
4. Discharges all `qStart` zero-DDH Forward-Secrecy session bounds via
   `MultiSessLift.hndl_cli_sessScalarBound_of_stage1`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.WordRAM.CompCli.KeygenHndlLinks

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (Fits RAMWidthOK RAMWordWindow ramLinkFactor ramTime ramTime0 ramQueryIOK)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Delta x25519Dh x25519EncPt x25519EncT)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Hndl (hndlKeyIndAnsBound)
open _root_.SignalPqxdh.Security.Abstract (pqxdhAddrBudget pqxdhTimeH ramWireMin)
open _root_.SignalPqxdh.Security.RAM (pqxdhRAMTime pqxdhRAMTimeSplit)
open CryptoVerification.SignalSession (realPEParams realPEParamsWithKeygen)
open CryptoVerification.E2E (keyIndReductionBudget modelPrims modelPrimsWithKeygen)
open CryptoVerification.E2E.Abstract (
  cliAdapterStepCostMin cliAddrBudget cliAdvKMPrimCap cliKeygenWireMin cliModelPrimsA
  cliTimeAdapted cliTimeKi cliWireMin hndlCliWireBound modelAddrBudget modelAdvKMPrimCap
  realMathOracles sessionIOBound
)
open Computational.Proofs.Hndl.CompCli.KeygenHndlAbstractBridge (CliKeygenHndlAbstractLinks)
open Computational.Proofs.Hndl.CompCli.KeygenHndlDirBridge (
  cliHaltedPointwiseCoupledKeygenHndl_cliDslBA_hop1Keygen
)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRam (flatLink_cli_hndl_keyInd_of_stage1)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlMode3MPrimLink (inSecKeyInd1KeyHndlMPrim_le_bound)
open Computational.Proofs.Hndl.WordRAM.CompCli.KeygenHndlHop1Wrap (
  bhE2EHndlExpWithKiSessionTracked_eq_cliDslBA_hop1KeygenHndl
  cliDslBA_hop1KeygenHndl cliDslBA_hop1KeygenHndl_allQueriesFit
  hndlKeygenHop1StepMax hndlKeygenHop1Transducer
  hndlKeygenHop1_flatStage1_bundle targetAdvPerInstanceBounded_cliDslBA_hop1KeygenHndl
  targetFsGuarded_cliDslBA_hop1KeygenHndl
)
open Computational.Proofs.Hndl.WordRAM.CompCli.MultiSessLift (hndl_cli_sessScalarBound_of_stage1)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (ramWidthOK_two_ramTimeMin_of_addr)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (modelPrims_spqrOutBounded)
open Computational.Proofs.WordRAM.Form1.Cli.AbstractBridge (x25519Pt_encode_le_512)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (cliAddrBudget_lt_bank_and_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (
  ramWidthOK_pqxdh_of_modelAddrBudget
)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (pqxdhRAMTimeMin_le_addrBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqxdhRAMTimeMin ramWidthOK_mono)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)

/-! ## 1. Spec ↔ Proof-Side Definitional Bridge Lemmas -/

private theorem proof_pqxdhHndlKeyIndMPrimBoundδ_eq_spec {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [_root_.MainSecurity.BitCodec Pt] [Inhabited Pt]
    (S : Setup) (MP : CryptoVerification.E2E.Abstract.ModelPrimBundle ℓ Pt)
    (b : QueryBudget) (δ : ℝ≥0∞) (w T D cAdvK : ℕ) :
    Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs.pqxdhHndlKeyIndMPrimBoundδ
        ℓ Pt S MP b δ w T D cAdvK =
      CryptoVerification.E2E.Abstract.pqxdhHndlKeyIndMPrimBoundδ
        ℓ Pt S MP b δ w T D cAdvK := by
  unfold Computational.Proofs.Hndl.WordRAM.CompCli.HndlMPrimDefs.pqxdhHndlKeyIndMPrimBoundδ
    CryptoVerification.E2E.Abstract.pqxdhHndlKeyIndMPrimBoundδ
  congr 1

private theorem proof_sessionHndlScalarBoundMW_eq_spec {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] [_root_.MainSecurity.BitCodec Pt] [Inhabited Pt]
    (C : _root_.CryptoGames.LibsignalSession.Crypto)
    (Dh : _root_.CryptoGames.CKA.DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes)
    (qep q : ℕ) (δ : ℝ≥0∞)
    (MP : CryptoVerification.E2E.Abstract.ModelPrimBundle ℓ Pt) (w T D q_mprim : ℕ) :
    Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses.sessionHndlScalarBoundMW
        C Dh encPt qep q δ
        (Computational.Proofs.Hndl.WordRAM.CompCli.SessClasses.evalSessHndlMPrimInSecs
          ℓ Pt MP q w T D q_mprim) =
      CryptoVerification.E2E.Abstract.sessionHndlScalarBoundMW
        C Dh encPt qep q δ
        (CryptoVerification.E2E.Abstract.evalSessHndlMPrimInSecs ℓ Pt MP q w T D q_mprim) :=
  rfl

/-! ## 2. Mode-3 Handshake Side-Condition Arithmetic -/

private theorem mul65_lt_bankSz_of_ramWidthOK16_kg {w A N : ℕ}
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (16 * A) N) :
    65 * A < bankSz w := by
  have hw64 : 64 ≤ w := hWin.1
  have hLt : (16 * A + N + 1) * (w + 1) <
      2 ^ (Nat.log 2 ((16 * A + N + 1) * (w + 1)) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hPow : 2 ^ (Nat.log 2 ((16 * A + N + 1) * (w + 1)) + 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) hW
  have h2w : 2 ^ w = 16 * bankSz w := by
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, show 4 + (w - 4) = w by omega]
  have hMul : (16 * A + N + 1) * 65 ≤ (16 * A + N + 1) * (w + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

private theorem cliAdvKMPrimCap_le_cliAddrBudget_kg (S : Setup) (ℓ qep : ℕ) (b : QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (T_A n : ℕ) :
    cliAdvKMPrimCap S ℓ qep b qStart qs ≤ cliAddrBudget S ℓ qep b qStart qs T_A n := by
  unfold cliAdvKMPrimCap cliAddrBudget modelAddrBudget cliTimeAdapted modelAdvKMPrimCap
  dsimp only
  omega

private theorem pqxdhIO_le_addrBudget_kg (S : Setup) (b : QueryBudget) (T_A nIO : ℕ) :
    1024 * ((b.q_total + 1) * (nIO + 1)) + 1024 ≤ pqxdhAddrBudget S b T_A nIO := by
  unfold pqxdhAddrBudget pqxdhTimeH ramTime ramQueryIOK ramTime0
  dsimp only
  omega

private theorem hndlMode3SideConditions_of_cliWidth_kg
    (S : Setup) (ℓ qep : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n T_A : ℕ) (hWin : RAMWordWindow w) (hnMin : cliWireMin ≤ n)
    (hW : RAMWidthOK w
      (16 * cliAddrBudget S ℓ qep b qStart qs T_A (hndlCliWireBound S b qStart n))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))) :
    let n_h := hndlCliWireBound S b qStart n
    let bK := keyIndReductionBudget S qStart b
    let cAdvK := cliAdvKMPrimCap S ℓ qep b qStart qs
    let nIO := n_h + 2 ^ 18
    ramWireMin ≤ n_h ∧
    n_h ≤ nIO ∧
    hndlKeyIndAnsBound S bK 0 + 2 ^ 18 ≤ nIO ∧
    RAMWidthOK w (2 * pqxdhRAMTimeMin S bK bK.q_ro nIO) nIO ∧
    8 * nIO + 1024 < bankSz w ∧
    16 * (min (pqxdhRAMTime S bK nIO) (pqxdhRAMTimeSplit S bK bK.q_ro nIO) + nIO + 2) <
      bankSz w ∧
    cAdvK < bankSz w ∧
    Fits w bK.q_total := by
  intro n_h bK cAdvK nIO
  let T_ki := cliTimeKi S ℓ qep b qStart qs T_A n_h
  have hW_pq : RAMWidthOK w (16 * pqxdhAddrBudget S bK T_ki nIO) nIO :=
    ramWidthOK_pqxdh_of_modelAddrBudget (T_A := cliTimeAdapted S ℓ qep b qStart qs T_A n_h) hW
  have hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S bK bK.q_ro nIO) nIO :=
    ramWidthOK_two_ramTimeMin_of_addr (q_off := bK.q_ro) (Nat.le_add_right _ _) hW_pq
  have hCli65 : 65 * cliAddrBudget S ℓ qep b qStart qs T_A n_h < bankSz w :=
    mul65_lt_bankSz_of_ramWidthOK16_kg hWin hW
  have hPq65 : 65 * pqxdhAddrBudget S bK T_ki nIO < bankSz w :=
    mul65_lt_bankSz_of_ramWidthOK16_kg hWin hW_pq
  have hIOAddr := pqxdhIO_le_addrBudget_kg S bK T_ki nIO
  have hMinAddr : min (pqxdhRAMTime S bK nIO) (pqxdhRAMTimeSplit S bK bK.q_ro nIO) ≤
      pqxdhAddrBudget S bK T_ki nIO :=
    pqxdhRAMTimeMin_le_addrBudget S bK (Nat.le_add_right _ _) T_ki nIO
  have hProdGeN : nIO + 1 ≤ (bK.q_total + 1) * (nIO + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hProdGeQ : bK.q_total + 1 ≤ (bK.q_total + 1) * (nIO + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hAdvLe := cliAdvKMPrimCap_le_cliAddrBudget_kg S ℓ qep b qStart qs T_A n_h
  have h2w : 2 ^ w = 16 * bankSz w := by
    have hw64 : 64 ≤ w := hWin.1
    unfold bankSz
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_add, show 4 + (w - 4) = w by omega]
  refine ⟨?_, ?_, ?_, hOK, ?_, ?_, ?_, ?_⟩
  · unfold ramWireMin cliWireMin at *; dsimp only [n_h]; unfold hndlCliWireBound; dsimp only; omega
  · dsimp only [nIO]; omega
  · dsimp only [nIO, n_h, bK]; unfold hndlKeyIndAnsBound hndlCliWireBound cliWireMin at *
    dsimp only; omega
  · omega
  · omega
  · omega
  · unfold Fits; omega

/-! ## 3. Closed `CliKeygenHndlAbstractLinks` Witness -/

/-- **Unconditional closed Word-RAM link witness for Theorem 2c (`CliSecurePostQuantumHndl`):**
discharges `CliKeygenHndlAbstractLinks S ℓ` for every `(S, ℓ)` with `0` `sorry` and strictly
`std3` axioms. -/
theorem cliKeygenHndlAbstractLinks_closed (S : Setup) (ℓ : ℕ) :
    CliKeygenHndlAbstractLinks S ℓ := by
  intro hSetup hℓ P hP δ_kem hKemBin qep b qStart qs hq32 w n₀ T_A D_A hWin hn₀Min
    n_h nIO qDR qTot hW hFitsD A hA_inst hCoins hA_ram
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let c1_exec := cliAdapterStepCostMin S ℓ b qStart qDR
  let B_A := cliDslBA_hop1KeygenHndl S ℓ b qStart w (hwPos hWin) A
  have hS : _root_.SignalPqxdh.SetupFits32 S := hSetup.1
  have hP_m : _root_.SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X realPEParams) := hP
  have hSpqr := modelPrims_spqrOutBounded X realPEParams
  have hAddrB := cliAddrBudget_lt_bank_and_ramWidthOK S ℓ qep b qStart qs w n_h T_A hWin hW
  have hW_adapt : RAMWidthOK w (16 * ramTime c1_exec qTot nIO) nIO :=
    ramWidthOK_mono (Nat.mul_le_mul_left 16 hAddrB.2.2.1) le_rfl hW
  let R₁ := hndlKeygenHop1Transducer S ℓ qep b qStart qs w n_h hWin hS hℓ hW_adapt
  obtain ⟨hr₁, hRelocR1, hL1I, hL1H, hL1F, hTimeR1, hStepLe1, hPhases, hAdv1⟩ :=
    hndlKeygenHop1_flatStage1_bundle S ℓ qep b qStart qs w n₀ hWin hS hℓ hW_adapt
  obtain ⟨_, _, hEqBA0⟩ := hAdv1 A hA_inst hA_ram.2
  have hB_tgt := targetAdvPerInstanceBounded_cliDslBA_hop1KeygenHndl S ℓ b qStart w (hwPos hWin)
    A qs hA_inst
  have hB_fs := targetFsGuarded_cliDslBA_hop1KeygenHndl S ℓ b qStart w (hwPos hWin) A
  obtain ⟨hB_fitIO, hB_fitKi⟩ := cliDslBA_hop1KeygenHndl_allQueriesFit S ℓ qep n_h b qStart w
    (hwPos hWin) A hA_ram.2
  have hCoupled0 := cliHaltedPointwiseCoupledKeygenHndl_cliDslBA_hop1Keygen S ℓ hSetup hP qep hℓ
    b qStart qs A hA_inst hCoins
  have hCoupled :
      Computational.Proofs.Hndl.CompCli.KeygenHndlDirBridge.CliHaltedPointwiseCoupledKeygenHndl
        S ℓ realMathOracles realPEParamsWithKeygen qep b qStart qs A B_A := by
    intro run₀ hSpec hKg hDir δ_k hKb δ_s hSk
    have h0 := hCoupled0 run₀ hSpec hKg hDir δ_k hKb δ_s hSk
    have hEqDist := bhE2EHndlExpWithKiSessionTracked_eq_cliDslBA_hop1KeygenHndl
      (Computational.Proofs.LibsignalCli.MainHaltedDefs.kemFailCoreTracker
        realPEParamsWithKeygen.base.C.F realPEParamsWithKeygen.base.Q.K)
      true S P realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K qep
      x25519DecT x25519EncT b qStart w (hwPos hWin) A
    have hBiasEq :
        𝒟[Computational.Proofs.Hndl.CompCli.Defs.bhE2EHndlExpWithKiSessionTracked
            (Computational.Proofs.LibsignalCli.MainHaltedDefs.kemFailCoreTracker
              realPEParamsWithKeygen.base.C.F realPEParamsWithKeygen.base.Q.K)
            true S P (Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P)
            realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K qep x25519DecT
            x25519EncT
            (Computational.Proofs.LibsignalCli.Keygen.Hop1FixA.cliDslBA_hop1Keygen S ℓ b qStart
              (Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase.clampRevDhCli
                (Computational.Proofs.Hndl.CompCli.Defs.guardPostCorrCli A)))].boolBias =
          𝒟[Computational.Proofs.Hndl.CompCli.Defs.bhE2EHndlExpWithKiSessionTracked
              (Computational.Proofs.LibsignalCli.MainHaltedDefs.kemFailCoreTracker
                realPEParamsWithKeygen.base.C.F realPEParamsWithKeygen.base.Q.K)
              true S P (Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P)
              realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K qep x25519DecT
              x25519EncT B_A].boolBias :=
      congrArg MeasureTheory.Measure.boolBias hEqDist.evalDist_eq
    exact h0.trans_eq (congrArg (fun x : ℝ≥0∞ =>
      x + 2 * _root_.SignalPqxdh.Security.kemDecapsFailureTermActive S b.q_on δ_k +
        2 * (qDR : ℝ≥0∞) * δ_s) hBiasEq)
  have hKiInSec := flatLink_cli_hndl_keyInd_of_stage1 S ℓ hS X hP_m qep hℓ b qStart qs w n₀ T_A D_A
    hWin hn₀Min hW hFitsD A hA_inst hA_ram B_A hB_tgt hB_fitIO hB_fitKi
    R₁ hr₁ 165000000 le_rfl hRelocR1 hL1I hL1H hL1F (ramTime c1_exec qTot nIO)
    (hndlKeygenHop1StepMax w S ℓ b qStart nIO) hTimeR1 hStepLe1 hPhases (hEqBA0 P hP hSpqr)
  obtain ⟨hnKiMin, hnKiIO, hnAnsIO, hOK, hIOLt, hBank16, hcAdvK, hFuelFit⟩ :=
    hndlMode3SideConditions_of_cliWidth_kg S ℓ qep b qStart qs w n₀ T_A hWin hn₀Min hW
  have hKiMode3 := inSecKeyInd1KeyHndlMPrim_le_bound
    (MP := cliModelPrimsA ℓ P) (nIO := n_h + 2 ^ 18)
    (T_B := cliTimeKi S ℓ qep b qStart qs T_A n_h)
    hS x25519Pt_encode_le_512 hP hSpqr hKemBin hWin hFitsD
    hnKiMin hnKiIO hnAnsIO hOK hIOLt hBank16 hcAdvK hFuelFit
  have hKiBound :
      Computational.Proofs.Hndl.CompCli.Defs.KeyInd1KeyHndlAdvantage S P
          ⟨(Computational.Proofs.Hndl.CompCli.Defs.bhHndlKindRedWithSessionTracked
            (Computational.Proofs.LibsignalCli.MainHaltedDefs.kemFailCoreTracker
              realPEParamsWithKeygen.base.C.F realPEParamsWithKeygen.base.Q.K)
            P realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K qep
            x25519DecT x25519EncT).eval (fun _ => B_A) ()⟩ ≤
        CryptoVerification.E2E.Abstract.pqxdhHndlKeyIndMPrimBoundδ ℓ X25519Pt S
          (cliModelPrimsA ℓ P) (keyIndReductionBudget S qStart b) δ_kem w
          (CryptoVerification.E2E.Abstract.cliKeygenHndlPrimTime S ℓ qep b qStart qs T_A n_h)
          (CryptoVerification.E2E.Abstract.cliKeygenHndlPrimDesc D_A)
          (cliAdvKMPrimCap S ℓ qep b qStart qs) := by
    rw [← proof_pqxdhHndlKeyIndMPrimBoundδ_eq_spec]
    exact hKiInSec.trans hKiMode3
  have hFitsDA : Fits w (ramLinkFactor * D_A) :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hFitsD
  have hSessBound : ∀ k < qStart, ∀ flip : Bool,
      𝒟[CryptoVerification.E2E.stageOneAsProbComp
          ((Computational.Proofs.Hndl.CompCli.Defs.bhHndlPrefixRedWithSessionTracked
            (Computational.Proofs.LibsignalCli.MainHaltedDefs.kemFailCoreTracker
              realPEParamsWithKeygen.base.C.F realPEParamsWithKeygen.base.Q.K)
            P (Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P)
            realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K qep
            x25519DecT x25519EncT k).eval1 (fun _ => B_A) () qTot false) >>=
        fun o =>
          Prod.fst <$> Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.gameRTrackHalted
            Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge.sampledSessionPqrOf
            realPEParamsWithKeygen.base.C.F realPEParamsWithKeygen.base.Q.K
            (CryptoVerification.E2E.sessionSchemeFixedSpk
              (CryptoVerification.E2E.paramsIdsWithSpqr realPEParamsWithKeygen.base.C
                (CryptoVerification.LibsignalSpqrV1.spqrV1SessionUniformCoins
                  realPEParamsWithKeygen.base.C.F realPEParamsWithKeygen.base.Q.K)
                o.1.idA o.1.idB)
              ℓ o.1.spkCoins)
            3 qep (CryptoVerification.E2E.configRefuseEarlyBobCorr x25519DecT x25519EncT)
            ((Computational.Proofs.Hndl.CompCli.Defs.bhHndlPrefixRedWithSessionTracked
              (Computational.Proofs.LibsignalCli.MainHaltedDefs.kemFailCoreTracker
                realPEParamsWithKeygen.base.C.F realPEParamsWithKeygen.base.Q.K)
              P (Computational.Proofs.Hndl.CompCli.Defs.pqxdhKeyIndImpl1KeyHndl S P)
              realPEParamsWithKeygen.base.C realPEParamsWithKeygen.base.Q.K qep
              x25519DecT x25519EncT k).eval2 o.2 flip qTot false)].boolBias ≤
        CryptoVerification.E2E.Abstract.sessionHndlScalarBoundMW realPEParamsWithKeygen.base.C
          x25519Dh x25519EncPt (min qep (qs k + 4)) (qs k) x25519Delta
          (CryptoVerification.E2E.Abstract.evalSessHndlMPrimInSecs ℓ X25519Pt
            (cliModelPrimsA ℓ P) (qs k) w
            (CryptoVerification.E2E.Abstract.cliKeygenTimeSess S ℓ qep b qStart qs T_A n_h)
            (ramLinkFactor * D_A + 2 ^ 33)
            (CryptoVerification.E2E.Abstract.cliKeygenSessMPrimCap S ℓ qep b qStart qs)) := by
    intro k hk flip
    rw [← proof_sessionHndlScalarBoundMW_eq_spec]
    exact hndl_cli_sessScalarBound_of_stage1 S ℓ hS X hP_m qep hℓ b qStart qs hq32 w n₀ T_A D_A
      hWin hn₀Min hW hFitsDA A hA_inst hA_ram k hk flip B_A hB_tgt hB_fs hB_fitIO
      R₁ hr₁ hRelocR1 hL1I hL1H hL1F (ramTime c1_exec qTot nIO)
      (hndlKeygenHop1StepMax w S ℓ b qStart nIO) hTimeR1 hStepLe1 hPhases (hEqBA0 P hP hSpqr)
  exact ⟨B_A, hB_tgt, hCoupled, hKiBound, hSessBound⟩

end Computational.Proofs.Hndl.WordRAM.CompCli.KeygenHndlLinks
