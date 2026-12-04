/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle

/-!
# Canonical Macro-Free PQXDH Resource Assembly & Abstract Lemma 1 Bridges (`PqCanonRes`, L5)

Untrusted, proofs only (`Computational/Proofs/`). Completes the L5 Form-1 PQXDH unification layer
above `PqCanonSimHoles` and `AbstractBridge`:

1. **Total `(w : ℕ)` canonical reduction families (`keyIndPqMFReds` & `authPqMFReds`, §1):**
   Extends `keyIndPqMFRedsOf` (`pqEMF w`, `Bm = 35`, `RAMMacros.none`) and `authPqMFRedsOf`
   (`pqAuthEMF w`, `Bm = 35`, `RAMMacros.none`) to total functions of `(b, w, n)` with closed
   `r ≤ 256` (`r = 16`) and tight `256 * descBits ≤ 2 ^ 35` (`KeyInd`) / `≤ 2 ^ 38` (`Auth`).
   Note on `descBits` template overhead (`2 ≤ τ`, `C ≥ 91`): `pqEMF w` satisfies `ExtL 98`
   (`C = 98 ≥ 91`, `τ = 3 ≥ 2`), `pqAuthEMF w` satisfies `ExtL 1060` (`C = 1060 ≥ 91`,
   `τ = 9 ≥ 2`), and the native query template `PqQuerySer` has `C = 1145 ≥ 91` (`τ = 9 ≥ 2`);
   `PqMFTightKeyInd`, `PqMFTightAuth`, and `PqCanonSimHoles` bypass the loose `ramDescH` envelope
   to establish sharp `descBits ≤ 2 ^ 27` (`256 * descBits ≤ 2 ^ 35`) and `descBits ≤ 2 ^ 30`
   (`256 * descBits ≤ 2 ^ 38`) across all `RAMWordWindow w` (`64 ≤ w ≤ 192`).
2. **Canonical 50%-margin time-split envelopes (`pqCanonTUnif`, `pqCanonTSplit`, §2):**
   Fixes `pqCanonTUnif S b nIO := 32768 * stepCostBudgetRAM S b + 500 * ((b.q_total + 1) * (nIO + 1))`
   and `pqCanonTSplit S b q_off nIO := 32768 * stepCostBudgetSplitRAM S b q_off +
   500 * ((b.q_total + 1) * (nIO + 1))` at per-phase executed query cap `pqCanonPhaseQCap = 2500`,
   discharging all four `2 * T + 16 * Q_exec + 64 ≤ pqxdhRAMTime{,Split}` inequalities of
   `Res1ForAbstract` and `Res2ForAbstract` unconditionally while guaranteeing
   `19,260,235,776 ≤ min pqCanonTUnif pqCanonTSplit` (`> 19.26B` words of address-space headroom
   above `HB = wordsFor w nIO + 2,000,005` even at `b = ⟨0, 0, 0, 0⟩`).
3. **Unified `KeyIndCompileSimHolesPqMF` → `CanonKeyIndKernelSimH` → `KeyIndAdvLinkSpqr` (§3):**
   Provides the 3-arm `CompiledSim1` / `CompiledSim2Q` counterpart of `AuthCompileSimHolesPqMF`
   over `(pqEMF w, pqECNatAuthSigDdhG w hw (2 ^ 15) / pqECNatAuthPrim w hw (2 ^ 17))`.
4. **`KeyIndCanonPhaseHyps` & `AuthCanonPhaseHyps` → `KeyIndUnboundedRAMHyps` /
   `Auth1KeyUnboundedRAMHyps` / `Form1*ForAbstract` / `Pqxdh*Abstractδ*` (§4):**
   Packages the remaining run-local phase-execution obligations (worst-case `RAMHandleChainHaltsByKind`
   / `RAMStage1ChainHaltsByKind` awaiting TCH's `Compile/Touched` `touched < S` sidecar, honest
   response canonicality, challenger `queryCaps`, and `CompiledSim` phase invariants) into
   `w = 64`-satisfiable bundles and wires them at **both** `(2 ^ 35, 2 ^ 38)` and
   `(keyIndAdviceBudget, authAdviceBudget)`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes

open scoped ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec OracleRAMTransducer RAMKindBudget
  RAMKindBudget2 RAMMacros RAMTwoStageTotalTime RAMWordWindow TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec ramTime ramWireMax restrictAnsAt specAnsAt)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes CryptoWellFormedPrimitivesδ
  KeyIndAdversary Primitives QueryBudget Setup SetupFits32 activeDhCount activeIdCount
  activeOpkCount activeSendCount activeSendOpkCount activeSpkCount authMaxWireLen
  gdhPrimQueryBudget gdhQueryBudget isGameQuery isKeyIndOnlineQuery isKeyIndRoQuery
  pqxdhKeyIndBoundActive primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (KeyIndReductionFamily PqxdhKeyIndReductionBoundδ
  authGdhQueryBudget authKindCounts keyIndKindCounts pqxdhKeyIndAdvantageBoundActiveδ
  stepCostBudgetRAM stepCostBudgetSplitRAM stepCostLead)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire cpaWire gdhWire
  intWire keyIndGame mkWire pqxdhRAMTime pqxdhRAMTimeSplit ramWireMin shcrWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt PqxdhAuth1KeyAbstractδ
  PqxdhAuth1KeyAbstractδAt PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt
  PqxdhKeyIndAbstractδ PqxdhKeyIndAbstractδAt authAdviceBudget keyIndAdviceBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindBundle
  (pqxdhKeyInd1KeyKindCostedSims_securityδ)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH shcrKeyInd1KeyKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (shcrYOK)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2 pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 canonAuthSigDdhR
  pqAuthPrimWireSecW pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort
  kernelSim2_withKindFuels2_holes pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns
  keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthKernelSim (CompiledSim1 CompiledSim2Q)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds KeyIndReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded
  Auth1KeyUnboundedRAMHyps CkInHonest CpaIn₂Honest Form1Auth1KeyForAbstract Form1KeyIndForAbstract
  GdhInHonest IntAnsHonest KeyIndAdvLinkSpqr KeyIndUnboundedRAMHyps MkAnsHonest PrimAnsHonest
  RAMHandleChainHaltsByKind RAMHandleChainHonestResp RAMStage1ChainHaltsByKind
  RAMStage1ChainHonestResp Res1ForAbstract Res2ForAbstract ShcrIn₁Honest ShcrIn₂Honest
  SigDdhAnsHonest SigInHonest UnboundedAuthSide UnboundedSide UnitInHonest authNIO cpaChOK
  gdhChalPreds intChalPreds isQueryBoundP_min isQueryBoundP_mono_pred keyIndNIO liftChalPred
  mkChalPreds pqChalAnsBudget pqPrimAnsBudget pqxdhAuth1KeyForAbstract_of_kindHyps
  pqxdhKeyIndForAbstract_of_hyps pqxdhRAMTimeMin primChalPreds sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (AuthTransducerLinks KeyIndTransducerLinks pqxdhAbstractδAt_of_form1 pqxdhAbstractδ_of_form1 pqxdhAuth1KeyAbstractδAt_of_kindHyps pqxdhAuth1KeyAbstractδ_of_kindHyps_38 pqxdhCorrectAndSecureAbstractδAt_of_form1 pqxdhCorrectAndSecureAbstractδ_of_form1 pqxdhKeyIndAbstractδAt_of_form1 pqxdhKeyIndAbstractδ_of_form1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthCanonKernelSimG AuthCompileSimHolesPqMF AuthNatFuels CanonKeyIndKernelSimH KeyIndNatFuels authAdvLinkSpqr_of_canonKernelSim authAnsCap authPqMFRedsOf authPqMFRedsOf_ck_desc_le_38 authPqMFRedsOf_cpa_desc_le_38 authPqMFRedsOf_gdh_desc_le_38 authPqMFRedsOf_int_desc_le_38 authPqMFRedsOf_msgk_desc_le_38 authPqMFRedsOf_r_le authPqMFRedsOf_shcr_desc_le_38 authPqMFRedsOf_sig_desc_le_38 canonKiGdhNatRCG canonKiShcrHNatRC2Of canonKiSigNatRCG keyIndAdvLinkSpqr_of_canonKernelSimH keyIndAnsCap keyIndPqMFRedsOf keyIndPqMFRedsOf_gdh_desc_le_35 keyIndPqMFRedsOf_r_le keyIndPqMFRedsOf_shcr_desc_le_35 keyIndPqMFRedsOf_sig_desc_le_35)

/-! ## 1. Total `(w : ℕ)` Canonical Reduction Families (`keyIndPqMFReds` & `authPqMFReds`) -/

/-- Default 16-register empty 1-stage transducer used outside `64 ≤ w` (unreachable under
`UnboundedSide` / `UnboundedAuthSide`). -/
@[expose] def dummyOracleRAMTransducer : OracleRAMTransducer where
  r := 16
  initP := []
  handleP := []
  finishP := []
  tInit := 0
  tStep := 0
  tFin := 0
  tStepK := []

/-- Default 16-register empty 2-stage transducer used outside `64 ≤ w` (unreachable under
`UnboundedSide` / `UnboundedAuthSide`). -/
@[expose] def dummyTwoStageRAMTransducer : TwoStageRAMTransducer where
  r := 16
  initP := []
  handlePreP := []
  chDoneP := []
  resumeP := []
  handlePostP := []
  finishP := []
  tInit := 0
  tPre := 0
  tCD := 0
  tRes := 0
  tPost := 0
  tFin := 0
  tPreK := []
  tPostK := []

/-- **Total `(b, w, n)` canonical hoisted macro-free `KeyIndReds` family** (`pqEMF w`, `Bm = 35`,
`RAMMacros.none`). Equal to `keyIndPqMFRedsOf S b hw n (F b w n)` whenever `hw : 64 ≤ w`. -/
@[expose] def keyIndPqMFReds (S : Setup) (F : QueryBudget → ℕ → ℕ → KeyIndNatFuels)
    (b : QueryBudget) (w n : ℕ) : KeyIndReds :=
  if hw : 64 ≤ w then
    keyIndPqMFRedsOf S b hw n (F b w n)
  else
    { sig := dummyOracleRAMTransducer
      shcr := dummyTwoStageRAMTransducer
      gdh := dummyOracleRAMTransducer }

/-- **Total `(b, w, n)` canonical hoisted macro-free `AuthReds` family** (`pqAuthEMF w`, `Bm = 35`,
`RAMMacros.none`). Equal to `authPqMFRedsOf S b hw n (F b w n)` whenever `hw : 64 ≤ w`. -/
@[expose] def authPqMFReds (S : Setup) (F : QueryBudget → ℕ → ℕ → AuthNatFuels)
    (b : QueryBudget) (w n : ℕ) : AuthReds :=
  if hw : 64 ≤ w then
    authPqMFRedsOf S b hw n (F b w n)
  else
    { sig := dummyOracleRAMTransducer
      shcr := dummyTwoStageRAMTransducer
      gdh := dummyOracleRAMTransducer
      ck := dummyOracleRAMTransducer
      msgk := dummyOracleRAMTransducer
      cpa := dummyTwoStageRAMTransducer
      int := dummyOracleRAMTransducer }

theorem keyIndPqMFReds_of_ge64 (S : Setup) (F : QueryBudget → ℕ → ℕ → KeyIndNatFuels)
    (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    keyIndPqMFReds S F b w n = keyIndPqMFRedsOf S b hw n (F b w n) := by
  simp [keyIndPqMFReds, hw]

theorem authPqMFReds_of_ge64 (S : Setup) (F : QueryBudget → ℕ → ℕ → AuthNatFuels)
    (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    authPqMFReds S F b w n = authPqMFRedsOf S b hw n (F b w n) := by
  simp [authPqMFReds, hw]

/-! ## 2. Canonical Time-Split Envelopes (`pqCanonTUnif`, `pqCanonTSplit`) & `Res*ForAbstract` Closers -/

/-- Canonical uniform transducer time budget leaving `2×` bank-1 relocation headroom plus
`1536 * stepCostBudgetRAM S b + 24 * ((b.q_total + 1) * (nIO + 1)) + 1024` executed-query overhead
inside `pqxdhRAMTime S b nIO`. -/
@[expose] def pqCanonTUnif (S : Setup) (b : QueryBudget) (nIO : ℕ) : ℕ :=
  32000 * stepCostBudgetRAM S b + 500 * ((b.q_total + 1) * (nIO + 1))

/-- Canonical per-kind transducer time budget leaving `2×` bank-1 relocation headroom plus
`1536 * stepCostBudgetSplitRAM S b q_off + 24 * ((b.q_total + 1) * (nIO + 1)) + 1024`
executed-query overhead inside `pqxdhRAMTimeSplit S b q_off nIO`. -/
@[expose] def pqCanonTSplit (S : Setup) (b : QueryBudget) (q_off nIO : ℕ) : ℕ :=
  32000 * stepCostBudgetSplitRAM S b q_off + 500 * ((b.q_total + 1) * (nIO + 1))

/-- Per-phase fixed-phase (`initP` / `chDoneP` / `resumeP` / `finishP`) executed challenger-query
cap, dominating `Comp.queries` across all 10 hoisted PQXDH reductions while bounded by both
`stepCostBudgetRAM S b` and `stepCostBudgetSplitRAM S b q_off`. -/
@[expose] def pqCanonQFix (S : Setup) (b : QueryBudget) (q_off : ℕ) : ℕ :=
  min (stepCostBudgetRAM S b) (stepCostBudgetSplitRAM S b q_off)

/-- Per-kind (`0` = online, `1` = offline random-oracle) executed challenger-query cap for
`handleP` / `handlePreP` / `handlePostP`, dominating syntactic `Comp.queries` on both kind-0 and
kind-1 arms across all 10 hoisted `KeyInd` and `Auth` reductions. -/
@[expose] def pqCanonQKind (S : Setup) (b : QueryBudget) (q_off : ℕ) : Fin 2 → ℕ :=
  let M_on := min b.q_on b.q_total
  let M_off := min q_off b.q_total
  ![8 * M_off + 16 * M_on + 128 * (min M_on S.N_dh + min M_on S.N_sess_tot) + 2500,
    16 * M_on + 2500]

theorem two_pow_18_le_keyIndNIO (n : ℕ) : 2 ^ 18 ≤ keyIndNIO n := by
  unfold keyIndNIO; omega

theorem two_pow_18_le_authNIO (n : ℕ) : 2 ^ 18 ≤ authNIO n := by
  unfold authNIO
  exact le_trans (by decide : 2 ^ 18 ≤ 2 ^ 20) (Nat.le_max_right _ _)

theorem keyIndKindCounts_le_q_total (b : QueryBudget) :
    keyIndKindCounts b 0 ≤ b.q_total ∧ keyIndKindCounts b 1 ≤ b.q_total :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

theorem authKindCounts_le_q_total (b : QueryBudget) :
    authKindCounts b 0 ≤ b.q_total ∧ authKindCounts b 1 ≤ b.q_total :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

theorem pqCanonQKind_one_le_zero (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    pqCanonQKind S b q_off 1 ≤ pqCanonQKind S b q_off 0 := by
  dsimp only [pqCanonQKind, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  omega

private theorem ramTime_expand (c q nIO : ℕ) :
    ramTime c q nIO = 65536 * c + 1024 * ((q + 1) * (nIO + 1)) + 1024 := by
  simp only [ramTime, MainSecurity.RAMBound.ramTimeK, MainSecurity.RAMBound.ramQueryIOK,
    MainSecurity.RAMBound.ramTime0]

private theorem unif_qKind_mul_le_budget (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    32 * (b.q_total * pqCanonQKind S b q_off 0) ≤ stepCostBudgetRAM S b := by
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  set M_on := min b.q_on b.q_total
  set M_off := min q_off b.q_total
  have hOn : M_on ≤ b.q_total := Nat.min_le_right _ _
  have hOff : M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDh : min M_on S.N_dh ≤ min b.q_total S.N_dh :=
    le_min (le_trans (Nat.min_le_left _ _) hOn) (Nat.min_le_right _ _)
  have hSess : min M_on S.N_sess_tot ≤ min b.q_total S.N_sess_tot :=
    le_min (le_trans (Nat.min_le_left _ _) hOn) (Nat.min_le_right _ _)
  have hK0 : 8 * M_off + 16 * M_on + 128 * (min M_on S.N_dh + min M_on S.N_sess_tot) + 2500 ≤
      24 * b.q_total + 2500 + 128 * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) := by
    omega
  have hMul := Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left b.q_total hK0)
  have h1 : 32 * (b.q_total * (24 * b.q_total + 2500)) ≤
      (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) * (b.q_total + 1) := by
    have hL : 587776 ≤ 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32) := by decide
    have hq : 32 * (b.q_total * (24 * b.q_total + 2500)) ≤
        587776 * ((b.q_total + 1) * (b.q_total + 1)) := by
      have e : 587776 * ((b.q_total + 1) * (b.q_total + 1)) =
          32 * (b.q_total * (24 * b.q_total + 2500)) +
            (587008 * (b.q_total * b.q_total) + 1095552 * b.q_total + 587776) := by ring
      rw [e]; exact Nat.le_add_right _ _
    have hm := Nat.mul_le_mul_right ((b.q_total + 1) * (b.q_total + 1)) hL
    have e2 : (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) * (b.q_total + 1) =
        (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * ((b.q_total + 1) * (b.q_total + 1)) := by ring
    rw [e2]; exact le_trans hq hm
  have h2 : 32 * (b.q_total * (128 * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot))) ≤
      2 ^ 15 * (b.q_total + 1) * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) := by
    have e1 : 32 * (b.q_total * (128 * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot))) =
        4096 * b.q_total * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) := by ring
    rw [e1]
    exact Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by decide : 4096 ≤ 2 ^ 15) (Nat.le_succ b.q_total))
  unfold stepCostBudgetRAM
  dsimp only
  have hDist : 32 * (b.q_total * (24 * b.q_total + 2500 +
      128 * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot))) =
      32 * (b.q_total * (24 * b.q_total + 2500)) +
        32 * (b.q_total * (128 * (min b.q_total S.N_dh + min b.q_total S.N_sess_tot))) := by ring
  rw [hDist] at hMul
  exact le_trans hMul (le_trans (Nat.add_le_add h1 h2)
    (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem split_qKind_mul_le_budget (S : Setup) (b : QueryBudget) (q_off : ℕ)
    {counts : Fin 2 → ℕ}
    (hc0 : counts 0 ≤ min b.q_on b.q_total) (hc1 : counts 1 ≤ min q_off b.q_total) :
    16 * (counts 0 * pqCanonQKind S b q_off 0 + counts 1 * pqCanonQKind S b q_off 1) ≤
      stepCostBudgetSplitRAM S b q_off := by
  dsimp only [pqCanonQKind, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  set M_on := min b.q_on b.q_total
  set M_off := min q_off b.q_total
  set M_dh := min M_on S.N_dh
  set M_sess := min M_on S.N_sess_tot
  have hm0 := Nat.mul_le_mul_right (8 * M_off + 16 * M_on + 128 * (M_dh + M_sess) + 2500) hc0
  have hm1 := Nat.mul_le_mul_right (16 * M_on + 2500) hc1
  have hStep : 16 * (counts 0 * (8 * M_off + 16 * M_on + 128 * (M_dh + M_sess) + 2500) +
      counts 1 * (16 * M_on + 2500)) ≤
      (256 * (M_on * M_on) + 40000 * M_on) + 2048 * M_on * (M_dh + M_sess) +
        40000 * M_off + 384 * M_off * M_on := by
    have hSum := Nat.mul_le_mul_left 16 (Nat.add_le_add hm0 hm1)
    have e : 16 * (M_on * (8 * M_off + 16 * M_on + 128 * (M_dh + M_sess) + 2500) +
        M_off * (16 * M_on + 2500)) =
        (256 * (M_on * M_on) + 40000 * M_on) + 2048 * M_on * (M_dh + M_sess) +
          40000 * M_off + 384 * M_off * M_on := by ring
    rwa [e] at hSum
  have h1 : 256 * (M_on * M_on) + 40000 * M_on ≤
      (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (M_on + 1) * (M_on + 1) := by
    have hL : 587776 ≤ 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32) := by decide
    have hq : 256 * (M_on * M_on) + 40000 * M_on ≤ 587776 * ((M_on + 1) * (M_on + 1)) := by
      have e : 587776 * ((M_on + 1) * (M_on + 1)) =
          (256 * (M_on * M_on) + 40000 * M_on) +
            (587520 * (M_on * M_on) + 1135552 * M_on + 587776) := by ring
      rw [e]; exact Nat.le_add_right _ _
    have hm := Nat.mul_le_mul_right ((M_on + 1) * (M_on + 1)) hL
    have e2 : (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (M_on + 1) * (M_on + 1) =
        (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * ((M_on + 1) * (M_on + 1)) := by ring
    rw [e2]; exact le_trans hq hm
  have h2 : 2048 * M_on * (M_dh + M_sess) ≤ 2 ^ 15 * (M_on + 1) * (M_dh + M_sess) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide : 2048 ≤ 2 ^ 15) (Nat.le_succ M_on))
  have h3 : 40000 * M_off ≤
      2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) := by
    have ha : M_off ≤ M_off + M_on := Nat.le_add_right _ _
    have hb : 5 ≤ (Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4 :=
      Nat.le_add_left 5 (Nat.log 2 (M_off + 2 * M_on + 1))
    have hm : 2 ^ 13 * M_off * 5 ≤
        2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) ha) hb
    omega
  have h4 : 384 * M_off * M_on ≤ 2 ^ 13 * M_off * M_on :=
    Nat.mul_le_mul_right M_on (Nat.mul_le_mul_right M_off (by decide : 384 ≤ 2 ^ 13))
  unfold stepCostBudgetSplitRAM
  dsimp only
  change 16 * (counts 0 * (8 * M_off + 16 * M_on + 128 * (M_dh + M_sess) + 2500) +
      counts 1 * (16 * M_on + 2500)) ≤
      (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (M_on + 1) * (M_on + 1) +
        2 ^ 15 * (M_on + 1) * (M_dh + M_sess) +
        2 ^ 10 * (M_on + M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
        2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) +
        2 ^ 13 * M_off * M_on + 2 ^ 11 * M_dh ^ 2 + 2 ^ 8 * M_dh * M_sess
  refine le_trans hStep ?_
  omega

/-- Closed 2-stage uniform relocation-time inequality for `pqCanonTUnif`. -/
theorem pqCanonTUnif_2stage_le_ramTime (S : Setup) (b : QueryBudget) (q_off : ℕ)
    {nIO : ℕ} (_hnIO : 2 ^ 18 ≤ nIO) :
    2 * pqCanonTUnif S b nIO +
        16 * (pqCanonQFix S b q_off +
          b.q_total * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off + pqCanonQFix S b q_off +
          b.q_total * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off) + 64 ≤
      pqxdhRAMTime S b nIO := by
  unfold pqxdhRAMTime pqCanonTUnif
  rw [ramTime_expand, Nat.max_eq_left (pqCanonQKind_one_le_zero S b q_off)]
  have hFix : pqCanonQFix S b q_off ≤ stepCostBudgetRAM S b := Nat.min_le_left _ _
  have hK := unif_qKind_mul_le_budget S b q_off
  have hE : 16 * (pqCanonQFix S b q_off + b.q_total * pqCanonQKind S b q_off 0 +
      pqCanonQFix S b q_off + pqCanonQFix S b q_off +
      b.q_total * pqCanonQKind S b q_off 0 + pqCanonQFix S b q_off) + 64 ≤
      1536 * stepCostBudgetRAM S b + 1024 := by omega
  have hIO : 1000 * ((b.q_total + 1) * (nIO + 1)) ≤ 1024 * ((b.q_total + 1) * (nIO + 1)) :=
    Nat.mul_le_mul_right _ (by decide)
  omega

/-- Closed 1-stage uniform relocation-time inequality for `pqCanonTUnif`. -/
theorem pqCanonTUnif_1stage_le_ramTime (S : Setup) (b : QueryBudget) (q_off : ℕ)
    {nIO : ℕ} (hnIO : 2 ^ 18 ≤ nIO) :
    2 * pqCanonTUnif S b nIO +
        16 * (pqCanonQFix S b q_off +
          b.q_total * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off) + 64 ≤
      pqxdhRAMTime S b nIO := by
  refine le_trans ?_ (pqCanonTUnif_2stage_le_ramTime S b q_off hnIO)
  omega

/-- Closed 2-stage per-kind relocation-time inequality for `pqCanonTSplit`. -/
theorem pqCanonTSplit_2stage_le_ramTimeSplit (S : Setup) (b : QueryBudget) (q_off : ℕ)
    {nIO : ℕ} (_hnIO : 2 ^ 18 ≤ nIO) {counts : Fin 2 → ℕ}
    (hc0 : counts 0 ≤ min b.q_on b.q_total) (hc1 : counts 1 ≤ min q_off b.q_total) :
    2 * pqCanonTSplit S b q_off nIO +
        16 * (pqCanonQFix S b q_off +
          counts 0 * max (pqCanonQKind S b q_off 0) (pqCanonQKind S b q_off 0) +
          counts 1 * max (pqCanonQKind S b q_off 1) (pqCanonQKind S b q_off 1) +
          pqCanonQFix S b q_off + pqCanonQFix S b q_off + pqCanonQFix S b q_off) + 64 ≤
      pqxdhRAMTimeSplit S b q_off nIO := by
  unfold pqxdhRAMTimeSplit pqCanonTSplit
  rw [ramTime_expand, Nat.max_self, Nat.max_self]
  have hFix : pqCanonQFix S b q_off ≤ stepCostBudgetSplitRAM S b q_off := Nat.min_le_right _ _
  have hK := split_qKind_mul_le_budget S b q_off hc0 hc1
  have hE : 16 * (pqCanonQFix S b q_off + counts 0 * pqCanonQKind S b q_off 0 +
      counts 1 * pqCanonQKind S b q_off 1 + pqCanonQFix S b q_off +
      pqCanonQFix S b q_off + pqCanonQFix S b q_off) + 64 ≤
      1536 * stepCostBudgetSplitRAM S b q_off + 1024 := by omega
  have hIO : 1000 * ((b.q_total + 1) * (nIO + 1)) ≤ 1024 * ((b.q_total + 1) * (nIO + 1)) :=
    Nat.mul_le_mul_right _ (by decide)
  omega

/-- Closed 1-stage per-kind relocation-time inequality for `pqCanonTSplit`. -/
theorem pqCanonTSplit_1stage_le_ramTimeSplit (S : Setup) (b : QueryBudget) (q_off : ℕ)
    {nIO : ℕ} (hnIO : 2 ^ 18 ≤ nIO) {counts : Fin 2 → ℕ}
    (hc0 : counts 0 ≤ min b.q_on b.q_total) (hc1 : counts 1 ≤ min q_off b.q_total) :
    2 * pqCanonTSplit S b q_off nIO +
        16 * (pqCanonQFix S b q_off + counts 0 * pqCanonQKind S b q_off 0 +
          counts 1 * pqCanonQKind S b q_off 1 + pqCanonQFix S b q_off) + 64 ≤
      pqxdhRAMTimeSplit S b q_off nIO := by
  have h2 := pqCanonTSplit_2stage_le_ramTimeSplit S b q_off hnIO hc0 hc1
  rw [Nat.max_self, Nat.max_self] at h2
  exact le_trans (by omega) h2

/-- Per-arm 1-stage run-local phase & fuel obligations remaining after `desc`, `r_le`, and the
`pqxdhRAMTime{,Split}` relocation inequalities are discharged. -/
structure CanonArm1PhaseOK {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (ansW : W.Domain → ℕ) (honestIn : In → Prop)
    (honestW : (q : W.Domain) → W.Range q → Prop)
    {numClasses : ℕ} (ps : Fin numClasses → W.Domain → Bool)
    (caps : Fin numClasses → ℕ) (wire : TransducerWireSpec G W T In Unit Bool Out)
    (R : OracleRAMTransducer)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  tStep_le : R.tStep ≤ pqCanonTUnif S b nIO
  total_le : R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b nIO
  kind_le : RAMKindBudget R w n 2 counts (pqCanonTSplit S b q_off nIO)
  chain_halts :
    RAMHandleChainHaltsByKind wire R w RAMMacros.none 2 b.q_total counts
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off) n nIO
      (min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) + nIO + 2) ansW
  honestResp :
    RAMHandleChainHonestResp wire R w RAMMacros.none 2 b.q_total counts n honestIn honestW
  /-- Uncapped per-class `IsQueryBoundP` under `honestIn x` and `advOK oa` (without `advOK`,
  1 send + 8 forged recvs give `9 > N_recv_tot + 1` HMAC queries on `Auth.int`, and `q_ro = 0,
  q_roRoot = 100, q_on = 10` gives `4,000 > 1,400` DDH queries on `Auth.{sig,gdh}`; without
  `honestIn x`, `x.length > 32` falls outside `KernelSim1` honest-input hypotheses). -/
  queryCaps :
    ∀ (x : In), honestIn x → (wire.cIn.encode x).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      ∀ j : Fin numClasses,
        IsQueryBoundP
          (simulateQ (restrictAnsAt (spec := W) ansW)
            (R.evalKernel w RAMMacros.none wire (fun _ => oa) x b.q_total))
          (fun q => liftChalPred (W := specAnsAt W ansW) (ps j) q = true)
          (caps j)

/-- Per-arm 2-stage run-local phase & fuel obligations remaining after `desc`, `r_le`, and the
`pqxdhRAMTime{,Split}` relocation inequalities are discharged. -/
structure CanonArm2PhaseOK {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (q_prim : ℕ) (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (chOK : Ch → Prop := fun _ => True)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
  tPre_le : R.tPre ≤ pqCanonTUnif S b nIO
  tPost_le : R.tPost ≤ pqCanonTUnif S b nIO
  total_le : RAMTwoStageTotalTime R b.q_total (pqCanonTUnif S b nIO)
  kind_le : RAMKindBudget2 R w n 2 counts (pqCanonTSplit S b q_off nIO)
  chain_halts :
    RAMStage1ChainHaltsByKind wire R w RAMMacros.none 2 b.q_total b.q_total counts
      (pqCanonQFix S b q_off) (pqCanonQFix S b q_off) (pqCanonQFix S b q_off)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQKind S b q_off) n nIO
      (min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) + nIO + 2)
      pqPrimAnsBudget pqPrimAnsBudget chOK
  honestResp :
    RAMStage1ChainHonestResp wire R w RAMMacros.none 2 b.q_total b.q_total counts n
      honestIn₁ honestIn₂ PrimAnsHonest PrimAnsHonest chOK
  /-- `honestIn₁`/`honestIn₂` are deliberately omitted: `link12_haltsStepAt` and Stage-1 dummy `x₂`
  need arbitrary encoded-length-bounded inputs, and both 2-stage caps are syntactic via `clampIn2`. -/
  queryCaps :
    ∀ (x₁ : In₁) (x₂ : In₂),
      (wire.cIn₁.encode x₁).length ≤ nIO → (wire.cIn₂.encode x₂).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      IsQueryBoundP
        (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ b.q_total
          R.eval2Kernel w RAMMacros.none wire mid x₂ b.q_total)
        (fun q => q.isRight = true)
        q_prim

/-- Assembles `Res1ForAbstract` from proved `desc`, `r_le`, `2 ^ 18 ≤ nIO`,
`counts 0 ≤ min b.q_on b.q_total`, `counts 1 ≤ min q_off b.q_total`, and `CanonArm1PhaseOK`. -/
theorem res1ForAbstract_of_canonArm1 {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {ansW : W.Domain → ℕ} {honestIn : In → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool}
    {caps : Fin numClasses → ℕ} {wire : TransducerWireSpec G W T In Unit Bool Out}
    {R : OracleRAMTransducer} {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (hDesc : 256 * R.descBits ≤ D_red) (hR : R.r ≤ 256)
    (hnIO : 2 ^ 18 ≤ nIO)
    (hc0 : counts 0 ≤ min b.q_on b.q_total) (hc1 : counts 1 ≤ min q_off b.q_total)
    (hArm : CanonArm1PhaseOK S b w n nIO q_off counts ansW honestIn honestW ps caps wire R advOK) :
    Res1ForAbstract D_red S b w n nIO q_off counts ansW honestIn honestW ps caps wire R advOK where
  desc := hDesc
  r_le := hR
  budgetAndChain :=
    ⟨pqCanonTUnif S b nIO, pqCanonTSplit S b q_off nIO,
      pqCanonQFix S b q_off, pqCanonQFix S b q_off, pqCanonQKind S b q_off,
      pqCanonTUnif_1stage_le_ramTime S b q_off hnIO,
      pqCanonTSplit_1stage_le_ramTimeSplit S b q_off hnIO hc0 hc1,
      hArm.tStep_le, hArm.total_le, hArm.kind_le, hArm.chain_halts⟩
  honestResp := hArm.honestResp
  queryCaps := hArm.queryCaps

/-- Assembles `Res2ForAbstract` from proved `desc`, `r_le`, `2 ^ 18 ≤ nIO`,
`counts 0 ≤ min b.q_on b.q_total`, `counts 1 ≤ min q_off b.q_total`, and `CanonArm2PhaseOK`. -/
theorem res2ForAbstract_of_canonArm2 {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO q_off : ℕ} {counts : Fin 2 → ℕ}
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop}
    {q_prim : ℕ} {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {chOK : Ch → Prop}
    {advOK : OracleComp (unifSpec + G) Bool → Prop}
    (hDesc : 256 * R.descBits ≤ D_red) (hR : R.r ≤ 256)
    (hnIO : 2 ^ 18 ≤ nIO)
    (hc0 : counts 0 ≤ min b.q_on b.q_total) (hc1 : counts 1 ≤ min q_off b.q_total)
    (hArm : CanonArm2PhaseOK S b w n nIO q_off counts honestIn₁ honestIn₂ q_prim wire R chOK
      advOK) :
    Res2ForAbstract D_red S b w n nIO q_off counts honestIn₁ honestIn₂ q_prim wire R chOK
      advOK where
  desc := hDesc
  r_le := hR
  budgetAndChain :=
    ⟨pqCanonTUnif S b nIO, pqCanonTSplit S b q_off nIO,
      pqCanonQFix S b q_off, pqCanonQFix S b q_off, pqCanonQFix S b q_off, pqCanonQFix S b q_off,
      pqCanonQKind S b q_off, pqCanonQKind S b q_off,
      pqCanonTUnif_2stage_le_ramTime S b q_off hnIO,
      pqCanonTSplit_2stage_le_ramTimeSplit S b q_off hnIO hc0 hc1,
      hArm.tPre_le, hArm.tPost_le, hArm.total_le, hArm.kind_le, hArm.chain_halts⟩
  honestResp := hArm.honestResp
  queryCaps := hArm.queryCaps

/-! ## 3. Unified `KeyIndCompileSimHolesPqMF` → `CanonKeyIndKernelSimH` → `KeyIndAdvLinkSpqr` -/

/-- Direct `KernelSim2` projection from `CompiledSim2Q` (`w ≤ 192`). -/
theorem compiledSim2Q_toKernelSim2 {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : ReductionDsl.Iface ReductionDsl.pqAtomicSig T}
    {B_ws : Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec W T I}
    {f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I}
    {Ans : Computational.Proofs.WordRAM.Compile.Interface.AnsPred I}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {Cd : ReductionDsl.GameCodec ReductionDsl.pqAtomicSig G}
    {rIn ch rIn2 out : ReductionDsl.Ty ReductionDsl.pqAtomicSig}
    {Rd : ReductionDsl.TwoStageCostedReduction ReductionDsl.pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out}
    {YOK : rIn2.denote → Prop}
    {wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote}
    {E : Computational.Proofs.WordRAM.Compile.ExprCompile.ExtCode ReductionDsl.pqAtomicOps}
    {EC : Computational.Proofs.WordRAM.Compile.CompCompile.ExtCodeC ReductionDsl.pqAtomicOps
      (Computational.Proofs.WordRAM.Compile.ReSamp.reSampI I f)}
    {rc : Computational.Proofs.WordRAM.Compile.CompileRed2.RedCode2}
    {ksPre ksPost : List ℕ} {w qFuel : ℕ} (hw192 : w ≤ 192)
    {oa : OracleComp (unifSpec + G) Bool} {x : rIn.denote}
    (h : CompiledSim2Q B_ws f Ans Q Rd YOK wire E EC rc ksPre ksPost w qFuel oa x) :
    KernelSim2 B_ws f Ans Rd YOK wire
      (withKindFuels2 (compileRed2B 35 w E EC (reSampR2 f Rd) rc) ksPre ksPost) w qFuel oa x :=
  letI := (B_ws.reSamp f).domCodec
  letI := (B_ws.reSamp f).pairCodec
  kernelSim2_withKindFuels2_holes B_ws f Ans Rd YOK wire rc ksPre ksPost
    h.Inv1 h.Inv2 h.InvP h.Reach1 h.Reach2 h.ReachP oa x h.holes
    (by decide) (by omega) h.fP h.fO h.hfP h.hfO h.hpre h.hpost h.hG

/-- **Compiled 3-arm `KeyInd` simulation package over `(pqEMF w, pqECNatAuthSigDdhG / pqECNatAuthPrim)`
at `keyIndPqMFRedsOf S b hw n F` (`keyIndAnsCap = 2 ^ 17`)**: exact 3-arm `KeyInd` counterpart of
`AuthCompileSimHolesPqMF` (under `keyIndNativeSigDdhAns keyIndAnsCap` and
`keyIndNativePrimAns keyIndAnsCap`, which coincide with `nativeAnsA keyIndAnsCap` on all `KeyInd`
tags and hold vacuously on the unused `Auth` RO-root tag). -/
structure KeyIndCompileSimHolesPqMF (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : KeyIndNatFuels) (A : BoundedAdv (KeyIndAdversary S) b) where
  sig_sim : ∀ pk : Bytes, SigInHonest pk →
    CompiledSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (keyIndNativeSigDdhAns keyIndAnsCap) (AuthSigDdhDomShort 8192 8192 8192)
      (canonAuthSigDdhR tightWidths
        (pqSigDdhToAuthR (PqCanonClampIn.clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (sigWire (keyIndGame S)) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiSigNatRCG S b hw n F) F.sigKs w b.q_total A.1.run pk
  gdh_sim : ∀ U V : Bytes, GdhInHonest (U, V) →
    CompiledSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (keyIndNativeSigDdhAns keyIndAnsCap) (AuthSigDdhDomShort 8192 8192 8192)
      (canonAuthSigDdhR tightWidths
        (pqSigDdhToAuthR (PqCanonClampIn.clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
      (gdhWire (keyIndGame S)) (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15))
      (canonKiGdhNatRCG S b hw n F) F.gdhKs w b.q_total A.1.run (U, V)
  shcr_sim : ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) →
    ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
    CompiledSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (by omega))
      (keyIndNativePrimAns keyIndAnsCap) (AuthDomShort 8192 8192 8192)
      (canonAuthPrimR2 tightWidths
        (pqPrimToAuthR2 (PqCanonClampIn.clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (shcrYOK P) (shcrWire (keyIndGame S))
      (pqEMF w) (pqECNatAuthPrim w (by omega) keyIndAnsCap)
      (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost w b.q_total A.1.run (pk, sk)

/-- `KeyIndCompileSimHolesPqMF` → `CanonKeyIndKernelSimH` at `keyIndPqMFRedsOf S b hw n F`. -/
theorem keyIndCanonKernelSimH_of_pqMFHoles {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) {F : KeyIndNatFuels} {A : BoundedAdv (KeyIndAdversary S) b}
    (h : KeyIndCompileSimHolesPqMF S b hw n F A) :
    CanonKeyIndKernelSimH S b w keyIndAnsCap (by omega) (keyIndPqMFRedsOf S b hw n F) A where
  sig_kernel pk hpk := (h.sig_sim pk hpk).toKernelSim1 hw192
  gdh_kernel U V hUV := (h.gdh_sim U V hUV).toKernelSim1 hw192
  shcr_kernel pk sk hkp P hP := compiledSim2Q_toKernelSim2 hw192 (h.shcr_sim pk sk hkp P hP)

/-- **Unconditional `KeyIndAdvLinkSpqr`** from `KeyIndCompileSimHolesPqMF`. -/
theorem keyIndAdvLinkSpqr_of_pqMFHoles {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hW : MainSecurity.RAMWordWindow w) {F : KeyIndNatFuels} {A : BoundedAdv (KeyIndAdversary S) b}
    (h : KeyIndCompileSimHolesPqMF S b hW.1 n F A) :
    KeyIndAdvLinkSpqr S (pqxdhKeyInd1KeyKindCostedSims S).eval b w
      (keyIndPqMFRedsOf S b hW.1 n F) A :=
  keyIndAdvLinkSpqr_of_canonKernelSimH hW (keyIndCanonKernelSimH_of_pqMFHoles hW.1 hW.2 h)

/-! ## 4. `clampBudget` & `KeyIndCanonPhaseHyps` / `AuthCanonPhaseHyps` → `Form1` / `Abstractδ` -/

/-- Clamps `b.q_ro`, `b.q_roRoot`, and `b.q_on` at `b.q_total` so `(clampBudget b).q_on ≤ b.q_total`
(`nD < 2 ^ 30 ≪ 2 ^ 64` at `w = 64`), eliminating `b.q_on > b.q_total` register overflow while
leaving `q_total`, `keyIndKindCounts`, `stepCostBudgetRAM`, `stepCostBudgetSplitRAM`, and all
challenger query caps definitionally/propositionally unchanged. -/
@[expose] def clampBudget (b : QueryBudget) : QueryBudget :=
  ⟨min b.q_ro b.q_total, min b.q_roRoot b.q_total, b.q_total, min b.q_on b.q_total⟩

/-- Clamped `KeyInd` budget predicate (`b.q_ro ≤ b.q_total ∧ b.q_on ≤ b.q_total`), satisfied
unconditionally by `clampBudget b`. -/
@[expose] def KeyIndBudgetClamped (b : QueryBudget) : Prop :=
  b.q_ro ≤ b.q_total ∧ b.q_on ≤ b.q_total

theorem keyIndBudgetClamped_clampBudget (b : QueryBudget) :
    KeyIndBudgetClamped (clampBudget b) :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

theorem keyIndKindCounts_clampBudget (b : QueryBudget) :
    keyIndKindCounts (clampBudget b) = keyIndKindCounts b := by
  funext k; fin_cases k <;> simp [keyIndKindCounts, clampBudget]

theorem stepCostBudgetSplitRAM_clampBudget_ki (S : Setup) (b : QueryBudget) :
    stepCostBudgetSplitRAM S (clampBudget b) (clampBudget b).q_ro =
      stepCostBudgetSplitRAM S b b.q_ro := by
  simp only [stepCostBudgetSplitRAM, clampBudget, Nat.min_assoc, Nat.min_self]

theorem pqxdhRAMTimeSplit_clampBudget_ki (S : Setup) (b : QueryBudget) (nIO : ℕ) :
    pqxdhRAMTimeSplit S (clampBudget b) (clampBudget b).q_ro nIO =
      pqxdhRAMTimeSplit S b b.q_ro nIO := by
  simp only [pqxdhRAMTimeSplit, stepCostBudgetSplitRAM_clampBudget_ki]
  rfl

theorem unboundedSide_clampBudget {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedSide S b w n) :
    UnboundedSide S (clampBudget b) w n := by
  unfold UnboundedSide pqxdhRAMTimeMin at hs ⊢
  rw [show pqxdhRAMTime S (clampBudget b) (keyIndNIO n) = pqxdhRAMTime S b (keyIndNIO n) from rfl,
    pqxdhRAMTimeSplit_clampBudget_ki]
  exact hs

theorem gdhQueryBudget_clampBudget (S : Setup) (b : QueryBudget) :
    gdhQueryBudget S (clampBudget b) = gdhQueryBudget S b := by
  simp only [gdhQueryBudget, clampBudget, Nat.min_assoc, Nat.min_self]

theorem gdhPrimQueryBudget_clampBudget (S : Setup) (b : QueryBudget) :
    gdhPrimQueryBudget S (clampBudget b) = gdhPrimQueryBudget S b := by
  simp only [gdhPrimQueryBudget, clampBudget, Nat.min_assoc, Nat.min_self]

/-- Every `b`-bounded `KeyIndAdversary` is also `(clampBudget b)`-bounded. -/
def clampBoundedAdvKeyInd {S : Setup} {b : QueryBudget}
    (A : BoundedAdv (KeyIndAdversary S) b) : BoundedAdv (KeyIndAdversary S) (clampBudget b) :=
  ⟨A.1,
    isQueryBoundP_min A.1.run A.2.1
      (isQueryBoundP_mono_pred A.1.run
        (fun q hq => by cases q <;> simp [isKeyIndRoQuery, isGameQuery] at hq ⊢) A.2.2.2.2.1),
    A.2.2.1,
    A.2.2.2.1,
    A.2.2.2.2.1,
    isQueryBoundP_min A.1.run A.2.2.2.2.2
      (isQueryBoundP_mono_pred A.1.run
        (fun q hq => by cases q <;> simp [isKeyIndOnlineQuery, isGameQuery] at hq ⊢) A.2.2.2.2.1)⟩

/-- Clamps a `KeyIndReductionFamily` at `clampBudget b`. -/
@[expose] def clampKeyIndFamily {S : Setup} (RD : KeyIndReductionFamily S) :
    KeyIndReductionFamily S where
  sig b A := RD.sig (clampBudget b) (clampBoundedAdvKeyInd A)
  shcr b A := RD.shcr (clampBudget b) (clampBoundedAdvKeyInd A)
  gdh b A := RD.gdh (clampBudget b) (clampBoundedAdvKeyInd A)

theorem pqxdhKeyIndAdvantageBoundActiveδ_mono_q_on {S : Setup} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (δ epsSig epsKemShCr epsGapDh : ℝ≥0∞) :
    pqxdhKeyIndAdvantageBoundActiveδ S q₁ δ epsSig epsKemShCr epsGapDh ≤
      pqxdhKeyIndAdvantageBoundActiveδ S q₂ δ epsSig epsKemShCr epsGapDh := by
  unfold pqxdhKeyIndAdvantageBoundActiveδ pqxdhKeyIndBoundActive
    activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount activeDhCount
  have h1 : min q₁ S.N_id ≤ min q₂ S.N_id := le_min (le_trans (Nat.min_le_left _ _) hq) (Nat.min_le_right _ _)
  have h2 : min q₁ S.N_spk_tot ≤ min q₂ S.N_spk_tot := le_min (le_trans (Nat.min_le_left _ _) hq) (Nat.min_le_right _ _)
  have h3 : min q₁ S.N_opk_tot ≤ min q₂ S.N_opk_tot := le_min (le_trans (Nat.min_le_left _ _) hq) (Nat.min_le_right _ _)
  have h4 : min q₁ S.N_send_tot ≤ min q₂ S.N_send_tot := le_min (le_trans (Nat.min_le_left _ _) hq) (Nat.min_le_right _ _)
  have h5 : min q₁ S.N_send_opk_tot ≤ min q₂ S.N_send_opk_tot := le_min (le_trans (Nat.min_le_left _ _) hq) (Nat.min_le_right _ _)
  have h6 : min q₁ S.N_dh ≤ min q₂ S.N_dh := le_min (le_trans (Nat.min_le_left _ _) hq) (Nat.min_le_right _ _)
  have hd : min q₁ S.N_dh * (min q₁ S.N_dh - 1) + min q₁ S.N_send_tot * (min q₁ S.N_send_tot - 1) ≤
      min q₂ S.N_dh * (min q₂ S.N_dh - 1) + min q₂ S.N_send_tot * (min q₂ S.N_send_tot - 1) :=
    Nat.add_le_add (Nat.mul_le_mul h6 (Nat.sub_le_sub_right h6 1))
      (Nat.mul_le_mul h4 (Nat.sub_le_sub_right h4 1))
  have hs : min q₁ S.N_spk_tot * (min q₁ S.N_spk_tot - 1) ≤
      min q₂ S.N_spk_tot * (min q₂ S.N_spk_tot - 1) :=
    Nat.mul_le_mul h2 (Nat.sub_le_sub_right h2 1)
  dsimp only
  gcongr

theorem clampKeyIndFamily_securityδ {S : Setup} {RD : KeyIndReductionFamily S}
    (hB : PqxdhKeyIndReductionBoundδ S RD) :
    PqxdhKeyIndReductionBoundδ S (clampKeyIndFamily RD) := by
  intro P hP δ hδ b A
  exact (hB P hP δ hδ (clampBudget b) (clampBoundedAdvKeyInd A)).trans
    (pqxdhKeyIndAdvantageBoundActiveδ_mono_q_on (Nat.min_le_left b.q_on b.q_total) δ _ _ _)

theorem clampBudget_idem (b : QueryBudget) :
    clampBudget (clampBudget b) = clampBudget b := by
  simp only [clampBudget, Nat.min_assoc, Nat.min_self]

theorem keyIndAdvOK_clampBudget {S : Setup} {b : QueryBudget}
    {oa : OracleComp (unifSpec + _root_.SignalPqxdh.keyIndSpec S) Bool}
    (h : UnboundedAssembly.KeyIndAdvOK S b oa) :
    UnboundedAssembly.KeyIndAdvOK S (clampBudget b) oa :=
  (clampBoundedAdvKeyInd (S := S) (b := b) ⟨⟨oa⟩, h⟩).2

theorem keyIndAdvOK_of_clampBudget {S : Setup} {b : QueryBudget}
    {oa : OracleComp (unifSpec + _root_.SignalPqxdh.keyIndSpec S) Bool}
    (h : UnboundedAssembly.KeyIndAdvOK S (clampBudget b) oa) :
    UnboundedAssembly.KeyIndAdvOK S b oa :=
  ⟨h.1.mono (Nat.min_le_left _ _),
    h.2.1,
    h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.mono (Nat.min_le_left _ _)⟩

theorem res1ForAbstract_unclamp_ki {ι ιW ιT In Out : Type} {G : OracleSpec ι}
    {W : OracleSpec ιW} {T : OracleSpec ιT}
    [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO : ℕ}
    {ansW : W.Domain → ℕ} {honestIn : In → Prop}
    {honestW : (q : W.Domain) → W.Range q → Prop}
    {numClasses : ℕ} {ps : Fin numClasses → W.Domain → Bool}
    {caps : Fin numClasses → ℕ} {wire : TransducerWireSpec G W T In Unit Bool Out}
    {R : OracleRAMTransducer}
    {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res1ForAbstract D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (keyIndKindCounts (clampBudget b)) ansW honestIn honestW ps caps wire R
      (advOK (clampBudget b))) :
    Res1ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) ansW honestIn honestW ps caps
      wire R (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, h1, h2, h3, h4⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qF, qK, hU, hSp, h1, h2, h3, h4⟩, hHR,
    fun x hHx hx oa hB hOK => hQC x hHx hx oa hB (hAdv oa hOK)⟩

theorem res2ForAbstract_unclamp_ki {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    {D_red : ℕ} {S : Setup} {b : QueryBudget} {w n nIO : ℕ}
    {honestIn₁ : In₁ → Prop} {honestIn₂ : Ch → In₂ → Prop}
    {q_prim : ℕ} {wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out}
    {R : TwoStageRAMTransducer} {chOK : Ch → Prop}
    {advOK : QueryBudget → OracleComp (unifSpec + G) Bool → Prop}
    (hAdv : ∀ oa, advOK b oa → advOK (clampBudget b) oa)
    (h : Res2ForAbstract D_red S (clampBudget b) w n nIO (clampBudget b).q_ro
      (keyIndKindCounts (clampBudget b)) honestIn₁ honestIn₂ q_prim wire R chOK
      (advOK (clampBudget b))) :
    Res2ForAbstract D_red S b w n nIO b.q_ro (keyIndKindCounts b) honestIn₁ honestIn₂ q_prim wire R
      chOK (advOK b) := by
  rw [keyIndKindCounts_clampBudget] at h
  obtain ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, h1, h2, h3, h4, h5⟩, hHR, hQC⟩ := h
  rw [pqxdhRAMTimeSplit_clampBudget_ki] at hSp
  exact ⟨hD, hR, ⟨Tu, Ts, qI, qCD, qRes, qF, qPre, qPost, hU, hSp, h1, h2, h3, h4, h5⟩, hHR,
    fun x₁ x₂ hx₁ hx₂ oa hB hOK => hQC x₁ x₂ hx₁ hx₂ oa hB (hAdv oa hOK)⟩

/-- **Named `w = 64`-satisfiable `KeyInd` phase-execution & kernel-simulation package** over the
canonical unified hoisted macro-free reduction family `keyIndPqMFReds S fuels` (`pqEMF w`, `Bm = 35`,
`RAMMacros.none`), under `KeyIndBudgetClamped b` (`b.q_ro ≤ b.q_total ∧ b.q_on ≤ b.q_total`,
discharged automatically for arbitrary `b` via `clampBudget b`): -/
structure KeyIndCanonPhaseHyps (S : Setup) where
  fuels : QueryBudget → ℕ → ℕ → KeyIndNatFuels
  sig_phase : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    CanonArm1PhaseOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S)) (keyIndPqMFRedsOf S b hs.1.1 n (fuels b w n)).sig
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  gdh_phase : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    CanonArm1PhaseOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S)) (keyIndPqMFRedsOf S b hs.1.1 n (fuels b w n)).gdh
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  shcr_phase : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    CanonArm2PhaseOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S))
      (keyIndPqMFRedsOf S b hs.1.1 n (fuels b w n)).shcr (fun _ => True)
      (UnboundedAssembly.KeyIndAdvOK S (clampBudget b))
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
    AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimH S b w keyIndAnsCap (by have := hs.1.1; omega)
      (keyIndPqMFRedsOf S b hs.1.1 n (fuels b w n)) A

/-- **Named `w = 64`-satisfiable `Auth` phase-execution & kernel-simulation package** over the
canonical unified hoisted macro-free reduction family `authPqMFReds S fuels` (`pqAuthEMF w`,
`Bm = 35`, `RAMMacros.none`, `authAnsCap = 2 ^ 23`, `(B_msg, B_pt, B_ct) = (2 ^ 17, 2 ^ 17, 2 ^ 17)`):
uses `AuthCanonKernelSim` directly (avoiding `CompiledSim1` / `dsStep`), with optional constructor
`AuthCanonPhaseHyps.ofCompileSimHoles`. -/
structure AuthCanonPhaseHyps (S : Setup) where
  fuels : QueryBudget → ℕ → ℕ → AuthNatFuels
  sig_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (authGame S)) (authPqMFRedsOf S b hs.1.1 n (fuels b w n)).sig
      (UnboundedAssembly.AuthAdvOK S b)
  gdh_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S)) (authPqMFRedsOf S b hs.1.1 n (fuels b w n)).gdh
      (UnboundedAssembly.AuthAdvOK S b)
  shcr_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm2PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (authGame S))
      (authPqMFRedsOf S b hs.1.1 n (fuels b w n)).shcr (fun _ => True)
      (UnboundedAssembly.AuthAdvOK S b)
  ck_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqPrimAnsBudget
      CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
      (ckWire (authGame S)) (authPqMFRedsOf S b hs.1.1 n (fuels b w n)).ck
      (UnboundedAssembly.AuthAdvOK S b)
  mk_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest MkAnsHonest mkChalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      (mkWire (authGame S)) (authPqMFRedsOf S b hs.1.1 n (fuels b w n)).msgk
      (UnboundedAssembly.AuthAdvOK S b)
  cpa_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm2PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) UnitInHonest
      CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S))
      (authPqMFRedsOf S b hs.1.1 n (fuels b w n)).cpa (cpaChOK n)
      (UnboundedAssembly.AuthAdvOK S b)
  int_phase : ∀ b w n (hs : UnboundedAuthSide S b w n),
    CanonArm1PhaseOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest IntAnsHonest intChalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      (intWire (authGame S)) (authPqMFRedsOf S b hs.1.1 n (fuels b w n)).int
      (UnboundedAssembly.AuthAdvOK S b)
  kernel_sim : ∀ b w n (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b),
    AllGameQueriesFit n A.1.run →
    AuthCanonKernelSimG S b w n authAnsCap (2 ^ 17) (2 ^ 17) (2 ^ 17) (by have := hs.1.1; omega)
      (authPqMFRedsOf S b hs.1.1 n (fuels b w n)) A

/-- **Tight `2 ^ 35` `KeyIndUnboundedRAMHyps` instantiation** on `clampBudget b` via
`clampKeyIndFamily (pqxdhKeyInd1KeyKindCostedSims S).eval`. -/
def keyIndUnboundedRAMHyps_35_of_canonPhaseHyps {S : Setup} (H : KeyIndCanonPhaseHyps S) :
    KeyIndUnboundedRAMHyps (2 ^ 35) S
      (clampKeyIndFamily (pqxdhKeyInd1KeyKindCostedSims S).eval)
      (UnboundedAssembly.KeyIndAdvOK S) where
  reds b w n := keyIndPqMFReds S H.fuels (clampBudget b) w n
  sigRes b w n hs := by
    have hs' := unboundedSide_clampBudget hs
    have hb := keyIndBudgetClamped_clampBudget b
    rw [keyIndPqMFReds_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    refine res1ForAbstract_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) ?_
    have hArm := H.sig_phase (clampBudget b) w n hs' hb
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b, clampBudget_idem b] at hArm
    exact res1ForAbstract_of_canonArm1
      (keyIndPqMFRedsOf_sig_desc_le_35 hs' (H.fuels (clampBudget b) w n)).2
      (keyIndPqMFRedsOf_r_le S (clampBudget b) hs'.1.1 n (H.fuels (clampBudget b) w n)).1
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  gdhRes b w n hs := by
    have hs' := unboundedSide_clampBudget hs
    have hb := keyIndBudgetClamped_clampBudget b
    rw [keyIndPqMFReds_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    refine res1ForAbstract_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) ?_
    have hArm := H.gdh_phase (clampBudget b) w n hs' hb
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b, clampBudget_idem b] at hArm
    exact res1ForAbstract_of_canonArm1
      (keyIndPqMFRedsOf_gdh_desc_le_35 hs' (H.fuels (clampBudget b) w n)).2
      (keyIndPqMFRedsOf_r_le S (clampBudget b) hs'.1.1 n (H.fuels (clampBudget b) w n)).2.2
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  shcrRes b w n hs := by
    have hs' := unboundedSide_clampBudget hs
    have hb := keyIndBudgetClamped_clampBudget b
    rw [keyIndPqMFReds_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    refine res2ForAbstract_unclamp_ki (fun _ h => keyIndAdvOK_clampBudget h) ?_
    have hArm := H.shcr_phase (clampBudget b) w n hs' hb
    rw [clampBudget_idem b] at hArm
    exact res2ForAbstract_of_canonArm2
      (keyIndPqMFRedsOf_shcr_desc_le_35 hs' (H.fuels (clampBudget b) w n)).2
      (keyIndPqMFRedsOf_r_le S (clampBudget b) hs'.1.1 n (H.fuels (clampBudget b) w n)).2.1
      (two_pow_18_le_keyIndNIO n) le_rfl le_rfl hArm
  link b w n hs A hFit P hP hSpqr := by
    have hs' := unboundedSide_clampBudget hs
    have hb := keyIndBudgetClamped_clampBudget b
    rw [keyIndPqMFReds_of_ge64 S H.fuels (clampBudget b) hs'.1.1 n]
    have hL := keyIndAdvLinkSpqr_of_canonKernelSimH hs'.1
      (H.kernel_sim (clampBudget b) w n hs' hb (clampBoundedAdvKeyInd A) hFit) P hP hSpqr
    dsimp only [KeyIndAdvLinkSpqr, KeyIndReds.sigAdv, KeyIndReds.gdhAdv, KeyIndReds.shcrAdv] at hL ⊢
    rw [gdhQueryBudget_clampBudget S b, gdhPrimQueryBudget_clampBudget S b] at hL
    exact hL

/-- **Tight `2 ^ 38` `Auth1KeyUnboundedRAMHyps` instantiation** on `authPqMFReds S H.fuels`. -/
def authUnboundedRAMHyps_38_of_canonPhaseHyps {S : Setup} (H : AuthCanonPhaseHyps S) :
    Auth1KeyUnboundedRAMHyps (2 ^ 38) S (auth1KeyKindDslFamily S).R.eval
      (UnboundedAssembly.AuthAdvOK S) where
  reds := authPqMFReds S H.fuels
  sigRes b w n hs := by
    rw [authPqMFReds_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsOf_sig_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.sig_phase b w n hs)
  gdhRes b w n hs := by
    rw [authPqMFReds_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsOf_gdh_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.gdh_phase b w n hs)
  shcrRes b w n hs := by
    rw [authPqMFReds_of_ge64 S H.fuels b hs.1.1 n]
    exact res2ForAbstract_of_canonArm2
      (authPqMFRedsOf_shcr_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.shcr_phase b w n hs)
  ckRes b w n hs := by
    rw [authPqMFReds_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsOf_ck_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.ck_phase b w n hs)
  mkRes b w n hs := by
    rw [authPqMFReds_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsOf_msgk_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.2.2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.mk_phase b w n hs)
  cpaRes b w n hs := by
    rw [authPqMFReds_of_ge64 S H.fuels b hs.1.1 n]
    exact res2ForAbstract_of_canonArm2
      (authPqMFRedsOf_cpa_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.2.2.2.1
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.cpa_phase b w n hs)
  intRes b w n hs := by
    rw [authPqMFReds_of_ge64 S H.fuels b hs.1.1 n]
    exact res1ForAbstract_of_canonArm1
      (authPqMFRedsOf_int_desc_le_38 hs (H.fuels b w n)).2
      (authPqMFRedsOf_r_le S b hs.1.1 n (H.fuels b w n)).2.2.2.2.2.2
      (two_pow_18_le_authNIO n) le_rfl le_rfl (H.int_phase b w n hs)
  link b w n hs A hFit := by
    rw [authPqMFReds_of_ge64 S H.fuels b hs.1.1 n]
    exact authAdvLinkSpqr_of_canonKernelSim hs.1 hFit (H.kernel_sim b w n hs A hFit)

/-- Tight `2 ^ 35` `Form1KeyIndForAbstract` from `KeyIndCanonPhaseHyps` (also usable at any
`D_red ≥ 2 ^ 35` via `form1KeyIndForAbstract_mono_desc`). -/
theorem form1KeyIndForAbstract_35_of_canonPhaseHyps {S : Setup} (H : KeyIndCanonPhaseHyps S) :
    Form1KeyIndForAbstract (2 ^ 35) S :=
  pqxdhKeyIndForAbstract_of_hyps (keyIndUnboundedRAMHyps_35_of_canonPhaseHyps H)
    (clampKeyIndFamily_securityδ (pqxdhKeyInd1KeyKindCostedSims_securityδ S))

/-- Tight `2 ^ 38` `Form1Auth1KeyForAbstract` from `AuthCanonPhaseHyps`. -/
theorem form1Auth1KeyForAbstract_38_of_canonPhaseHyps {S : Setup} (H : AuthCanonPhaseHyps S) :
    Form1Auth1KeyForAbstract (2 ^ 38) S :=
  pqxdhAuth1KeyForAbstract_of_kindHyps (2 ^ 38) S (authUnboundedRAMHyps_38_of_canonPhaseHyps H)

/-- **Abstract Word-RAM Lemma 1a (`KeyInd`) at `D_red = 2 ^ 35`.** -/
theorem pqxdhKeyIndAbstractδAt_35_of_canonPhaseHyps {S : Setup}
    (HK : KeyIndCanonPhaseHyps S) (HTL : KeyIndTransducerLinks S (2 ^ 35)) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_of_form1 (by decide) (form1KeyIndForAbstract_35_of_canonPhaseHyps HK) HTL

/-- Legacy Abstract Word-RAM Lemma 1a (`KeyInd`) at `2 ^ 35`. -/
theorem pqxdhKeyIndAbstractδ_of_canonPhaseHyps {S : Setup}
    (HK : KeyIndCanonPhaseHyps S) (HTL : KeyIndTransducerLinks S (2 ^ 35)) :
    PqxdhKeyIndAbstractδAt (2 ^ 35) S :=
  pqxdhKeyIndAbstractδAt_35_of_canonPhaseHyps HK HTL

/-- **Abstract Word-RAM Lemma 1b (`Auth`) at `D_red = 2 ^ 38`.** -/
theorem pqxdhAuth1KeyAbstractδAt_38_of_canonPhaseHyps {S : Setup}
    (HA : AuthCanonPhaseHyps S) (HTL : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδAt_of_kindHyps (by decide) (authUnboundedRAMHyps_38_of_canonPhaseHyps HA)
    HTL

/-- Legacy Abstract Word-RAM Lemma 1b (`Auth`) at `2 ^ 38`. -/
theorem pqxdhAuth1KeyAbstractδ_of_canonPhaseHyps {S : Setup}
    (HA : AuthCanonPhaseHyps S) (HTL : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAuth1KeyAbstractδAt (2 ^ 38) S :=
  pqxdhAuth1KeyAbstractδ_of_kindHyps_38 (authUnboundedRAMHyps_38_of_canonPhaseHyps HA) HTL

/-- **Combined Abstract Word-RAM Lemma 1 at `(2 ^ 35, 2 ^ 38)`.** -/
theorem pqxdhAbstractδAt_35_38_of_canonPhaseHyps {S : Setup}
    (HK : KeyIndCanonPhaseHyps S) (HTLKi : KeyIndTransducerLinks S (2 ^ 35))
    (HA : AuthCanonPhaseHyps S) (HTLAu : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_of_form1 (by decide) (by decide)
    (form1KeyIndForAbstract_35_of_canonPhaseHyps HK) HTLKi
    (form1Auth1KeyForAbstract_38_of_canonPhaseHyps HA) HTLAu

/-- Legacy combined Abstract Word-RAM Lemma 1 at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhAbstractδ_of_canonPhaseHyps {S : Setup}
    (HK : KeyIndCanonPhaseHyps S) (HTLKi : KeyIndTransducerLinks S (2 ^ 35))
    (HA : AuthCanonPhaseHyps S) (HTLAu : AuthTransducerLinks S (2 ^ 38)) :
    PqxdhAbstractδAt (2 ^ 35) (2 ^ 38) S :=
  pqxdhAbstractδAt_35_38_of_canonPhaseHyps HK HTLKi HA HTLAu

/-- **Top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at `(2 ^ 35, 2 ^ 38)`**. -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHyps
    (HK : ∀ S : Setup, KeyIndCanonPhaseHyps S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonPhaseHyps S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_of_form1 (by decide) (by decide)
    (fun S => form1KeyIndForAbstract_35_of_canonPhaseHyps (HK S)) HTLKi
    (fun S => form1Auth1KeyForAbstract_38_of_canonPhaseHyps (HA S)) HTLAu

/-- Legacy top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHyps
    (HK : ∀ S : Setup, KeyIndCanonPhaseHyps S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonPhaseHyps S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHyps HK HTLKi HA HTLAu

/-! ## 5. Concrete Satisfiability Witnesses at `w = 64` and at `w = 192, n = 2 ^ 130` -/

/-- Regime A (`w = 64`) concrete satisfiability witness: verifies `RAMWordWindow 64`,
`KeyIndBudgetClamped (clampBudget b)` even when `b.q_on = 2 ^ 100 > b.q_total = 3001`,
`pqCanonQKind` dominating `12,000`-query RO loops (`3000` offline queries), `authAnsCap = 2 ^ 23`
covering `(B_msg, B_pt, B_ct) = (2 ^ 17, 2 ^ 17, 2 ^ 17)`, and both uniform/split relocation
inequalities at `w = 64`. -/
example :
    let S : Setup := ⟨3000, 10, 10, 10, 10, 10⟩
    let b : QueryBudget := ⟨3000, 0, 3001, 2 ^ 100⟩
    RAMWordWindow 64 ∧
      SetupFits32 S ∧
      KeyIndBudgetClamped (clampBudget b) ∧
      SigInHonest ([] : Bytes) ∧
      UnboundedAssembly.KeyIndAdvOK S (clampBudget b) (pure false) ∧
      UnboundedAssembly.AuthAdvOK S b (pure false) ∧
      (clampBudget b).q_on = 3001 ∧
      12000 ≤ pqCanonQKind S b b.q_ro 0 ∧
      9 * ((2 ^ 17 + 8192) + 2 ^ 17) + 296 ≤ authAnsCap ∧
      2 * pqCanonTUnif S b (keyIndNIO (2 ^ 19)) +
        16 * (pqCanonQFix S b b.q_ro +
          b.q_total * max (pqCanonQKind S b b.q_ro 0) (pqCanonQKind S b b.q_ro 1) +
          pqCanonQFix S b b.q_ro) + 64 ≤
        pqxdhRAMTime S b (keyIndNIO (2 ^ 19)) ∧
      2 * pqCanonTSplit S b b.q_ro (keyIndNIO (2 ^ 19)) +
        16 * (pqCanonQFix S b b.q_ro +
          keyIndKindCounts b 0 * pqCanonQKind S b b.q_ro 0 +
          keyIndKindCounts b 1 * pqCanonQKind S b b.q_ro 1 +
          pqCanonQFix S b b.q_ro) + 64 ≤
        pqxdhRAMTimeSplit S b b.q_ro (keyIndNIO (2 ^ 19)) := by
  refine ⟨⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
    keyIndBudgetClamped_clampBudget _,
    Nat.zero_le 32,
    ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _,
      isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩,
    ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _,
      isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩,
    by decide, by decide, by decide,
    pqCanonTUnif_1stage_le_ramTime _ _ _ (two_pow_18_le_keyIndNIO _),
    pqCanonTSplit_1stage_le_ramTimeSplit _ _ _ (two_pow_18_le_keyIndNIO _) le_rfl le_rfl⟩

/-- Regime B (`w = 192, n = 2 ^ 130` for the `(S, b, nIO)`-parametric envelopes, and `n = 2 ^ 20 =
ramWireMax` for `UnboundedSide`) concrete satisfiability witness. -/
example :
    let S : Setup := ⟨2 ^ 32, 2 ^ 32, 2 ^ 32, 2 ^ 32, 2 ^ 32, 2 ^ 32⟩
    let b : QueryBudget := ⟨2 ^ 40, 2 ^ 40, 2 ^ 41, 2 ^ 100⟩
    RAMWordWindow 192 ∧
      SetupFits32 S ∧
      KeyIndBudgetClamped (clampBudget b) ∧
      SigInHonest ([] : Bytes) ∧
      UnboundedAssembly.KeyIndAdvOK S (clampBudget b) (pure false) ∧
      UnboundedAssembly.AuthAdvOK S b (pure false) ∧
      (clampBudget b).q_on = 2 ^ 41 ∧
      2 * pqCanonTUnif S b (authNIO (2 ^ 130)) +
        16 * (pqCanonQFix S b (b.q_ro + b.q_roRoot) +
          b.q_total * max (pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
            (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) +
          pqCanonQFix S b (b.q_ro + b.q_roRoot) + pqCanonQFix S b (b.q_ro + b.q_roRoot) +
          b.q_total * max (pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
            (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) +
          pqCanonQFix S b (b.q_ro + b.q_roRoot)) + 64 ≤
        pqxdhRAMTime S b (authNIO (2 ^ 130)) ∧
      2 * pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO (2 ^ 130)) +
        16 * (pqCanonQFix S b (b.q_ro + b.q_roRoot) +
          authKindCounts b 0 * max (pqCanonQKind S b (b.q_ro + b.q_roRoot) 0)
            (pqCanonQKind S b (b.q_ro + b.q_roRoot) 0) +
          authKindCounts b 1 * max (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
            (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) +
          pqCanonQFix S b (b.q_ro + b.q_roRoot) + pqCanonQFix S b (b.q_ro + b.q_roRoot) +
          pqCanonQFix S b (b.q_ro + b.q_roRoot)) + 64 ≤
        pqxdhRAMTimeSplit S b (b.q_ro + b.q_roRoot) (authNIO (2 ^ 130)) := by
  refine ⟨⟨by decide, by decide⟩,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    keyIndBudgetClamped_clampBudget _,
    Nat.zero_le 32,
    ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _,
      isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩,
    ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _,
      isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩,
    by decide,
    pqCanonTUnif_2stage_le_ramTime _ _ _ (two_pow_18_le_authNIO _),
    pqCanonTSplit_2stage_le_ramTimeSplit _ _ _ (two_pow_18_le_authNIO _) le_rfl le_rfl⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
