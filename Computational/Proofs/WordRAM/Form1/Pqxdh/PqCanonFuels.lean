/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.QueriesInTac
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH
import Computational.Proofs.WordRAM.Form1.KindBudgetRAM
import Computational.Proofs.WordRAM.Form1.TwoStageFuelsQ0
import Computational.Proofs.WordRAM.Form1.GdhHOnlineArms
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen

/-!
# Canonical Macro-Free PQXDH Transducer Fuels & Static Budget Closers (`PqCanonFuels`, L5)

Untrusted, proofs only (`Computational/Proofs/`). Defines `w = 64`-satisfiable per-phase and
per-kind native fuel witnesses (`canonKeyIndNatFuels` and `canonAuthNatFuels`) for the unified
canonical hoisted macro-free PQXDH reduction families (`keyIndPqMFReds` at `D_red = 2 ^ 35` and
`authPqMFReds` at `D_red = 2 ^ 38`, where `2 ≤ τ` / `C ≥ 91` is bypassed via the tight `PqMFTight*`
closers) and discharges all **33 static transducer fuel obligations** across all 10 PQXDH arms:

1. **Exact `stepCostBudgetRAM` & `stepCostBudgetSplitRAM` decompositions (§1):**
   Isolates the simultaneous `587,776 * (M_on * (M_on + 1)) + 587,776 + 40,960 * M_off` lower bound
   inside `stepCostBudgetSplitRAM S b q_off`, providing `≥ 11.75B * (counts 0 + 1)` online extra
   fuel, `≥ 11.75B` fixed-phase extra fuel, and `≥ 819.2M` per-offline-RO-query extra fuel (`> 4×`
   above 4 DDH queries in `sig`/`gdh` `.roQuery` under `auSigDdhCapG`) inside `20,000 * c_split`.
2. **Tight multiplicative `canon*C` / `canon*R` / `canon*R2` cost & `costAtS` bounds (§2):**
   Proves `(widenPBE k M e).cost ≤ e.cost + M.val + 1` and multiplicative preservation
   `(mapQueryComp fQ c).cost ≤ K * c.cost` and `costAtS (mapQueryComp fQ c) ρ ≤ K * costAtS c ρ`,
    giving `K = 55` across all 3 `KeyInd` arms (`35 * 55 = 1,925`) and `K = 310` across all 7 `Auth`
   arms (`35 * 310 = 10,850`, using `hmH_exact` `m.val = 24839` on `prfHmac1KeyKindProgH`).
3. **All 10 uniform `totalCost` & `b.q_total = 0`-safe handler-cost bounds (§3):**
   Proves uniform `totalCost` AND `handle.cost` / `max handlePre.cost handlePost.cost` bounds valid
   for **every** `b : QueryBudget` (including `b.q_total = 0`).
4. **All 33 static fuel obligations (`tStep_le`, `tPre_le`, `tPost_le`, `total_le`, `kind_le`) &
   reduced `CanonArm{1,2}ExecOK` / `KeyIndCanonExecHyps` / `AuthCanonExecHyps` (§4–§5):**
   Discharges all 23 uniform/per-stage fuel inequalities unconditionally and all 10 per-kind
   `RAMKindBudget` / `RAMKindBudget2` inequalities from `(cFix, cOn, cOff)` split-cost certificates,
   leaving only `chain_halts`, `honestResp`, `queryCaps`, and `sim_holes`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits OracleRAMTransducer RAMKindBudget
  RAMKindBudget2 RAMMacros RAMTwoStageTotalTime RAMWordWindow TransducerWireSpec
  TwoStageRAMTransducer TwoStageWireSpec wordsFor)
open _root_.MainSecurity.RAMBound (ramKindIO)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ops PTag PB
  Sig TwoStageCostedReduction Ty bits pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface
  pqSigAndDdhIface)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes KeyIndAdversary Primitives QueryBudget
  Setup authMaxAdLen authMaxMsgLen authMaxWireLen gdhPrimQueryBudget gdhQueryBudget primQueryBudget
  primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag authCodec hmacPrfOracle msgKeyPrfOracle
  pqAuthChalIface pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface pqPrfMkIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts keyIndKindCounts
  stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin ckWire cpaWire gdhWire intWire
  keyIndGame mkWire ramWireMin shcrWire sigWire)
open _root_.SignalPqxdh.Security.Abstract (PqxdhAbstractδ PqxdhAbstractδAt PqxdhAuth1KeyAbstractδ
  PqxdhAuth1KeyAbstractδAt PqxdhCorrectAndSecureAbstractδ PqxdhCorrectAndSecureAbstractδAt
  PqxdhKeyIndAbstractδ PqxdhKeyIndAbstractδAt authAdviceBudget keyIndAdviceBudget)
open Computational.Proofs.ReductionDsl.CostAlg.RedHonest (handlePost_cost_le_totalCost
  handlePre_cost_le_totalCost)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (gdh1KeyActiveKindStateTy gdhKindRoArm sig1KeyActiveKindStTy sigKindRoArm)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH gdh1KeyKindHandleCH shcr1KeyKindHandlePostCH
   shcr1KeyKindHandlePreCH shcrKeyInd1KeyKindAtomicProgH sig1KeyKindHandleCH
   sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
  (dispatchKeyIndQ_cost_le sigKindRoArm_cost_le sigOnlineArmBudget sigOnlineArms_all_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsH
  (sigGenSpkArmH_cost_le sigSessArmsH_cost_le)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhBoundsArms
  (gdhKindRoArm_cost_le gdhOnlineArmBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (keyIndCoreFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK
  (keyIndKFuelsOfBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH hmRecvKC hmSendKC prfCk1KeyKindProgH prfCkKindHandleC prfHmac1KeyKindProgH
   prfHmacKindHandleC prfMkKindHandleC prfMsgKeys1KeyKindProgH shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (ofBudget_K_on_le ofBudget_bits_K_cap_le prfCkKindHandleC_cost_le prfHmacKindHandleC_cost_le
   prfMkKindHandleC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHCost
  (a1g2KindHandleH_cost_le a1s2KindHandleH_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowFstC_cost)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB compileRedB_tFin
  compileRedB_tInit compileRedB_tStep)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B compileRed2B_tCD
  compileRed2B_tFin compileRed2B_tInit compileRed2B_tPost compileRed2B_tPre compileRed2B_tRes
  compileRed2B_time_cap_le phaseOverhead)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Phase (regLen)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (canonKiShcrHNatRC2)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrfH (hmOnlineArm)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC pureEval?_reSampC_apply
  reSampC reSampR reSampR2 totalCost_reSampR2)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.Layout (Lay)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (natCdPC natFin2PC natFinishPC natHandlePC
  natInitPC natPrePC natRC natRC2 natResPC)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.GdhHOnlineArms (gdhOnlineArmsH_all_cost_le)
open Computational.Proofs.WordRAM.Form1.KindBudgetRAM (ramKindIO_le)
open Computational.Proofs.WordRAM.Form1.KindFuel (ramKindBudget2_two ramKindBudget2_withKindFuels2
  ramKindBudget_two withKindFuels withKindFuels2 withKindFuels_tFin withKindFuels_tInit
  withKindFuels_tStep)
open Computational.Proofs.WordRAM.Form1.PqTagCap2KeyIndSide (shcrKH_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.PqTagCapAuth (a1g2H_totalCost_le_RAM a1s2H_totalCost_le_RAM
  ckH_totalCost_le_RAM hmH_totalCost_le_RAM mkH_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.PqTagCapAuth2Cost (cpaH_totalCost_le_RAM
  shcrH_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (gdhH_totalCost_le_RAM sigH_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.TwoStageFuelsQ0 (handleCost_le_of_totalCost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded CkInHonest
  CpaIn₂Honest GdhInHonest IntAnsHonest MkAnsHonest PrimAnsHonest RAMHandleChainHaltsByKind
  RAMHandleChainHonestResp RAMStage1ChainHaltsByKind RAMStage1ChainHonestResp ShcrIn₁Honest
  ShcrIn₂Honest SigDdhAnsHonest SigInHonest UnboundedAuthSide UnboundedSide UnitInHonest authNIO
  cpaChOK gdhChalPreds intChalPreds keyIndNIO liftChalPred mkChalPreds pqChalAnsBudget
  pqPrimAnsBudget primChalPreds sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge (AuthTransducerLinks
  KeyIndTransducerLinks)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC pqPrimToAuthC_cost
  pqPrimToAuthR2 pqPrimToAuthR2_totalCost pqSigDdhQueryToAuth pqSigDdhToAuthC pqSigDdhToAuthC_cost
  pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange AuthSigDdhTagInRange
  CanonWidths PBT PrfMkTagInRange canonAuthPTagQuery canonAuthPrimC canonAuthPrimR canonAuthPrimR2
  canonAuthSigDdhC canonAuthSigDdhQuery canonAuthSigDdhR canonPrfHmacC canonPrfHmacQuery
  canonPrfHmacR canonPrfMkC canonPrfMkQuery canonPrfMkR canonSaltE castPB castPB_cost fit32VarE
  k_add_pnatSub mapQueryComp mapQueryRed mapQueryRed2 pnatSub tightWidths widenAeadDom widenDmkDom
  widenPBE widenSigDom widenSpqrRecvDom zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (PrfMkTagMax TightPrfMkTag
  a1g2H_inRange a1s2H_inRange ckH_inRange cpaH_inRange gdhKH_toAuth_inRange mkH_tight
  shcrAH_inRange shcrKH_toAuth_inRange sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim
  pqECNatPrfHmac pqECNatPrfMk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuCkR
  canonAuCpaR2 canonAuGdhR canonAuHmR canonAuMkR canonAuShcrR2 canonAuSigR canonKiGdhR canonKiSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG
  auPrfHmacCapG auPrfMkCapG pqECNatAuthPrimG pqECNatAuthPrimG_pow8_queryX_le
  pqECNatAuthSigDdhCapG pqECNatAuthSigDdhCapG_pow8_queryX_le pqECNatAuthSigDdhG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthCanonKernelSimG AuthCompileSimHolesPqMF AuthNatFuels CanonKeyIndKernelSimH KeyIndNatFuels authAnsCap authPqMFRedsOf canonAuCkNatRC canonAuCpaNatRC2 canonAuGdhNatRCG canonAuHmNatRC canonAuMkNatRC canonAuShcrNatRC2 canonAuSigNatRCG canonKiGdhNatRCG canonKiShcrHNatRC2Of canonKiSigNatRCG keyIndAnsCap keyIndPqMFRedsOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (AuthCanonPhaseHyps CanonArm1PhaseOK
  CanonArm2PhaseOK KeyIndBudgetClamped KeyIndCanonPhaseHyps authPqMFReds authPqMFReds_of_ge64
  keyIndPqMFReds keyIndPqMFReds_of_ge64 pqCanonQFix pqCanonQKind pqCanonTSplit pqCanonTUnif
  pqxdhAbstractδAt_35_38_of_canonPhaseHyps pqxdhAbstractδ_of_canonPhaseHyps
  pqxdhAuth1KeyAbstractδAt_38_of_canonPhaseHyps pqxdhAuth1KeyAbstractδ_of_canonPhaseHyps
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHyps
  pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHyps pqxdhKeyIndAbstractδAt_35_of_canonPhaseHyps
  pqxdhKeyIndAbstractδ_of_canonPhaseHyps)

/-! ## 1. Exact `stepCostBudgetRAM` & `stepCostBudgetSplitRAM` Decompositions -/

/-- Quadratic lower bound `587776 * (b.q_total + 1) * (b.q_total + 1) ≤ stepCostBudgetRAM S b`. -/
theorem stepCostBudgetRAM_quad_lb (S : Setup) (b : QueryBudget) :
    587776 * (b.q_total + 1) * (b.q_total + 1) ≤ stepCostBudgetRAM S b := by
  unfold stepCostBudgetRAM
  dsimp only
  have hL : 587776 ≤ 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32) := by decide
  have hm : 587776 * ((b.q_total + 1) * (b.q_total + 1)) ≤
      (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * ((b.q_total + 1) * (b.q_total + 1)) :=
    Nat.mul_le_mul_right _ hL
  have e1 : 587776 * (b.q_total + 1) * (b.q_total + 1) =
      587776 * ((b.q_total + 1) * (b.q_total + 1)) := by ring
  have e2 : (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (b.q_total + 1) * (b.q_total + 1) =
      (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * ((b.q_total + 1) * (b.q_total + 1)) := by ring
  rw [e1, e2]
  omega

/-- Simultaneous `587776 * (q * (q + 1)) + 587776` lower bound on `stepCostBudgetRAM S b`. -/
theorem stepCostBudgetRAM_decomp (S : Setup) (b : QueryBudget) :
    587776 * (b.q_total * (b.q_total + 1)) + 587776 ≤ stepCostBudgetRAM S b := by
  refine le_trans ?_ (stepCostBudgetRAM_quad_lb S b)
  have e : 587776 * (b.q_total + 1) * (b.q_total + 1) =
      (587776 * (b.q_total * (b.q_total + 1)) + 587776) + 587776 * b.q_total := by ring
  rw [e]
  exact Nat.le_add_right _ _

/-- Full simultaneous quadratic + linear + constant lower bound on `stepCostBudgetRAM S b`:
`587776 * (q * (q + 1)) + 587776 * q + 587776 = 587776 * (q + 1) ^ 2 ≤ stepCostBudgetRAM S b`. -/
theorem stepCostBudgetRAM_decomp_full (S : Setup) (b : QueryBudget) :
    587776 * (b.q_total * (b.q_total + 1)) + 587776 * b.q_total + 587776 ≤
      stepCostBudgetRAM S b := by
  refine le_trans ?_ (stepCostBudgetRAM_quad_lb S b)
  have e : 587776 * (b.q_total + 1) * (b.q_total + 1) =
      587776 * (b.q_total * (b.q_total + 1)) + 587776 * b.q_total + 587776 := by ring
  rw [e]

/-- Linear `587776 * (b.q_total + 1)` lower bound on `stepCostBudgetRAM S b` (used for `tStep_le`,
`tPre_le`, `tPost_le` at all `b`, including `b.q_total = 0`). -/
theorem stepCostBudgetRAM_lin_lb (S : Setup) (b : QueryBudget) :
    587776 * (b.q_total + 1) ≤ stepCostBudgetRAM S b := by
  refine le_trans ?_ (stepCostBudgetRAM_quad_lb S b)
  have e : 587776 * (b.q_total + 1) * (b.q_total + 1) =
      587776 * (b.q_total + 1) + 587776 * (b.q_total * (b.q_total + 1)) := by ring
  rw [e]
  exact Nat.le_add_right _ _

/-- Constant floor `587776 ≤ stepCostBudgetRAM S b`. -/
theorem stepCostBudgetRAM_floor (S : Setup) (b : QueryBudget) :
    587776 ≤ stepCostBudgetRAM S b := by
  have h := stepCostBudgetRAM_decomp S b
  exact le_trans (Nat.le_add_left _ _) h

/-- **Simultaneous online + fixed + offline + cross (`M_off * M_on`) decomposition of
`stepCostBudgetSplitRAM S b q_off`:** exposes the disjoint summand `C3 = 2 ^ 13 * M_off * M_on =
8192 * (M_off * M_on)` alongside `587776 * (M_on * (M_on + 1)) + 587776 + 40960 * M_off`. -/
theorem stepCostBudgetSplitRAM_decomp_offOn (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    let M_on := min b.q_on b.q_total
    let M_off := min q_off b.q_total
    587776 * (M_on * (M_on + 1)) + 587776 + 40960 * M_off + 8192 * (M_off * M_on) ≤
      stepCostBudgetSplitRAM S b q_off := by
  unfold stepCostBudgetSplitRAM; dsimp only
  set M_on := min b.q_on b.q_total; set M_off := min q_off b.q_total
  have hL : 587776 ≤ 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32) := by decide
  have h1 : 587776 * (M_on * (M_on + 1)) + 587776 ≤
      (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (M_on + 1) * (M_on + 1) := by
    have hm := Nat.mul_le_mul_right ((M_on + 1) * (M_on + 1)) hL
    have e1 : 587776 * ((M_on + 1) * (M_on + 1)) =
        (587776 * (M_on * (M_on + 1)) + 587776) + 587776 * M_on := by ring
    have e2 : (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (M_on + 1) * (M_on + 1) =
        (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * ((M_on + 1) * (M_on + 1)) := by ring
    rw [e2]; rw [e1] at hm; exact le_trans (Nat.le_add_right _ _) hm
  have h2 : 40960 * M_off ≤
      2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 13) (Nat.le_add_right M_off M_on))
      (Nat.le_add_left 5 (Nat.log 2 (M_off + 2 * M_on + 1)))
    have e : 2 ^ 13 * M_off * 5 = 40960 * M_off := by ring
    rwa [← e]
  have h3 : 8192 * (M_off * M_on) ≤ 2 ^ 13 * M_off * M_on := Nat.le_of_eq (by ring)
  refine le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) h3) ?_
  generalize (2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32)) * (M_on + 1) * (M_on + 1) = A
  generalize 2 ^ 13 * (M_off + M_on) * ((Nat.log 2 (M_off + 2 * M_on + 1) + 1) + 4) = B
  generalize 2 ^ 15 * (M_on + 1) * (min M_on S.N_dh + min M_on S.N_sess_tot) = C1
  generalize 2 ^ 10 * (M_on + M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) = C2
  generalize 2 ^ 13 * M_off * M_on = C3
  generalize 2 ^ 11 * min M_on S.N_dh ^ 2 = C4
  generalize 2 ^ 8 * min M_on S.N_dh * min M_on S.N_sess_tot = C5
  omega

/-- **Simultaneous online + fixed + offline decomposition of `stepCostBudgetSplitRAM S b q_off`.** -/
theorem stepCostBudgetSplitRAM_decomp (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    let M_on := min b.q_on b.q_total
    let M_off := min q_off b.q_total
    587776 * (M_on * (M_on + 1)) + 587776 + 40960 * M_off ≤
      stepCostBudgetSplitRAM S b q_off :=
  le_trans (Nat.le_add_right _ _) (stepCostBudgetSplitRAM_decomp_offOn S b q_off)

theorem keyIndNIO_ge_n (n : ℕ) : n ≤ keyIndNIO n := Nat.le_add_right n (2 ^ 18)

theorem authNIO_ge_n (n : ℕ) : n ≤ authNIO n :=
  le_trans (Nat.le_add_right n (2 ^ 18)) (Nat.le_max_left _ _)

private theorem keyIndKindCounts_le_q_total (b : QueryBudget) :
    keyIndKindCounts b 0 ≤ b.q_total ∧ keyIndKindCounts b 1 ≤ b.q_total :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

private theorem authKindCounts_le_q_total (b : QueryBudget) :
    authKindCounts b 0 ≤ b.q_total ∧ authKindCounts b 1 ≤ b.q_total :=
  ⟨Nat.min_le_right _ _, Nat.min_le_right _ _⟩

/-! ## 2. Multiplicative `canon*C` / `canon*R` / `canon*R2` Cost & `costAtS` Bounds -/

private theorem widenPBEOverhead_le_of_le {k M : ℕ+} (hle : k.val ≤ M.val) :
    AutoPqCanonMiscRen.widenPBEOverhead k M ≤ M.val + 1 := by
  unfold AutoPqCanonMiscRen.widenPBEOverhead
  split_ifs with h hlt
  · omega
  · omega
  · exact False.elim (h (Subtype.ext (Nat.le_antisymm hle (Nat.not_lt.mp hlt))))

/-- Tight `widenPBE` cost bound: when `k.val ≤ M.val`, `widenPBE k M e` either casts (`+ 0`) or
applies `.pbytesWiden k (M - k)` (`+ M + 1`). -/
theorem cost_widenPBE_le_succ {k M : ℕ+} (hle : k.val ≤ M.val)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (PBT k)) :
    (widenPBE k M e).cost ≤ e.cost + M.val + 1 := by
  have h1 := AutoPqCanonMiscRen.cost_widenPBE_overhead k M e
  have h2 := widenPBEOverhead_le_of_le hle
  omega

/-- Generic multiplicative cost preservation for `mapQueryComp`. -/
theorem mapQueryComp_cost_le_mul {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Rng : I.Tag → Prop} {K : ℕ} (hK : 1 ≤ K)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
        (fQ g e).cost ≤ K * (Comp.query g e).cost) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn Rng c →
      (mapQueryComp (fun g e => fQ g e) c).cost ≤ K * c.cost
  | _, _, .ret _, _ | _, _, .sample _ _, _ => Nat.le_mul_of_pos_left _ hK
  | _, _, .query g e, hg => hfQ g hg e
  | _, _, .bind c k, h => by
      have hc := mapQueryComp_cost_le_mul hK fQ hfQ c h.1
      have hk := mapQueryComp_cost_le_mul hK fQ hfQ k h.2
      simp only [mapQueryComp, Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .ite b c d, h => by
      have hb : b.cost ≤ K * b.cost := Nat.le_mul_of_pos_left _ hK
      have hc := mapQueryComp_cost_le_mul hK fQ hfQ c h.1
      have hd := mapQueryComp_cost_le_mul hK fQ hfQ d h.2
      have hm : max (mapQueryComp (fun g e => fQ g e) c).cost
          (mapQueryComp (fun g e => fQ g e) d).cost ≤ K * max c.cost d.cost :=
        Nat.max_le.mpr ⟨le_trans hc (Nat.mul_le_mul_left K (Nat.le_max_left _ _)),
          le_trans hd (Nat.mul_le_mul_left K (Nat.le_max_right _ _))⟩
      simp only [mapQueryComp, Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .caseOpt e n s, h => by
      have he : e.cost ≤ K * e.cost := Nat.le_mul_of_pos_left _ hK
      have hn := mapQueryComp_cost_le_mul hK fQ hfQ n h.1
      have hs := mapQueryComp_cost_le_mul hK fQ hfQ s h.2
      have hm : max (mapQueryComp (fun g e => fQ g e) n).cost
          (mapQueryComp (fun g e => fQ g e) s).cost ≤ K * max n.cost s.cost :=
        Nat.max_le.mpr ⟨le_trans hn (Nat.mul_le_mul_left K (Nat.le_max_left _ _)),
          le_trans hs (Nat.mul_le_mul_left K (Nat.le_max_right _ _))⟩
      simp only [mapQueryComp, Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .caseSum e l r, h => by
      have he : e.cost ≤ K * e.cost := Nat.le_mul_of_pos_left _ hK
      have hl := mapQueryComp_cost_le_mul hK fQ hfQ l h.1
      have hr := mapQueryComp_cost_le_mul hK fQ hfQ r h.2
      have hm : max (mapQueryComp (fun g e => fQ g e) l).cost
          (mapQueryComp (fun g e => fQ g e) r).cost ≤ K * max l.cost r.cost :=
        Nat.max_le.mpr ⟨le_trans hl (Nat.mul_le_mul_left K (Nat.le_max_left _ _)),
          le_trans hr (Nat.mul_le_mul_left K (Nat.le_max_right _ _))⟩
      simp only [mapQueryComp, Comp.cost, Nat.mul_add, Nat.mul_one]; omega
  | _, _, .iter m e body, hb => by
      have he : e.cost ≤ K * e.cost := Nat.le_mul_of_pos_left _ hK
      have h1 := mapQueryComp_cost_le_mul hK fQ hfQ body hb
      have hm : m * ((mapQueryComp (fun g e => fQ g e) body).cost + 1) ≤
          K * (m * (body.cost + 1)) := by
        calc m * ((mapQueryComp (fun g e => fQ g e) body).cost + 1)
            ≤ m * (K * body.cost + K) := Nat.mul_le_mul_left m (by omega)
          _ = K * (m * (body.cost + 1)) := by ring
      have hmul : K * (e.cost + m * (body.cost + 1) + 1) =
          K * e.cost + K * (m * (body.cost + 1)) + K := by ring
      dsimp only [mapQueryComp, Comp.cost]; rw [hmul]; omega
  | _, _, .findM M0 l p, hp | _, _, .anyM M0 l p, hp | _, _, .mapM M0 l p, hp => by
      have hl : l.cost ≤ K * l.cost := Nat.le_mul_of_pos_left _ hK
      have h1 := mapQueryComp_cost_le_mul hK fQ hfQ p hp
      have hm : M0 * ((mapQueryComp (fun g e => fQ g e) p).cost + 1) ≤
          K * (M0 * (p.cost + 1)) := by
        calc M0 * ((mapQueryComp (fun g e => fQ g e) p).cost + 1)
            ≤ M0 * (K * p.cost + K) := Nat.mul_le_mul_left M0 (by omega)
          _ = K * (M0 * (p.cost + 1)) := by ring
      have hmul : K * (l.cost + M0 * (p.cost + 1) + 1) =
          K * l.cost + K * (M0 * (p.cost + 1)) + K := by ring
      dsimp only [mapQueryComp, Comp.cost]; rw [hmul]; omega
  | _, _, .consumeFirstM M0 l p mk, hp => by
      have hl : l.cost ≤ K * l.cost := Nat.le_mul_of_pos_left _ hK
      have hmk : mk.cost ≤ K * mk.cost := Nat.le_mul_of_pos_left _ hK
      have h1 := mapQueryComp_cost_le_mul hK fQ hfQ p hp
      have hm : M0 * ((mapQueryComp (fun g e => fQ g e) p).cost + mk.cost + 1) ≤
          K * (M0 * (p.cost + mk.cost + 1)) := by
        calc M0 * ((mapQueryComp (fun g e => fQ g e) p).cost + mk.cost + 1)
            ≤ M0 * (K * p.cost + K * mk.cost + K) := Nat.mul_le_mul_left M0 (by omega)
          _ = K * (M0 * (p.cost + mk.cost + 1)) := by ring
      have hmul : K * (l.cost + M0 * (p.cost + mk.cost + 1) + 1) =
          K * l.cost + K * (M0 * (p.cost + mk.cost + 1)) + K := by ring
      dsimp only [mapQueryComp, Comp.cost]; rw [hmul]; omega
  | _, _, .foldM M0 l z f, hf => by
      have hl : l.cost ≤ K * l.cost := Nat.le_mul_of_pos_left _ hK
      have hz : z.cost ≤ K * z.cost := Nat.le_mul_of_pos_left _ hK
      have h1 := mapQueryComp_cost_le_mul hK fQ hfQ f hf
      have hm : M0 * ((mapQueryComp (fun g e => fQ g e) f).cost + 1) ≤
          K * (M0 * (f.cost + 1)) := by
        calc M0 * ((mapQueryComp (fun g e => fQ g e) f).cost + 1)
            ≤ M0 * (K * f.cost + K) := Nat.mul_le_mul_left M0 (by omega)
          _ = K * (M0 * (f.cost + 1)) := by ring
      have hmul : K * (l.cost + z.cost + M0 * (f.cost + 1) + 1) =
          K * l.cost + K * z.cost + K * (M0 * (f.cost + 1)) + K := by ring
      dsimp only [mapQueryComp, Comp.cost]; rw [hmul]; omega

/-- `pureEval?` is preserved by `mapQueryComp` whenever every rewritten query still has
`pureEval? = none`. -/
theorem mapQueryComp_pureEval? {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hpure : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g))
      (ρ : Env Γ), (fQ g e).pureEval? ρ = none) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      (mapQueryComp (fun g e => fQ g e) c).pureEval? ρ = c.pureEval? ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g e, ρ => hpure g e ρ
  | _, _, .bind c k, ρ => by
      simp only [mapQueryComp, Comp.pureEval?, mapQueryComp_pureEval? fQ hpure c ρ]
      rcases c.pureEval? ρ with _ | x
      · rfl
      · exact mapQueryComp_pureEval? fQ hpure k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      simp only [mapQueryComp, Comp.pureEval?]
      split <;> [exact mapQueryComp_pureEval? fQ hpure c ρ;
        exact mapQueryComp_pureEval? fQ hpure d ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [mapQueryComp, Comp.pureEval?]
      rcases e.eval ρ with _ | x <;> dsimp only
      · exact mapQueryComp_pureEval? fQ hpure n ρ
      · exact mapQueryComp_pureEval? fQ hpure s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      simp only [mapQueryComp, Comp.pureEval?]
      rcases e.eval ρ with x | y <;> dsimp only
      · exact mapQueryComp_pureEval? fQ hpure l (.cons x ρ)
      · exact mapQueryComp_pureEval? fQ hpure r (.cons y ρ)
  | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _ | _, _, .anyM _ _ _, _
  | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _ | _, _, .foldM _ _ _ _, _ => rfl

/-- Generic multiplicative `costAtS` preservation for `mapQueryComp`. -/
theorem mapQueryComp_costAtS_le_mul {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Rng : I.Tag → Prop} {K : ℕ} (hK : 1 ≤ K)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hpure : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g))
      (ρ : Env Γ), (fQ g e).pureEval? ρ = none)
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
        (fQ g e).cost ≤ K * (Comp.query g e).cost) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      QueriesIn Rng c → ∀ (ρ : Env Γ),
      costAtS (mapQueryComp (fun g e => fQ g e) c) ρ ≤ K * costAtS c ρ
  | _, _, .ret _, _, _ | _, _, .sample _ _, _, _ => Nat.le_mul_of_pos_left _ hK
  | _, _, .query g e, hg, ρ => le_trans (costAtS_le_cost (fQ g e) ρ) (hfQ g hg e)
  | _, _, .bind c k, h, ρ => by
      have hc := mapQueryComp_costAtS_le_mul hK fQ hpure hfQ c h.1 ρ
      simp only [mapQueryComp, costAtS, mapQueryComp_pureEval? fQ hpure c ρ]
      rcases c.pureEval? ρ with _ | x <;> dsimp only
      · have hk := mapQueryComp_cost_le_mul hK fQ hfQ k h.2
        simp only [Nat.mul_add, Nat.mul_one]; omega
      · have hk := mapQueryComp_costAtS_le_mul hK fQ hpure hfQ k h.2 (.cons x ρ)
        simp only [Nat.mul_add, Nat.mul_one]; omega
  | _, _, .ite b c d, h, ρ => by
      have hb : b.cost ≤ K * b.cost := Nat.le_mul_of_pos_left _ hK
      simp only [mapQueryComp, costAtS, Nat.mul_add, Nat.mul_one]
      split
      · have hc := mapQueryComp_costAtS_le_mul hK fQ hpure hfQ c h.1 ρ; omega
      · have hd := mapQueryComp_costAtS_le_mul hK fQ hpure hfQ d h.2 ρ; omega
  | _, _, .caseOpt e n s, h, ρ => by
      have he : e.cost ≤ K * e.cost := Nat.le_mul_of_pos_left _ hK
      simp only [mapQueryComp, costAtS, Nat.mul_add, Nat.mul_one]
      rcases e.eval ρ with _ | x <;> dsimp only
      · have hn := mapQueryComp_costAtS_le_mul hK fQ hpure hfQ n h.1 ρ; omega
      · have hs := mapQueryComp_costAtS_le_mul hK fQ hpure hfQ s h.2 (.cons x ρ); omega
  | _, _, .caseSum e l r, h, ρ => by
      have he : e.cost ≤ K * e.cost := Nat.le_mul_of_pos_left _ hK
      simp only [mapQueryComp, costAtS, Nat.mul_add, Nat.mul_one]
      rcases e.eval ρ with x | y <;> dsimp only
      · have hl := mapQueryComp_costAtS_le_mul hK fQ hpure hfQ l h.1 (.cons x ρ); omega
      · have hr := mapQueryComp_costAtS_le_mul hK fQ hpure hfQ r h.2 (.cons y ρ); omega
  | _, _, .iter m e body, hb, ρ =>
      mapQueryComp_cost_le_mul hK fQ hfQ (.iter m e body) hb
  | _, _, .findM M0 l p, hp, ρ =>
      mapQueryComp_cost_le_mul hK fQ hfQ (.findM M0 l p) hp
  | _, _, .anyM M0 l p, hp, ρ =>
      mapQueryComp_cost_le_mul hK fQ hfQ (.anyM M0 l p) hp
  | _, _, .mapM M0 l p, hp, ρ =>
      mapQueryComp_cost_le_mul hK fQ hfQ (.mapM M0 l p) hp
  | _, _, .consumeFirstM M0 l p mk, hp, ρ =>
      mapQueryComp_cost_le_mul hK fQ hfQ (.consumeFirstM M0 l p mk) hp
  | _, _, .foldM M0 l z f, hf, ρ =>
      mapQueryComp_cost_le_mul hK fQ hfQ (.foldM M0 l z f) hf

theorem costAtS_reSampC {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (f : SampFn I) :
    ∀ {Γ : List (Ty S_sig)} {t : Ty S_sig} (c : Comp O I Γ t) (ρ : Env Γ),
      costAtS (reSampC f c) ρ = costAtS c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, ρ => by
      simp only [reSampC, costAtS, pureEval?_reSampC_apply, costAtS_reSampC f c ρ]
      rcases c.pureEval? ρ with _ | x <;> dsimp only
      · rw [cost_reSampC]
      · rw [costAtS_reSampC f k (.cons x ρ)]
  | _, _, .ite b c d, ρ => by
      simp only [reSampC, costAtS]
      split <;> [rw [costAtS_reSampC f c ρ]; rw [costAtS_reSampC f d ρ]]
  | _, _, .caseOpt e n s, ρ => by
      simp only [reSampC, costAtS]
      rcases e.eval ρ with _ | x <;> dsimp only
      · rw [costAtS_reSampC f n ρ]
      · rw [costAtS_reSampC f s (.cons x ρ)]
  | _, _, .caseSum e l r, ρ => by
      simp only [reSampC, costAtS]
      rcases e.eval ρ with x | y <;> dsimp only
      · rw [costAtS_reSampC f l (.cons x ρ)]
      · rw [costAtS_reSampC f r (.cons y ρ)]
  | _, _, .iter m e body, _ => cost_reSampC f (.iter m e body)
  | _, _, .findM M0 l p, _ => cost_reSampC f (.findM M0 l p)
  | _, _, .anyM M0 l p, _ => cost_reSampC f (.anyM M0 l p)
  | _, _, .mapM M0 l p, _ => cost_reSampC f (.mapM M0 l p)
  | _, _, .consumeFirstM M0 l p mk, _ => cost_reSampC f (.consumeFirstM M0 l p mk)
  | _, _, .foldM M0 l z g, _ => cost_reSampC f (.foldM M0 l z g)

theorem pqPrimToAuthC_pureEval? :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t)
      (ρ : Env Γ), (pqPrimToAuthC c).pureEval? ρ = c.pureEval? ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, ρ => by
      simp only [pqPrimToAuthC, Comp.pureEval?, pqPrimToAuthC_pureEval? c ρ]
      rcases c.pureEval? ρ with _ | x
      · rfl
      · exact pqPrimToAuthC_pureEval? k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      simp only [pqPrimToAuthC, Comp.pureEval?]
      split <;> [exact pqPrimToAuthC_pureEval? c ρ; exact pqPrimToAuthC_pureEval? d ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [pqPrimToAuthC, Comp.pureEval?]
      rcases e.eval ρ with _ | x <;> dsimp only
      · exact pqPrimToAuthC_pureEval? n ρ
      · exact pqPrimToAuthC_pureEval? s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      simp only [pqPrimToAuthC, Comp.pureEval?]
      rcases e.eval ρ with x | y <;> dsimp only
      · exact pqPrimToAuthC_pureEval? l (.cons x ρ)
      · exact pqPrimToAuthC_pureEval? r (.cons y ρ)
  | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _ | _, _, .anyM _ _ _, _
  | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _ | _, _, .foldM _ _ _ _, _ => rfl

theorem pqPrimToAuthC_costAtS :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t)
      (ρ : Env Γ), costAtS (pqPrimToAuthC c) ρ = costAtS c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => rfl
  | _, _, .bind c k, ρ => by
      simp only [pqPrimToAuthC, costAtS, pqPrimToAuthC_pureEval? c ρ, pqPrimToAuthC_costAtS c ρ]
      rcases c.pureEval? ρ with _ | x <;> dsimp only
      · simp
      · rw [pqPrimToAuthC_costAtS k (.cons x ρ)]
  | _, _, .ite b c d, ρ => by
      simp only [pqPrimToAuthC, costAtS]
      split <;> [rw [pqPrimToAuthC_costAtS c ρ]; rw [pqPrimToAuthC_costAtS d ρ]]
  | _, _, .caseOpt e n s, ρ => by
      simp only [pqPrimToAuthC, costAtS]
      rcases e.eval ρ with _ | x <;> dsimp only
      · rw [pqPrimToAuthC_costAtS n ρ]
      · rw [pqPrimToAuthC_costAtS s (.cons x ρ)]
  | _, _, .caseSum e l r, ρ => by
      simp only [pqPrimToAuthC, costAtS]
      rcases e.eval ρ with x | y <;> dsimp only
      · rw [pqPrimToAuthC_costAtS l (.cons x ρ)]
      · rw [pqPrimToAuthC_costAtS r (.cons y ρ)]
  | _, _, .iter m e body, _ => pqPrimToAuthC_cost (.iter m e body)
  | _, _, .findM M0 l p, _ => pqPrimToAuthC_cost (.findM M0 l p)
  | _, _, .anyM M0 l p, _ => pqPrimToAuthC_cost (.anyM M0 l p)
  | _, _, .mapM M0 l p, _ => pqPrimToAuthC_cost (.mapM M0 l p)
  | _, _, .consumeFirstM M0 l p mk, _ => pqPrimToAuthC_cost (.consumeFirstM M0 l p mk)
  | _, _, .foldM M0 l z g, _ => pqPrimToAuthC_cost (.foldM M0 l z g)

theorem pqSigDdhToAuthC_pureEval? :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
      (ρ : Env Γ), (pqSigDdhToAuthC c).pureEval? ρ = c.pureEval? ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g _, _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl
  | _, _, .bind c k, ρ => by
      simp only [pqSigDdhToAuthC, Comp.pureEval?, pqSigDdhToAuthC_pureEval? c ρ]
      rcases c.pureEval? ρ with _ | x
      · rfl
      · exact pqSigDdhToAuthC_pureEval? k (.cons x ρ)
  | _, _, .ite b c d, ρ => by
      simp only [pqSigDdhToAuthC, Comp.pureEval?]
      split <;> [exact pqSigDdhToAuthC_pureEval? c ρ; exact pqSigDdhToAuthC_pureEval? d ρ]
  | _, _, .caseOpt e n s, ρ => by
      simp only [pqSigDdhToAuthC, Comp.pureEval?]
      rcases e.eval ρ with _ | x <;> dsimp only
      · exact pqSigDdhToAuthC_pureEval? n ρ
      · exact pqSigDdhToAuthC_pureEval? s (.cons x ρ)
  | _, _, .caseSum e l r, ρ => by
      simp only [pqSigDdhToAuthC, Comp.pureEval?]
      rcases e.eval ρ with x | y <;> dsimp only
      · exact pqSigDdhToAuthC_pureEval? l (.cons x ρ)
      · exact pqSigDdhToAuthC_pureEval? r (.cons y ρ)
  | _, _, .iter _ _ _, _ | _, _, .findM _ _ _, _ | _, _, .anyM _ _ _, _
  | _, _, .mapM _ _ _, _ | _, _, .consumeFirstM _ _ _ _, _ | _, _, .foldM _ _ _ _, _ => rfl

theorem pqSigDdhToAuthC_costAtS :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
      (ρ : Env Γ), costAtS (pqSigDdhToAuthC c) ρ = costAtS c ρ
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query g _, _ => by
      rcases g with _ | (_ | ⟨⟩) <;>
        simp [pqSigDdhToAuthC, pqSigDdhQueryToAuth, costAtS, Comp.cost, AuthPTag.qCost,
          sigAndDdhOracle]
  | _, _, .bind c k, ρ => by
      simp only [pqSigDdhToAuthC, costAtS, pqSigDdhToAuthC_pureEval? c ρ, pqSigDdhToAuthC_costAtS c ρ]
      rcases c.pureEval? ρ with _ | x <;> dsimp only
      · simp
      · rw [pqSigDdhToAuthC_costAtS k (.cons x ρ)]
  | _, _, .ite b c d, ρ => by
      simp only [pqSigDdhToAuthC, costAtS]
      split <;> [rw [pqSigDdhToAuthC_costAtS c ρ]; rw [pqSigDdhToAuthC_costAtS d ρ]]
  | _, _, .caseOpt e n s, ρ => by
      simp only [pqSigDdhToAuthC, costAtS]
      rcases e.eval ρ with _ | x <;> dsimp only
      · rw [pqSigDdhToAuthC_costAtS n ρ]
      · rw [pqSigDdhToAuthC_costAtS s (.cons x ρ)]
  | _, _, .caseSum e l r, ρ => by
      simp only [pqSigDdhToAuthC, costAtS]
      rcases e.eval ρ with x | y <;> dsimp only
      · rw [pqSigDdhToAuthC_costAtS l (.cons x ρ)]
      · rw [pqSigDdhToAuthC_costAtS r (.cons y ρ)]
  | _, _, .iter m e body, _ => pqSigDdhToAuthC_cost (.iter m e body)
  | _, _, .findM M0 l p, _ => pqSigDdhToAuthC_cost (.findM M0 l p)
  | _, _, .anyM M0 l p, _ => pqSigDdhToAuthC_cost (.anyM M0 l p)
  | _, _, .mapM M0 l p, _ => pqSigDdhToAuthC_cost (.mapM M0 l p)
  | _, _, .consumeFirstM M0 l p mk, _ => pqSigDdhToAuthC_cost (.consumeFirstM M0 l p mk)
  | _, _, .foldM M0 l z g, _ => pqSigDdhToAuthC_cost (.foldM M0 l z g)

/-- Multiplicative `totalCost` preservation for 2-stage `mapQueryRed2`. -/
theorem mapQueryRed2_totalCost_le_mul {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {Rng : I.Tag → Prop} {K : ℕ} (hK : 1 ≤ K)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Rng g →
      ∀ (e : Expr pqAtomicOps Γ (I.dom g)),
        (fQ g e).cost ≤ K * (Comp.query g e).cost)
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (hR : RedQueriesIn2 Rng R) (q : ℕ) :
    (mapQueryRed2 (fun g e => fQ g e) R).totalCost q ≤ K * R.totalCost q := by
  have h1 := mapQueryComp_cost_le_mul hK fQ hfQ R.init hR.init
  have h2 := mapQueryComp_cost_le_mul hK fQ hfQ R.handlePre hR.handlePre
  have h3 := mapQueryComp_cost_le_mul hK fQ hfQ R.chDone hR.chDone
  have h4 := mapQueryComp_cost_le_mul hK fQ hfQ R.resume hR.resume
  have h5 := mapQueryComp_cost_le_mul hK fQ hfQ R.handlePost hR.handlePost
  have h6 := mapQueryComp_cost_le_mul hK fQ hfQ R.finish hR.finish
  have hu : I.uCost ≤ K * I.uCost := Nat.le_mul_of_pos_left _ hK
  have hc : Cd.codecCost ≤ K * Cd.codecCost := Nat.le_mul_of_pos_left _ hK
  have hmaxDR : max (mapQueryComp (fun g e => fQ g e) R.chDone).cost
      (mapQueryComp (fun g e => fQ g e) R.resume).cost ≤ K * max R.chDone.cost R.resume.cost :=
    Nat.max_le.mpr ⟨le_trans h3 (Nat.mul_le_mul_left K (Nat.le_max_left _ _)),
      le_trans h4 (Nat.mul_le_mul_left K (Nat.le_max_right _ _))⟩
  have hmaxPO : max (mapQueryComp (fun g e => fQ g e) R.handlePre).cost
      (mapQueryComp (fun g e => fQ g e) R.handlePost).cost ≤
      K * max R.handlePre.cost R.handlePost.cost :=
    Nat.max_le.mpr ⟨le_trans h2 (Nat.mul_le_mul_left K (Nat.le_max_left _ _)),
      le_trans h5 (Nat.mul_le_mul_left K (Nat.le_max_right _ _))⟩
  have hmaxH : max I.uCost
      (max (mapQueryComp (fun g e => fQ g e) R.handlePre).cost
        (mapQueryComp (fun g e => fQ g e) R.handlePost).cost + Cd.codecCost) ≤
      K * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) := by
    refine Nat.max_le.mpr ⟨le_trans hu (Nat.mul_le_mul_left K (Nat.le_max_left _ _)), ?_⟩
    refine le_trans (show max (mapQueryComp (fun g e => fQ g e) R.handlePre).cost
        (mapQueryComp (fun g e => fQ g e) R.handlePost).cost + Cd.codecCost ≤
      K * (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) by rw [Nat.mul_add]; omega) ?_
    exact Nat.mul_le_mul_left K (Nat.le_max_right _ _)
  have hmul : q * max I.uCost
      (max (mapQueryComp (fun g e => fQ g e) R.handlePre).cost
        (mapQueryComp (fun g e => fQ g e) R.handlePost).cost + Cd.codecCost) ≤
      K * (q * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost)) := by
    calc q * max I.uCost
          (max (mapQueryComp (fun g e => fQ g e) R.handlePre).cost
            (mapQueryComp (fun g e => fQ g e) R.handlePost).cost + Cd.codecCost)
        ≤ q * (K * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost)) :=
          Nat.mul_le_mul_left q hmaxH
      _ = K * (q * max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost)) := by ring
  unfold TwoStageCostedReduction.totalCost mapQueryRed2
  dsimp only
  simp only [Nat.mul_add]
  omega

private theorem cost_canonAuthPTagQuery_mul {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (K : ℕ) (hK : 55 ≤ K) (t : AuthPTag) (ht : AuthPTagInRange tightWidths t)
    (hRecv : ∀ p c, t = .inr (.spqrInitRecv p c) → 310 ≤ K ∨ 1000 ≤ c.val)
    (hDec : ∀ a c m, t = .inr (.aeadDec a c m) → 310 ≤ K ∨ 1000 ≤ c.val)
    (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ K * (e.cost + t.qCost) := by
  have h0 := AutoPqCanonMiscRen.cost_canonAuthPTagQuery_overhead tightWidths inj hinj t e
  have hTW :
      tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  have hK55 : 55 * (e.cost + t.qCost) ≤ K * (e.cost + t.qCost) := Nat.mul_le_mul_right _ hK
  rcases t with t | t
  · cases t with
    | sigSign m | sigVerify m =>
        dsimp only [AuthPTagInRange] at ht
        have hw := widenPBEOverhead_le_of_le ht; have hm1 := m.pos
        simp only [AutoPqCanonMiscRen.canonAuthPTagOverhead, CanonComp.canonAuthPTag,
          AuthPTag.qCost, PTag.qCost] at h0 hK55 ⊢
        split_ifs at h0 <;> omega
    | hkdfDerive96 m =>
        dsimp only [AuthPTagInRange] at ht
        have hw := widenPBEOverhead_le_of_le ht; have hm1 := m.pos
        simp only [AutoPqCanonMiscRen.canonAuthPTagOverhead, CanonComp.canonAuthPTag,
          AuthPTag.qCost, PTag.qCost] at h0 hK55 ⊢
        omega
    | _ =>
        simp only [AutoPqCanonMiscRen.canonAuthPTagOverhead, CanonComp.canonAuthPTag] at h0
        omega
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
        simp only [AutoPqCanonMiscRen.canonAuthPTagOverhead, CanonComp.canonAuthPTag] at h0; omega
    | deriveMsgKeys s =>
        dsimp only [AuthPTagInRange] at ht
        have hw := widenPBEOverhead_le_of_le ht; have hs1 := s.pos
        simp only [AutoPqCanonMiscRen.canonAuthPTagOverhead, CanonComp.canonAuthPTag,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h0 hK55 ⊢
        split_ifs at h0 <;> omega
    | spqrInitSend p c =>
        dsimp only [AuthPTagInRange] at ht
        have h1 := widenPBEOverhead_le_of_le ht.1; have h2 := widenPBEOverhead_le_of_le ht.2
        simp only [AutoPqCanonMiscRen.canonAuthPTagOverhead, CanonComp.canonAuthPTag,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h0 hK55 ⊢
        split_ifs at h0 <;> omega
    | spqrInitRecv p c =>
        dsimp only [AuthPTagInRange] at ht
        have h1 := widenPBEOverhead_le_of_le ht.1; have h2 := widenPBEOverhead_le_of_le ht.2
        have hc1 := c.pos; have hr := hRecv p c rfl
        simp only [AutoPqCanonMiscRen.canonAuthPTagOverhead, CanonComp.canonAuthPTag,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h0 hK55 ⊢
        rcases hr with hK310 | hc1000
        · have hK' : 310 * (e.cost + (65 + p.val + c.val)) ≤
              K * (e.cost + (65 + p.val + c.val)) := Nat.mul_le_mul_right _ hK310
          split_ifs at h0 <;> omega
        · split_ifs at h0 <;> omega
    | aeadEnc a m c =>
        dsimp only [AuthPTagInRange] at ht
        have h1 := widenPBEOverhead_le_of_le ht.1; have h2 := widenPBEOverhead_le_of_le ht.2.1
        have h3 := widenPBEOverhead_le_of_le ht.2.2; have ha1 := a.pos; have hm1 := m.pos
        simp only [AutoPqCanonMiscRen.canonAuthPTagOverhead, CanonComp.canonAuthPTag,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h0 hK55 ⊢
        split_ifs at h0 <;> omega
    | aeadDec a c m =>
        dsimp only [AuthPTagInRange] at ht
        have h1 := widenPBEOverhead_le_of_le ht.1; have h2 := widenPBEOverhead_le_of_le ht.2.1
        have h3 := widenPBEOverhead_le_of_le ht.2.2; have ha1 := a.pos; have hc1 := c.pos
        have hd := hDec a c m rfl
        simp only [AutoPqCanonMiscRen.canonAuthPTagOverhead, CanonComp.canonAuthPTag,
          AuthPTag.qCost, FirstMsgPTag.qCost] at h0 hK55 ⊢
        rcases hd with hK310 | hc1000
        · have hK' : 310 * (e.cost + (81 + a.val + c.val + m.val)) ≤
              K * (e.cost + (81 + a.val + c.val + m.val)) := Nat.mul_le_mul_right _ hK310
          split_ifs at h0 <;> omega
        · split_ifs at h0 <;> omega

/-! ### 2a. `KeyInd` `25 ×` query-widening multiplier (`TightKiAuthPTag` / `TightKiAuthSigDdhTag`) -/

/-- `KeyInd` `AuthPTag` range: `.inl t` in `AuthPTagInRange tightWidths`, excluding `.inr _`. -/
@[expose] def TightKiAuthPTag : AuthPTag → Prop
  | .inl t => AuthPTagInRange tightWidths (.inl t)
  | .inr _ => False

/-- `KeyInd` `pqAuthSigAndDdhIface` tag range: `.inl t` in `TightKiAuthPTag`, or `.inr c` in
`AuthSigDdhTagInRange tightWidths`. -/
@[expose] def TightKiAuthSigDdhTag : pqAuthSigAndDdhIface.Tag → Prop
  | .inl t => TightKiAuthPTag t
  | .inr c => AuthSigDdhTagInRange tightWidths (.inr c)

private theorem queriesIn_pqPrimToAuthC_ki {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrimIface Γ t}
    (h : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c)) :
    QueriesIn TightKiAuthPTag (pqPrimToAuthC c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem redQueriesIn2_pqPrimToAuthR2_ki {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {R : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out}
    (h : RedQueriesIn2 (AuthPTagInRange tightWidths) (pqPrimToAuthR2 R)) :
    RedQueriesIn2 TightKiAuthPTag (pqPrimToAuthR2 R) :=
  ⟨queriesIn_pqPrimToAuthC_ki h.init, queriesIn_pqPrimToAuthC_ki h.handlePre,
   queriesIn_pqPrimToAuthC_ki h.chDone, queriesIn_pqPrimToAuthC_ki h.resume,
   queriesIn_pqPrimToAuthC_ki h.handlePost, queriesIn_pqPrimToAuthC_ki h.finish⟩

private theorem queriesIn_pqSigDdhToAuthC_ki {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqSigAndDdhIface Γ t}
    (h : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c)) :
    QueriesIn TightKiAuthSigDdhTag (pqSigDdhToAuthC c) := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g _ => rcases g with _ | (_ | ⟨⟩) <;> exact h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      exact ⟨ih1 h.1, ih2 h.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih h

private theorem cost_canonAuthPTagQuery_ki {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht : TightKiAuthPTag t) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 55 * (e.cost + t.qCost) := by
  rcases t with t | _
  · exact cost_canonAuthPTagQuery_mul inj hinj 55 le_rfl (.inl t) ht
      (fun _ _ h => nomatch h) (fun _ _ _ h => nomatch h) e
  · exact False.elim ht

private theorem cost_canonAuthSigDdhQuery_ki {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : TightKiAuthSigDdhTag g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonAuthSigDdhQuery tightWidths g e).cost ≤ 55 * (Comp.query g e).cost := by
  have hSig : tightWidths.sig.val = 1569 := rfl
  rcases g with t0 | (m | ⟨⟩)
  · exact cost_canonAuthPTagQuery_ki
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
      (fun _ _ => rfl) t0 hg e
  · dsimp only [TightKiAuthSigDdhTag, AuthSigDdhTagInRange] at hg
    dsimp only [canonAuthSigDdhQuery, Comp.cost, pqAuthChalIface, sigAndDdhOracle] at e ⊢
    have hw := cost_widenPBE_le_succ hg e
    have hm1 : 1 ≤ m.val := m.pos
    omega
  · dsimp only [canonAuthSigDdhQuery]
    exact Nat.le_mul_of_pos_left _ (by decide)

/-! ### 2b. `Auth` `310 ×` query-widening multiplier (incl. `hmH_exact`) -/

@[expose] def auPTagHmExactB : AuthPTag → Bool
  | .inl .x25519 | .inl .x25519Base | .inl .isCanonical | .inl .pow8 | .inl .sigPkGen
  | .inl .kemKeyGen | .inl .kemEncaps | .inl .kemDecaps => true
  | .inl (.sigSign m) => decide (m.val ≤ tightWidths.sig.val)
  | .inl (.sigVerify m) => decide (m.val ≤ tightWidths.sig.val)
  | .inl (.hkdfDerive96 m) => decide (m.val ≤ tightWidths.hkdf.val)
  | .inr .rootCreateChain | .inr .chainKdfSeed | .inr .chainKdfNext => true
  | .inr (.spqrInitSend p c) => decide (tightWidths.spqrP.val ≤ p.val ∧ tightWidths.spqrC.val ≤ c.val)
  | .inr (.spqrInitRecv p c) =>
      decide (tightWidths.spqrP.val ≤ p.val ∧ 1000 ≤ c.val ∧ c.val ≤ tightWidths.spqrRecvC.val)
  | .inr (.deriveMsgKeys s) => decide (s.val ≤ tightWidths.dmk.val)
  | .inr (.aeadEnc a m c) =>
      decide (a.val ≤ tightWidths.encA.val ∧ m.val ≤ tightWidths.encM.val ∧
        tightWidths.encC.val ≤ c.val)
  | .inr (.aeadDec a c m) =>
      decide (a.val ≤ tightWidths.decA.val ∧ 1000 ≤ c.val ∧ c.val ≤ tightWidths.decC.val ∧
        tightWidths.decM.val ≤ m.val)

private theorem auPTagHmExactB_imp {t : AuthPTag} (h : auPTagHmExactB t = true) :
    AuthPTagInRange tightWidths t := by
  rcases t with t | t <;> cases t <;> simp_all [auPTagHmExactB, AuthPTagInRange]

@[expose] def tightPrfHmacExactB : pqPrfHmacIface.Tag → Bool
  | .inl t => auPTagHmExactB t
  | .inr m => decide (m.val = tightWidths.hmac.val)

@[expose] def TightPrfHmacExactTag (g : pqPrfHmacIface.Tag) : Prop :=
  tightPrfHmacExactB g = true

instance (g : pqPrfHmacIface.Tag) : Decidable (TightPrfHmacExactTag g) :=
  inferInstanceAs (Decidable (tightPrfHmacExactB g = true))

section HmHExact

macro "qin_hm_exact" : tactic => `(tactic| (
  qin_tac [Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_liftBase,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftChal,
    Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth.qin_liftPrimComp]
  all_goals decide))

private theorem hmH_sendT_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn TightPrfHmacExactTag
      (hmOnlineArm S F
        (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro true jt fhst mst x sh)) := by
  qin_hm_exact

private theorem hmH_sendF_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn TightPrfHmacExactTag
      (hmOnlineArm S F
        (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro false jt fhst mst x sh)) := by
  qin_hm_exact

private theorem hmH_recvT_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn TightPrfHmacExactTag
      (hmOnlineArm S F
        (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro true jt fhst mst x sh)) := by
  qin_hm_exact

private theorem hmH_recvF_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn TightPrfHmacExactTag
      (hmOnlineArm S F
        (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro false jt fhst mst x sh)) := by
  qin_hm_exact

private theorem hmH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn TightPrfHmacExactTag (prfHmacKindHandleC S F) := by
  unfold prfHmacKindHandleC
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ (hmH_sendT_exact S F) (hmH_sendF_exact S F)
    (hmH_recvT_exact S F) (hmH_recvF_exact S F) ?_ ?_ ?_ ?_ <;> qin_hm_exact

private theorem hmH_init_exact (S : Setup) (b : QueryBudget) :
    QueriesIn TightPrfHmacExactTag (prfHmac1KeyKindProgH S b).init := by
  qin_hm_exact

private theorem hmH_finish_exact (S : Setup) (b : QueryBudget) :
    QueriesIn TightPrfHmacExactTag (prfHmac1KeyKindProgH S b).finish := by
  qin_hm_exact

theorem hmH_exact (S : Setup) (b : QueryBudget) :
    RedQueriesIn TightPrfHmacExactTag (prfHmac1KeyKindProgH S b) :=
  ⟨hmH_init_exact S b, hmH_handle_exact S _, hmH_finish_exact S b⟩

end HmHExact

private theorem cost_canonAuthPTagQuery_au {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht : AuthPTagInRange tightWidths t) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 310 * (e.cost + t.qCost) :=
  cost_canonAuthPTagQuery_mul inj hinj 310 (by decide) t ht (fun _ _ _ => Or.inl le_rfl)
    (fun _ _ _ _ => Or.inl le_rfl) e

private theorem cost_canonAuthSigDdhQuery_au {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : AuthSigDdhTagInRange tightWidths g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonAuthSigDdhQuery tightWidths g e).cost ≤ 310 * (Comp.query g e).cost := by
  have hSig : tightWidths.sig.val = 1569 := rfl
  rcases g with t0 | (m | ⟨⟩)
  · exact cost_canonAuthPTagQuery_au
      (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
      (fun _ _ => rfl) t0 hg e
  · dsimp only [AuthSigDdhTagInRange] at hg
    dsimp only [canonAuthSigDdhQuery, Comp.cost, pqAuthChalIface, sigAndDdhOracle] at e ⊢
    have hw := cost_widenPBE_le_succ hg e
    have hm1 : 1 ≤ m.val := m.pos
    omega
  · dsimp only [canonAuthSigDdhQuery]
    exact Nat.le_mul_of_pos_left _ (by decide)

private theorem cost_canonPrfMkQuery_au {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (hg : TightPrfMkTag g)
    (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) :
    (canonPrfMkQuery tightWidths g e).cost ≤ 310 * (Comp.query g e).cost := by
  rcases g with t0 | s
  · exact cost_canonAuthPTagQuery_au
      (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
      (fun _ _ => rfl) t0 (TightPrfMkTag.inRange hg) e
  · let s' : ℕ+ := s
    have hs : s'.val ≤ 32768 := TightPrfMkTag.max32768 hg
    have hs1 : 1 ≤ s'.val := s'.pos
    have hs32 : (s' + (32 : ℕ+)).val = s'.val + 32 := rfl
    dsimp only [canonPrfMkQuery, Comp.cost, pqAuthChalIface, msgKeyPrfOracle] at e ⊢
    have h32 : (32 : ℕ+).val = 32 := rfl
    have hMk : tightWidths.prfMk.val = 32 := rfl
    have h1 := cost_widenPBE_le_succ (show (32 : ℕ+).val ≤ tightWidths.prfMk.val by omega)
      (zero32E (Γ := Γ))
    have h2 := cost_widenPBE_le_succ (show (32 : ℕ+).val ≤ tightWidths.prfMk.val by omega)
      (fit32VarE s' (Γ := Γ))
    have hz0 : (zero32E (Γ := Γ)).cost ≤ 70 := by
      simp only [zero32E, Expr.cost, AtomicPureOp.cost, List.length_replicate, h32]; omega
    have hf0 : (fit32VarE s' (Γ := Γ)).cost ≤ 2 * s'.val + 170 := by
      simp only [fit32VarE, zero32E, Expr.cost, AtomicPureOp.cost,
        List.length_replicate, h32, hs32]; omega
    dsimp only [s'] at hs hs1 h2 hf0
    clear hs32 s'
    unfold canonSaltE
    simp only [Expr.cost]
    omega

private theorem cost_canonAuthPTagQuery_hm55 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht0 : auPTagHmExactB t = true) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 55 * (e.cost + t.qCost) :=
  cost_canonAuthPTagQuery_mul inj hinj 55 le_rfl t (auPTagHmExactB_imp ht0)
    (fun _ _ h => Or.inr (by subst h; simp only [auPTagHmExactB, decide_eq_true_eq] at ht0; exact ht0.2.1))
    (fun _ _ _ h => Or.inr (by subst h; simp only [auPTagHmExactB, decide_eq_true_eq] at ht0; exact ht0.2.1))
    e

private theorem cost_canonPrfHmacQuery_au {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfHmacIface.Tag) (hg : TightPrfHmacExactTag g)
    (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g)) :
    (canonPrfHmacQuery tightWidths g e).cost ≤ 55 * (Comp.query g e).cost := by
  rcases g with t0 | m
  · exact cost_canonAuthPTagQuery_hm55
      (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
      (fun _ _ => rfl) t0 hg e
  · dsimp only [TightPrfHmacExactTag, tightPrfHmacExactB] at hg
    rw [decide_eq_true_eq] at hg
    have hm : m = tightWidths.hmac := Subtype.ext hg
    subst hm
    dsimp only [canonPrfHmacQuery, Comp.cost, pqAuthChalIface, hmacPrfOracle] at e ⊢
    unfold widenPBE
    simp only [↓reduceDIte, castPB_cost]
    omega

/-! ### 2c. Ready-to-apply `55 ×` / `310 ×` `Comp` & reduction bounds -/

theorem canonKiAuthPrimC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (hc : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c)) :
    (canonAuthPrimC tightWidths (pqPrimToAuthC c)).cost ≤ 55 * c.cost := by
  have h := mapQueryComp_cost_le_mul (K := 55) (by decide)
    (fun g e => canonAuthPTagQuery tightWidths
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g hg e => cost_canonAuthPTagQuery_ki
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
    (pqPrimToAuthC c) (queriesIn_pqPrimToAuthC_ki hc)
  simpa [canonAuthPrimC] using h

theorem canonKiAuthSigDdhC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c)) :
    (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c)).cost ≤ 55 * c.cost := by
  have h := mapQueryComp_cost_le_mul (K := 55) (by decide)
    (fun g e => canonAuthSigDdhQuery tightWidths g e)
    (fun g hg e => cost_canonAuthSigDdhQuery_ki g hg e)
    (pqSigDdhToAuthC c) (queriesIn_pqSigDdhToAuthC_ki hc)
  simpa [canonAuthSigDdhC] using h

theorem canonKiAuthPrimC_costAtS_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t)
    (hc : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c)) (ρ : Env Γ) :
    costAtS (canonAuthPrimC tightWidths (pqPrimToAuthC c)) ρ ≤ 55 * costAtS c ρ := by
  have h := mapQueryComp_costAtS_le_mul (K := 55) (by decide)
    (fun g e => canonAuthPTagQuery tightWidths
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g e ρ' => AutoPqCanonMiscRen.pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
    (fun g hg e => cost_canonAuthPTagQuery_ki
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
    (pqPrimToAuthC c) (queriesIn_pqPrimToAuthC_ki hc) ρ
  simpa [canonAuthPrimC, pqPrimToAuthC_costAtS] using h

theorem canonKiAuthSigDdhC_costAtS_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC c)) (ρ : Env Γ) :
    costAtS (canonAuthSigDdhC tightWidths (pqSigDdhToAuthC c)) ρ ≤ 55 * costAtS c ρ := by
  have h := mapQueryComp_costAtS_le_mul (K := 55) (by decide)
    (fun g e => canonAuthSigDdhQuery tightWidths g e)
    (fun g e ρ' => by
      rcases g with t0 | (_ | ⟨⟩)
      · exact AutoPqCanonMiscRen.pureEval?_canonAuthPTagQuery tightWidths
          (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
          (fun _ _ _ => rfl) t0 e ρ'
      · dsimp only [canonAuthSigDdhQuery]; rfl
      · dsimp only [canonAuthSigDdhQuery]; rfl)
    (fun g hg e => cost_canonAuthSigDdhQuery_ki g hg e)
    (pqSigDdhToAuthC c) (queriesIn_pqSigDdhToAuthC_ki hc) ρ
  simpa [canonAuthSigDdhC, pqSigDdhToAuthC_costAtS] using h

theorem canonAuPrimC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (hc : QueriesIn (AuthPTagInRange tightWidths) c) :
    (canonAuthPrimC tightWidths c).cost ≤ 310 * c.cost := by
  have h := mapQueryComp_cost_le_mul (K := 310) (by decide)
    (fun g e => canonAuthPTagQuery tightWidths
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g hg e => cost_canonAuthPTagQuery_au
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e) c hc
  simpa [canonAuthPrimC] using h

theorem canonAuSigDdhC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) c) :
    (canonAuthSigDdhC tightWidths c).cost ≤ 310 * c.cost := by
  have h := mapQueryComp_cost_le_mul (K := 310) (by decide)
    (fun g e => canonAuthSigDdhQuery tightWidths g e)
    (fun g hg e => cost_canonAuthSigDdhQuery_au g hg e) c hc
  simpa [canonAuthSigDdhC] using h

theorem canonAuMkC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hc : QueriesIn TightPrfMkTag c) :
    (canonPrfMkC tightWidths c).cost ≤ 310 * c.cost := by
  have h := mapQueryComp_cost_le_mul (K := 310) (by decide)
    (fun g e => canonPrfMkQuery tightWidths g e)
    (fun g hg e => cost_canonPrfMkQuery_au g hg e) c hc
  simpa [canonPrfMkC] using h

theorem canonAuHmC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) (hc : QueriesIn TightPrfHmacExactTag c) :
    (canonPrfHmacC tightWidths c).cost ≤ 55 * c.cost := by
  have h := mapQueryComp_cost_le_mul (K := 55) (by decide)
    (fun g e => canonPrfHmacQuery tightWidths g e)
    (fun g hg e => cost_canonPrfHmacQuery_au g hg e) c hc
  simpa [canonPrfHmacC] using h

theorem canonAuSigDdhC_costAtS_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) c) (ρ : Env Γ) :
    costAtS (canonAuthSigDdhC tightWidths c) ρ ≤ 310 * costAtS c ρ := by
  have h := mapQueryComp_costAtS_le_mul (K := 310) (by decide)
    (fun g e => canonAuthSigDdhQuery tightWidths g e)
    (fun g e ρ' => by
      rcases g with t0 | (_ | ⟨⟩)
      · exact AutoPqCanonMiscRen.pureEval?_canonAuthPTagQuery tightWidths
          (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (Sum.inl t') e')
          (fun _ _ _ => rfl) t0 e ρ'
      · dsimp only [canonAuthSigDdhQuery]; rfl
      · dsimp only [canonAuthSigDdhQuery]; rfl)
    (fun g hg e => cost_canonAuthSigDdhQuery_au g hg e) c hc ρ
  simpa [canonAuthSigDdhC] using h

/-! ## 3. All 10 Uniform `totalCost` & `q_total = 0`-Safe Handler-Cost Bounds -/

private theorem handle1_cost_le_of_totalCost {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec Sg G}
    {rIn aIn aOut out : Ty Sg}
    (R : CostedReduction O I G Cd rIn aIn aOut out) {q c : ℕ} (hq : 1 ≤ q)
    (hc : R.totalCost q ≤ c) : R.handle.cost ≤ c := by
  unfold CostedReduction.totalCost at hc
  have h1 : R.handle.cost ≤ max I.uCost (R.handle.cost + Cd.codecCost) :=
    le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _)
  have h2 : 1 * R.handle.cost ≤ q * max I.uCost (R.handle.cost + Cd.codecCost) :=
    Nat.mul_le_mul hq h1
  omega

private theorem handle2_cost_le_of_totalCost {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec Sg G}
    {rIn aIn aOut ch rIn2 out : Ty Sg}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) {q c : ℕ} (hq : 1 ≤ q)
    (hc : R.totalCost q ≤ c) : max R.handlePre.cost R.handlePost.cost ≤ c :=
  Nat.max_le.mpr ⟨le_trans (handlePre_cost_le_totalCost R hq) hc,
    le_trans (handlePost_cost_le_totalCost R hq) hc⟩

/-- Hoisted `KeyInd.sig` handler cost `≤ stepCostBudgetRAM S b` for **every** `b` (incl. `q = 0`). -/
theorem sigKH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · let f := keyIndKFuelsOfBudget S b
    let B : ℕ := 102200
    have hkOn : f.kOn = 0 := by
      dsimp only [f, keyIndKFuelsOfBudget]; rw [h0]; exact Nat.min_zero _
    have hkOff : f.kOff = 0 := by
      dsimp only [f, keyIndKFuelsOfBudget]; rw [h0]; exact Nat.min_zero _
    have hkFg : f.kFg = 0 := by
      dsimp only [f, keyIndKFuelsOfBudget]; rw [h0]; exact Nat.zero_min _
    have hkAvl : bits f.kAvl = 1 := by
      have hv : f.kAvl = 1 := by dsimp only [f, keyIndKFuelsOfBudget]; omega
      rw [hv]; rfl
    have hmDh : min f.kOn S.N_dh = 0 := by rw [hkOn]; exact Nat.zero_min _
    have hmSess : min f.kOn S.N_sess_tot = 0 := by rw [hkOn]; exact Nat.zero_min _
    have hOnLeB : sigOnlineArmBudget S f ≤ B := by
      dsimp only [sigOnlineArmBudget, B]; omega
    have hRoLeB : (sigKindRoArm S f).cost ≤ B := by
      have hRo := sigKindRoArm_cost_le S f; dsimp only [B]; omega
    obtain ⟨h1, h2, _, h4, _, _, _, _, h9, h11, h12, h13, h14⟩ := sigOnlineArms_all_cost_le S f
    have h3 := sigGenSpkArmH_cost_le S f
    obtain ⟨h5, h6, h7, h8⟩ := sigSessArmsH_cost_le S f
    have hH : (sig1KeyKindHandleCH S b).cost ≤ B + 27 := by
      unfold sig1KeyKindHandleCH; dsimp only
      refine (dispatchKeyIndQ_cost_le S .v1 B _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (h1.trans hOnLeB) (h2.trans hOnLeB) (h3.trans hOnLeB) (h4.trans hOnLeB)
        (h5.trans hOnLeB) (h6.trans hOnLeB) (h7.trans hOnLeB) (h8.trans hOnLeB)
        (h9.trans hOnLeB) hRoLeB (h11.trans hOnLeB) (h12.trans hOnLeB)
        (h13.trans hOnLeB) (h14.trans hOnLeB)).trans ?_
      have hv1 : (.v1 : Expr pqAtomicOps [sig1KeyActiveKindStTy, (pqKeyIndCodec S).Q] _).cost = 1 :=
        rfl
      omega
    have hFl := stepCostBudgetRAM_floor S b
    dsimp only [sigKeyInd1KeyKindAtomicProgH, B] at hH ⊢
    omega
  · exact handle1_cost_le_of_totalCost _ hpos (sigH_totalCost_le_RAM S b)

/-- Hoisted `KeyInd.gdh` handler cost `≤ stepCostBudgetRAM S b` for **every** `b` (incl. `q = 0`). -/
theorem gdhKH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · let f := keyIndKFuelsOfBudget S b
    let B : ℕ := 102000
    have hkOn : f.kOn = 0 := by
      dsimp only [f, keyIndKFuelsOfBudget]; rw [h0]; exact Nat.min_zero _
    have hkOff : f.kOff = 0 := by
      dsimp only [f, keyIndKFuelsOfBudget]; rw [h0]; exact Nat.min_zero _
    have hkFg : f.kFg = 0 := by
      dsimp only [f, keyIndKFuelsOfBudget]; rw [h0]; exact Nat.zero_min _
    have hkAvl : bits f.kAvl = 1 := by
      have hv : f.kAvl = 1 := by dsimp only [f, keyIndKFuelsOfBudget]; omega
      rw [hv]; rfl
    have hmDh : min f.kOn S.N_dh = 0 := by rw [hkOn]; exact Nat.zero_min _
    have hmSess : min f.kOn S.N_sess_tot = 0 := by rw [hkOn]; exact Nat.zero_min _
    have hOnLeB : gdhOnlineArmBudget S f ≤ B := by
      dsimp only [gdhOnlineArmBudget, B]; omega
    have hRoLeB : (gdhKindRoArm S f).cost ≤ B := by
      have hRo := gdhKindRoArm_cost_le S f; dsimp only [B]; omega
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14⟩ :=
      gdhOnlineArmsH_all_cost_le S f
    have hH : (gdh1KeyKindHandleCH S b).cost ≤ B + 27 := by
      unfold gdh1KeyKindHandleCH; dsimp only
      refine (dispatchKeyIndQ_cost_le S .v1 B _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (h1.trans hOnLeB) (h2.trans hOnLeB) (h3.trans hOnLeB) (h4.trans hOnLeB)
        (h5.trans hOnLeB) (h6.trans hOnLeB) (h7.trans hOnLeB) (h8.trans hOnLeB)
        (h9.trans hOnLeB) hRoLeB (h11.trans hOnLeB) (h12.trans hOnLeB)
        (h13.trans hOnLeB) (h14.trans hOnLeB)).trans ?_
      have hv1 :
          (.v1 : Expr pqAtomicOps [gdh1KeyActiveKindStateTy, (pqKeyIndCodec S).Q] _).cost = 1 := rfl
      omega
    have hFl := stepCostBudgetRAM_floor S b
    dsimp only [fgKeyInd1KeyGapDhKindAtomicProgH, B] at hH ⊢
    omega
  · exact handle1_cost_le_of_totalCost _ hpos (gdhH_totalCost_le_RAM S b)

/-- Hoisted `Auth.sig` (`a1s2H`) handler cost `≤ stepCostBudgetRAM S b` for **every** `b`. -/
theorem a1s2H_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1s2KindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hH := a1s2KindHandleH_cost_le S b
    have hFl := stepCostBudgetRAM_floor S b
    exact hH.trans (by rw [h0, Nat.zero_min]; omega)
  · exact handle1_cost_le_of_totalCost _ hpos (a1s2H_totalCost_le_RAM S b)

/-- Hoisted `Auth.gdh` (`a1g2H`) handler cost `≤ stepCostBudgetRAM S b` for **every** `b`. -/
theorem a1g2H_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (a1g2KindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hH := a1g2KindHandleH_cost_le S b
    have hFl := stepCostBudgetRAM_floor S b
    exact hH.trans (by rw [h0, Nat.zero_min]; omega)
  · exact handle1_cost_le_of_totalCost _ hpos (a1g2H_totalCost_le_RAM S b)

/-- Hoisted `Auth.shcr` handler costs `≤ stepCostBudgetRAM S b` for **every** `b` (incl. `q = 0`). -/
theorem shcrAH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    max (shcrAuth1KeyKindProgH S b).handlePre.cost (shcrAuth1KeyKindProgH S b).handlePost.cost ≤
      stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hPre :=
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH.shcrKindHandlePreC_cost_le
        S (AuthKindFuels.ofBudget S b)
    have hPost :=
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrPostH.shcrKindHandlePostC_cost_le
        S (AuthKindFuels.ofBudget S b)
    have hBits := ofBudget_bits_K_cap_le S b
    have hKon := ofBudget_K_on_le S b
    have hKro := AuthKindFuels.K_ro_le_q_total S b
    have hMdh := Nat.min_le_left (AuthKindFuels.ofBudget S b).K_on S.N_dh
    have hFl := stepCostBudgetRAM_floor S b
    change max (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.shcrKindHandlePreC
        S (AuthKindFuels.ofBudget S b)).cost
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.shcrKindHandlePostC
        S (AuthKindFuels.ofBudget S b)).cost ≤ _
    omega
  · exact handle2_cost_le_of_totalCost _ hpos (shcrH_totalCost_le_RAM S b)

/-- Hoisted `Auth.ck` handler cost `≤ stepCostBudgetRAM S b` for **every** `b`. -/
theorem ckH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfCk1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hH := prfCkKindHandleC_cost_le S (AuthKindFuels.ofBudget S b)
    have hBits := ofBudget_bits_K_cap_le S b
    have hKon := ofBudget_K_on_le S b
    have hKro := AuthKindFuels.K_ro_le_q_total S b
    have hMdh := Nat.min_le_left (AuthKindFuels.ofBudget S b).K_on S.N_dh
    have hFl := stepCostBudgetRAM_floor S b
    dsimp only [prfCk1KeyKindProgH]
    omega
  · exact handle1_cost_le_of_totalCost _ hpos (ckH_totalCost_le_RAM S b)

/-- Hoisted `Auth.mk` handler cost `≤ stepCostBudgetRAM S b` for **every** `b`. -/
theorem mkH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    (prfMsgKeys1KeyKindProgH S b).handle.cost ≤ stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hH := prfMkKindHandleC_cost_le S (AuthKindFuels.ofBudget S b)
    have hBits := ofBudget_bits_K_cap_le S b
    have hKon := ofBudget_K_on_le S b
    have hKro := AuthKindFuels.K_ro_le_q_total S b
    have hMdh := Nat.min_le_left (AuthKindFuels.ofBudget S b).K_on S.N_dh
    have hFl := stepCostBudgetRAM_floor S b
    dsimp only [prfMsgKeys1KeyKindProgH]
    omega
  · exact handle1_cost_le_of_totalCost _ hpos (mkH_totalCost_le_RAM S b)

/-- Hoisted `Auth.cpa` handler costs `≤ stepCostBudgetRAM S b` for **every** `b` (incl. `q = 0`). -/
theorem cpaH_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    max (aeadCpa1KeyKindProgH S b).handlePre.cost (aeadCpa1KeyKindProgH S b).handlePost.cost ≤
      stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hPre :=
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH.cpaKindHandlePreC_cost_le
        S (AuthKindFuels.ofBudget S b)
    have hPost :=
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH.cpaKindHandlePostC_cost_le
        S (AuthKindFuels.ofBudget S b)
    have hBits := ofBudget_bits_K_cap_le S b
    have hKon := ofBudget_K_on_le S b
    have hKro := AuthKindFuels.K_ro_le_q_total S b
    have hMdh := Nat.min_le_left (AuthKindFuels.ofBudget S b).K_on S.N_dh
    have hMs := Nat.min_le_left (AuthKindFuels.ofBudget S b).K_on S.N_sess_tot
    have hFl := stepCostBudgetRAM_floor S b
    change max (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.cpaKindHandlePreC
        S (AuthKindFuels.ofBudget S b)).cost
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH.cpaKindHandlePostC
        S (AuthKindFuels.ofBudget S b)).cost ≤ _
    omega
  · exact handle2_cost_le_of_totalCost _ hpos (cpaH_totalCost_le_RAM S b)

/-- Hoisted `Auth.int` (`hmH`) handler cost `≤ 2 * stepCostBudgetRAM S b` for **every** `b`. -/
theorem hmH_handleCost_le_two_RAM (S : Setup) (b : QueryBudget) :
    (prfHmac1KeyKindProgH S b).handle.cost ≤ 2 * stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hH := prfHmacKindHandleC_cost_le S (AuthKindFuels.ofBudget S b)
    have hBits := ofBudget_bits_K_cap_le S b
    have hKon := ofBudget_K_on_le S b
    have hKro := AuthKindFuels.K_ro_le_q_total S b
    have hMdh := Nat.min_le_left (AuthKindFuels.ofBudget S b).K_on S.N_dh
    have hMs := Nat.min_le_left (AuthKindFuels.ofBudget S b).K_on S.N_sess_tot
    have hFl := stepCostBudgetRAM_floor S b
    dsimp only [prfHmac1KeyKindProgH]
    omega
  · exact le_trans (handle1_cost_le_of_totalCost _ hpos (hmH_totalCost_le_RAM S b)) (by omega)

/-! ## 4. Concrete `canonKeyIndNatFuels` & `canonAuthNatFuels` + Generic `natRC`/`natRC2` Fuel Closers -/

/-- Per-arm `(cFix, cOn, cOff)` nominal DSL split-cost numbers (matching `PqCanonSplitCosts`). -/
structure ArmSplitNums where
  cFix : ℕ
  cOn : ℕ
  cOff : ℕ

/-- Per-arm 1-stage split-cost certificate on the underlying hoisted DSL reduction `R`. -/
structure ArmSplit1OK {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (counts : Fin 2 → ℕ) (cSplit : ℕ) (s : ArmSplitNums) : Prop where
  fix_le : R.init.cost + R.finish.cost ≤ s.cFix
  split_le : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ cSplit

/-- Per-arm 2-stage split-cost certificate on the underlying hoisted DSL reduction `R`. -/
structure ArmSplit2OK {κ : Type} {G : OracleSpec κ} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (counts : Fin 2 → ℕ) (cSplit : ℕ) (s : ArmSplitNums) : Prop where
  fix_le : R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost ≤ s.cFix
  split_le : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ cSplit

/-- Bundled nominal split-cost triples for the 3 `KeyInd` arms. -/
structure KeyIndSplitNums where
  sig : ArmSplitNums
  gdh : ArmSplitNums
  shcr : ArmSplitNums

/-- Bundled nominal split-cost triples for the 7 `Auth` arms. -/
structure AuthSplitNums where
  sig : ArmSplitNums
  shcr : ArmSplitNums
  gdh : ArmSplitNums
  ck : ArmSplitNums
  msgk : ArmSplitNums
  cpa : ArmSplitNums
  int : ArmSplitNums

/-- Split-cost validity predicate across the 3 hoisted `KeyInd` arms. -/
structure KeyIndSplitOK (S : Setup) (b : QueryBudget) (N : KeyIndSplitNums) : Prop where
  sig : ArmSplit1OK (sigKeyInd1KeyKindAtomicProgH S b) (keyIndKindCounts b)
    (stepCostBudgetSplitRAM S b b.q_ro) N.sig
  gdh : ArmSplit1OK (fgKeyInd1KeyGapDhKindAtomicProgH S b) (keyIndKindCounts b)
    (stepCostBudgetSplitRAM S b b.q_ro) N.gdh
  shcr : ArmSplit2OK (shcrKeyInd1KeyKindAtomicProgH S b) (keyIndKindCounts b)
    (stepCostBudgetSplitRAM S b b.q_ro) N.shcr

/-- Split-cost validity predicate across the 7 hoisted `Auth` arms. -/
structure AuthSplitOK (S : Setup) (b : QueryBudget) (N : AuthSplitNums) : Prop where
  sig : ArmSplit1OK (a1s2KindProgH S b) (authKindCounts b)
    (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.sig
  shcr : ArmSplit2OK (shcrAuth1KeyKindProgH S b) (authKindCounts b)
    (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.shcr
  gdh : ArmSplit1OK (a1g2KindProgH S b) (authKindCounts b)
    (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.gdh
  ck : ArmSplit1OK (prfCk1KeyKindProgH S b) (authKindCounts b)
    (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.ck
  msgk : ArmSplit1OK (prfMsgKeys1KeyKindProgH S b) (authKindCounts b)
    (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.msgk
  cpa : ArmSplit2OK (aeadCpa1KeyKindProgH S b) (authKindCounts b)
    (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.cpa
  int : ArmSplit1OK (prfHmac1KeyKindProgH S b) (authKindCounts b)
    (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.int

/-- Canonical per-kind `[k_online, k_offline]` fuel list (`0` = online, `1` = offline RO). -/
@[expose] def pqCanonKindList (mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) : List ℕ :=
  [mult * s.cOn + 4000000000 * (mOn + 1) + kSl0 * (n + 1) + constOn,
   mult * s.cOff + 400000000 + kSl1 * (n + 1) + 400000]

/-- Scoped per-kind `[k_online, k_offline]` fuel list (`0` = online, `1` = offline RO) for
`canonAuthNatFuels.{sigKs, gdhKs}` ONLY, adding `+ 160000000 * mOn` (`0 * n`) to `kind = 1`
offline RO fuel (absorbed by `C3 = 2 ^ 13 * M_off * M_on` in `stepCostBudgetSplitRAM_decomp_offOn`)
while leaving `pqCanonKindList` and all other 8 arms untouched. -/
@[expose] def pqCanonKindListOffOn (mult mOn n kSl0 kSl1 constOn : ℕ)
    (s : ArmSplitNums) : List ℕ :=
  [mult * s.cOn + 4000000000 * (mOn + 1) + kSl0 * (n + 1) + constOn,
   mult * s.cOff + 160000000 * mOn + 400000000 + kSl1 * (n + 1) + 400000]

/-- **`w = 64`- & `w = 192`-satisfiable `KeyIndNatFuels`** for `(b, n)` and nominal split triples
`N` (`mult = 8120`, `xInit = 1B`, 1-stage `tSF = 100 * (nIO + 1) + 40M`, 2-stage
`tSC = tSF = 30 * (nIO + 1) + 40M`). -/
@[expose] def canonKeyIndNatFuels (b : QueryBudget) (n : ℕ) (N : KeyIndSplitNums) :
    KeyIndNatFuels :=
  let nIO := keyIndNIO n
  let mOn := keyIndKindCounts b 0
  let mOff := keyIndKindCounts b 1
  let xOn := 4000000000 * (b.q_total + 1) + 150 * (n + 1)
  let tDFix := 70 * (nIO + 1) + 30000
  let tDS := 70 * (n + 1) + 30000
  let tSS := 26 * (n + 1) + 120000000
  let tSF1 := 100 * (nIO + 1) + 40000000
  let tSF2 := 30 * (nIO + 1) + 40000000
  let cOnK := 240050000
  { sigXI := 1000000000, sigXS := xOn,
    sigXF := 1000000000 + 500000000 * (mOn * (mOn + 1)),
    sigTDI := tDFix, sigTSI := 10000, sigTDS := tDS, sigTSS := tSS,
    sigTDF := tDFix, sigTSF := tSF1,
    sigKs := pqCanonKindList 8120 mOn n 280 100 cOnK N.sig,
    gdhXI := 1000000000, gdhXS := xOn,
    gdhXF := 1000000000 + 500000000 * (mOn * (mOn + 1)) + 50000000 * mOff,
    gdhTDI := tDFix, gdhTSI := 10000, gdhTDS := tDS, gdhTSS := tSS,
    gdhTDF := tDFix, gdhTSF := tSF1,
    gdhKs := pqCanonKindList 8120 mOn n 280 100 cOnK N.gdh,
    shcrXI := 5 * (nIO + 1) + 1000000000, shcrXP := xOn, shcrXC := 1000000000,
    shcrXR := 50 * (nIO + 1) + 1700000000 + 800000000 * mOn, shcrXO := xOn,
    shcrXF := 1000000000 + 200000000 * mOn + 60 * ((mOn + 1) * (n + 1)),
    shcrTDI := tDFix, shcrTSI := 10000, shcrTDP := tDS, shcrTSP := tSS,
    shcrTDC := 30000, shcrTSC := tSF2, shcrTDR := tDFix,
    shcrTSR := 26 * (nIO + 1) + 120000000,
    shcrTDO := tDS, shcrTSO := tSS, shcrTDF := tDFix, shcrTSF := tSF2,
    shcrKsPre := pqCanonKindList 8120 mOn n 280 100 cOnK N.shcr,
    shcrKsPost := pqCanonKindList 8120 mOn n 280 100 cOnK N.shcr }

/-- **`w = 64`- & `w = 192`-satisfiable `AuthNatFuels`** for `(b, n)` and nominal split triples `N`
(`xInit = 1B`, `tSS = 26 * (n + 1) + 3.4B`, `tSR = 26 * (nIO + 1) + 3.4B`, 1-stage
`tSF = 100 * (nIO + 1) + 40M`, 2-stage `tSC = tSF = 30 * (nIO + 1) + 40M`). -/
@[expose] def canonAuthNatFuels (b : QueryBudget) (n : ℕ) (N : AuthSplitNums) :
    AuthNatFuels :=
  let nIO := authNIO n
  let mOn := authKindCounts b 0
  let mOff := authKindCounts b 1
  let xOn := 4000000000 * (b.q_total + 1) + 150 * (n + 1)
  let xFin1 := 1000000000 + 500000000 * (mOn * (mOn + 1))
  let tDFix := 70 * (nIO + 1) + 30000
  let tDS := 70 * (n + 1) + 30000
  let tSS := 26 * (n + 1) + 3400000000
  let tSR := 26 * (nIO + 1) + 3400000000
  let tSF1 := 100 * (nIO + 1) + 40000000
  let tSF2 := 30 * (nIO + 1) + 40000000
  let cOnA := 6800050000
  { sigXI := 1000000000, sigXS := xOn, sigXF := xFin1,
    sigTDI := tDFix, sigTSI := 10000, sigTDS := tDS, sigTSS := tSS,
    sigTDF := tDFix, sigTSF := tSF1,
    sigKs := pqCanonKindListOffOn 10850 mOn n 280 100 cOnA N.sig,
    shcrXI := 1000000000, shcrXP := xOn, shcrXC := 1000000000,
    shcrXR := 55 * (nIO + 1) + 1700000000 + 8800000000 * min mOn 1 + 50000000 * mOn +
      20000000 * mOff,
    shcrXO := xOn,
    shcrXF := xFin1 + 60 * ((mOn + 1) * (n + 1)),
    shcrTDI := tDFix, shcrTSI := 10000, shcrTDP := tDS, shcrTSP := tSS,
    shcrTDC := 30000, shcrTSC := tSF2, shcrTDR := tDFix, shcrTSR := tSR,
    shcrTDO := tDS, shcrTSO := tSS, shcrTDF := tDFix, shcrTSF := tSF2,
    shcrKsPre := pqCanonKindList 10850 mOn n 280 100 cOnA N.shcr,
    shcrKsPost := pqCanonKindList 10850 mOn n 280 100 cOnA N.shcr,
    gdhXI := 1000000000, gdhXS := xOn, gdhXF := xFin1 + 50000000 * mOff,
    gdhTDI := tDFix, gdhTSI := 10000, gdhTDS := tDS, gdhTSS := tSS,
    gdhTDF := tDFix, gdhTSF := tSF1,
    gdhKs := pqCanonKindListOffOn 10850 mOn n 280 100 cOnA N.gdh,
    ckXI := 1000000000, ckXS := xOn, ckXF := xFin1,
    ckTDI := tDFix, ckTSI := 10000, ckTDS := tDS, ckTSS := tSS,
    ckTDF := tDFix, ckTSF := tSF1,
    ckKs := pqCanonKindList 10850 mOn n 280 100 cOnA N.ck,
    mkXI := 1000000000, mkXS := xOn, mkXF := xFin1,
    mkTDI := tDFix, mkTSI := 10000, mkTDS := tDS, mkTSS := tSS,
    mkTDF := tDFix, mkTSF := tSF1,
    mkKs := pqCanonKindList 10850 mOn n 280 100 cOnA N.msgk,
    cpaXI := 1000000000, cpaXP := xOn, cpaXC := 1000000000,
    cpaXR := 55 * (nIO + 1) + 1700000000, cpaXO := xOn,
    cpaXF := xFin1 + 60 * ((mOn + 1) * (n + 1)),
    cpaTDI := tDFix, cpaTSI := 10000, cpaTDP := tDS, cpaTSP := tSS,
    cpaTDC := 30000, cpaTSC := tSF2, cpaTDR := tDFix, cpaTSR := tSR,
    cpaTDO := tDS, cpaTSO := tSS, cpaTDF := tDFix, cpaTSF := tSF2,
    cpaKsPre := pqCanonKindList 10850 mOn n 280 100 cOnA N.cpa,
    cpaKsPost := pqCanonKindList 10850 mOn n 280 100 cOnA N.cpa,
    intXI := 1000000000, intXS := xOn, intXF := xFin1,
    intTDI := tDFix, intTSI := 10000, intTDS := tDS, intTSS := tSS,
    intTDF := tDFix, intTSF := tSF1,
    intKs := pqCanonKindList 10850 mOn n 280 100 cOnA N.int }

/-! ### Generic `omega`-free arithmetic closers for 1-stage (`natRC`) and 2-stage (`natRC2`) -/

private theorem io_linear_bound {q n nIO kQ kF : ℕ} (hn : n ≤ nIO) (hk : kQ ≤ 500) (hf : kF ≤ 500) :
    kF * (nIO + 1) + q * (kQ * (n + 1)) ≤ 500 * ((q + 1) * (nIO + 1)) := by
  have h1 : q * (kQ * (n + 1)) ≤ q * (500 * (nIO + 1)) :=
    Nat.mul_le_mul_left q (Nat.mul_le_mul hk (Nat.add_le_add_right hn 1))
  have h2 : kF * (nIO + 1) ≤ 500 * (nIO + 1) := Nat.mul_le_mul_right _ hf
  have hsum := Nat.add_le_add h2 h1
  have e : 500 * (nIO + 1) + q * (500 * (nIO + 1)) = 500 * ((q + 1) * (nIO + 1)) := by ring
  rwa [e] at hsum

private theorem io_split_bound {q n nIO c0 c1 k0 k1 kF : ℕ} (hn : n ≤ nIO)
    (hc0 : c0 ≤ q) (hc1 : c1 ≤ q) (hk : k0 + k1 ≤ 500) (hf : kF ≤ 500) :
    kF * (nIO + 1) + c0 * (k0 * (n + 1)) + c1 * (k1 * (n + 1)) ≤
      500 * ((q + 1) * (nIO + 1)) := by
  have ha : c0 * (k0 * (n + 1)) ≤ q * (k0 * (nIO + 1)) :=
    Nat.mul_le_mul hc0 (Nat.mul_le_mul_left k0 (Nat.add_le_add_right hn 1))
  have hb : c1 * (k1 * (n + 1)) ≤ q * (k1 * (nIO + 1)) :=
    Nat.mul_le_mul hc1 (Nat.mul_le_mul_left k1 (Nat.add_le_add_right hn 1))
  have hab : c0 * (k0 * (n + 1)) + c1 * (k1 * (n + 1)) ≤ q * (500 * (nIO + 1)) := by
    refine le_trans (Nat.add_le_add ha hb) ?_
    have e : q * (k0 * (nIO + 1)) + q * (k1 * (nIO + 1)) = q * ((k0 + k1) * (nIO + 1)) := by ring
    rw [e]
    exact Nat.mul_le_mul_left q (Nat.mul_le_mul_right (nIO + 1) hk)
  have hf' : kF * (nIO + 1) ≤ 500 * (nIO + 1) := Nat.mul_le_mul_right _ hf
  have e2 : 500 * (nIO + 1) + q * (500 * (nIO + 1)) = 500 * ((q + 1) * (nIO + 1)) := by ring
  rw [Nat.add_assoc, ← e2]
  exact Nat.add_le_add hf' hab

private theorem quad_mono {a b : ℕ} (h : a ≤ b) : a * (a + 1) ≤ b * (b + 1) :=
  Nat.mul_le_mul h (Nat.add_le_add_right h 1)

private theorem natRC_all_fuels_ok_gen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    {w : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {hw0 : 0 < w}
    {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {FB HB : ℕ} {LX : Lay rIn} {hLX : LayW w LX} {SA : NSerI w enc regLen aIn []}
    {LQ : Lay Cd.Q} {hLQ : LayW w LQ} {SR : NSerI w enc regLen Cd.R []}
    {LB : Lay aOut} {hLB : LayW w LB} {SO : NSerI w enc regLen out []}
    (S : Setup) (b : QueryBudget) {n nIO q_off mult kSl0 kSl1 constSS constOn xFin kOff : ℕ}
    (hw64 : 64 ≤ w) (hn512 : 512 ≤ n) (hn : n ≤ nIO)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total)
    (hc0 : counts 0 ≤ b.q_total) (hc1 : counts 1 ≤ b.q_total)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 36 ≤ 500)
    (hSS : constSS ≤ 3400000000) (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) + 200000000 * counts 1)
    (s : ArmSplitNums)
    (hkOff : kOff ≤ mult * s.cOff + 160000000 * counts 0 + 400000000 + kSl1 * (n + 1) + 400000)
    (hHdl : 35 * R.handle.cost ≤ 12000 * stepCostBudgetRAM S b)
    (hTot : 35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) ≤
      12000 * stepCostBudgetRAM S b)
    (hFix : 35 * (R.init.cost + R.finish.cost) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    let P := withKindFuels
      (compileRedB 35 w E EC R
        (natRC hw0 E EC R FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
          (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
          (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
          LX hLX SA LQ hLQ SR LB hLB SO 3))
      [mult * s.cOn + 4000000000 * (counts 0 + 1) + kSl0 * (n + 1) + constOn, kOff]
    P.tStep ≤ pqCanonTUnif S b nIO ∧
    P.tInit + b.q_total * P.tStep + P.tFin ≤ pqCanonTUnif S b nIO ∧
    RAMKindBudget P w n 2 counts (pqCanonTSplit S b q_off nIO) := by
  set rc := natRC hw0 E EC R FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
    (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    LX hLX SA LQ hLQ SR LB hLB SO 3
  have hpc : rc.init.tPre = 1 + (70 * (nIO + 1) + 30000 + 5) ∧
      rc.init.tSuf = 7 + (2 + 2 * 10000) ∧ rc.init.xMax = 1000000000 ∧
      rc.step.tPre = (70 * (n + 1) + 30000) + 5 ∧
      rc.step.tSuf = 7 + (2 + 2 * (26 * (n + 1) + constSS)) ∧
      rc.step.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1) ∧
      rc.fin.tPre = 70 * (nIO + 1) + 30000 + 5 ∧
      rc.fin.tSuf = 3 + (2 + 2 * (100 * (nIO + 1) + 40000000)) ∧ rc.fin.xMax = xFin :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear_value rc
  have h2SS : 2 * constSS + 30015 ≤ 6800030015 := by omega
  have hqQuad : ∀ m c : ℕ, c ≤ 7255520000 →
      m * (4000000000 * (m + 1) + c) + 500000000 * (m * (m + 1)) ≤ 11755520000 * (m * (m + 1)) := by
    intro m c hc
    have h1 : 4000000000 * (m + 1) + c ≤ 11255520000 * (m + 1) := by
      have := le_trans hc (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)); omega
    have hm := Nat.mul_le_mul_left m h1
    have e : m * (11255520000 * (m + 1)) + 500000000 * (m * (m + 1)) = 11755520000 * (m * (m + 1)) := by ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [withKindFuels_tStep, compileRedB_tStep, hpc.2.2.2.1, hpc.2.2.2.2.1, hpc.2.2.2.2.2.1]
    have hLin := Nat.mul_le_mul_left 20000 (stepCostBudgetRAM_lin_lb S b)
    have h1 : 2 * constSS + 30015 ≤ 7755520000 * (b.q_total + 1) :=
      le_trans h2SS (le_trans (by decide : 6800030015 ≤ 7755520000)
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have hIO : 272 * (n + 1) ≤ 500 * ((b.q_total + 1) * (nIO + 1)) :=
      le_trans (Nat.mul_le_mul_left 272 (Nat.add_le_add_right hn 1))
        (le_trans (Nat.le_add_right _ _) (io_linear_bound (q := b.q_total) (kQ := 0) (kF := 272) hn (by decide) (by decide)))
    unfold pqCanonTUnif; omega
  · simp only [withKindFuels_tInit, withKindFuels_tStep, withKindFuels_tFin, compileRedB_tInit,
      compileRedB_tStep, compileRedB_tFin, hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2.1,
      hpc.2.2.2.2.1, hpc.2.2.2.2.2.1, hpc.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.1,
      hpc.2.2.2.2.2.2.2.2]
    have hDec := Nat.mul_le_mul_left 20000 (stepCostBudgetRAM_decomp_full S b)
    have hxFin_q : xFin ≤ 1000000000 + 500000000 * (b.q_total * (b.q_total + 1)) + 200000000 * b.q_total :=
      le_trans hxFin (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (quad_mono hc0)) _)
        (Nat.mul_le_mul_left _ hc1))
    have hEx1 := hqQuad b.q_total (2 * constSS + 30015) (by omega)
    have hIO := io_linear_bound (q := b.q_total) (kQ := 272) (kF := 340) hn (by decide) (by decide)
    have hDist : b.q_total * (((70 * (n + 1) + 30000) + 5) +
        (35 * R.handle.cost + (4000000000 * (b.q_total + 1) + 150 * (n + 1))) +
        (7 + (2 + 2 * (26 * (n + 1) + constSS))) + 1) =
        b.q_total * (35 * R.handle.cost) + b.q_total * (4000000000 * (b.q_total + 1) + (2 * constSS + 30015)) +
        b.q_total * (272 * (n + 1)) := by ring
    have h35 : 35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) =
        35 * R.init.cost + b.q_total * (35 * R.handle.cost) + 35 * R.finish.cost := by ring
    rw [hDist]; unfold pqCanonTUnif; linarith only [hTot, h35, hxFin_q, hEx1, hDec, hIO]
  · refine ramKindBudget_two (compileRedB 35 w E EC R rc) _ _ w n counts _ ?_
    simp only [compileRedB_tInit, compileRedB_tFin, hpc.1, hpc.2.1, hpc.2.2.1,
      hpc.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2]
    have hio := ramKindIO_le w n hw64 hn512
    have h0_io := Nat.mul_le_mul_left (counts 0) (Nat.add_le_add_left hio
      (mult * s.cOn + 4000000000 * (counts 0 + 1) + kSl0 * (n + 1) + constOn))
    have h1_io := Nat.mul_le_mul_left (counts 1) (Nat.add_le_add hkOff hio)
    have hDec := stepCostBudgetSplitRAM_decomp_offOn S b q_off
    rw [← hc0_eq, ← hc1_eq] at hDec
    have hDec20 := Nat.mul_le_mul_left 20000 hDec
    have hMultSp : mult * (s.cFix + counts 0 * s.cOn + counts 1 * s.cOff) ≤
        11000 * stepCostBudgetSplitRAM S b q_off := Nat.mul_le_mul hmult hSplit
    have hMultEq : mult * (s.cFix + counts 0 * s.cOn + counts 1 * s.cOff) =
        mult * s.cFix + counts 0 * (mult * s.cOn) + counts 1 * (mult * s.cOff) := by ring
    have hEx0 := hqQuad (counts 0) constOn (by omega)
    have hIOPart := io_split_bound (q := b.q_total) (k0 := kSl0 + 18) (k1 := kSl1 + 18) (kF := 340)
      hn hc0 hc1 (by omega) (by decide)
    have hD0 : counts 0 * ((mult * s.cOn + 4000000000 * (counts 0 + 1) + kSl0 * (n + 1) + constOn) +
        18 * (n + 1)) = counts 0 * (mult * s.cOn) + counts 0 * (4000000000 * (counts 0 + 1) + constOn) +
        counts 0 * ((kSl0 + 18) * (n + 1)) := by ring
    have hD1 : counts 1 * ((mult * s.cOff + 160000000 * counts 0 + 400000000 + kSl1 * (n + 1) + 400000) +
        18 * (n + 1)) = counts 1 * (mult * s.cOff) + 160000000 * (counts 1 * counts 0) +
        400400000 * counts 1 + counts 1 * ((kSl1 + 18) * (n + 1)) := by ring
    unfold pqCanonTSplit
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h0_io _) h1_io) _) ?_
    rw [hD0, hD1]; linarith only [hFix, hMultSp, hMultEq, hxFin, hEx0, hDec20, hIOPart,
      Nat.zero_le (counts 1 * counts 0)]

/-- **Public reusable 1-stage static fuel closer (`natRC_all_fuels_ok`)** for `natRC` +
`pqCanonKindList`, proving `tStep ≤ pqCanonTUnif`, `tInit + q * tStep + tFin ≤ pqCanonTUnif`,
and `RAMKindBudget ... (pqCanonTSplit S b q_off nIO)` across arbitrary `(xFin, constSS, constOn)`. -/
theorem natRC_all_fuels_ok {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    {w : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {hw0 : 0 < w}
    {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {FB HB : ℕ} {LX : Lay rIn} {hLX : LayW w LX} {SA : NSerI w enc regLen aIn []}
    {LQ : Lay Cd.Q} {hLQ : LayW w LQ} {SR : NSerI w enc regLen Cd.R []}
    {LB : Lay aOut} {hLB : LayW w LB} {SO : NSerI w enc regLen out []}
    (S : Setup) (b : QueryBudget) {n nIO q_off mult kSl0 kSl1 constSS constOn xFin : ℕ}
    (hw64 : 64 ≤ w) (hn512 : 512 ≤ n) (hn : n ≤ nIO)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total)
    (hc0 : counts 0 ≤ b.q_total) (hc1 : counts 1 ≤ b.q_total)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 36 ≤ 500)
    (hSS : constSS ≤ 3400000000) (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) + 200000000 * counts 1)
    (s : ArmSplitNums)
    (hHdl : 35 * R.handle.cost ≤ 12000 * stepCostBudgetRAM S b)
    (hTot : 35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) ≤
      12000 * stepCostBudgetRAM S b)
    (hFix : 35 * (R.init.cost + R.finish.cost) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    let P := withKindFuels
      (compileRedB 35 w E EC R
        (natRC hw0 E EC R FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
          (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
          (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
          LX hLX SA LQ hLQ SR LB hLB SO 3))
      (pqCanonKindList mult (counts 0) n kSl0 kSl1 constOn s)
    P.tStep ≤ pqCanonTUnif S b nIO ∧
    P.tInit + b.q_total * P.tStep + P.tFin ≤ pqCanonTUnif S b nIO ∧
    RAMKindBudget P w n 2 counts (pqCanonTSplit S b q_off nIO) :=
  natRC_all_fuels_ok_gen S b hw64 hn512 hn counts hc0_eq hc1_eq hc0 hc1 hmult hkSl hSS hOn hxFin s
    (by omega) hHdl hTot hFix hSplit

/-- **Scoped 1-stage static fuel closer (`natRC_all_fuels_ok_offOn`)** for `natRC` +
`pqCanonKindListOffOn` (`Auth.sig` and `Auth.gdh`). -/
theorem natRC_all_fuels_ok_offOn {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig}
    {w : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {hw0 : 0 < w}
    {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out}
    {FB HB : ℕ} {LX : Lay rIn} {hLX : LayW w LX} {SA : NSerI w enc regLen aIn []}
    {LQ : Lay Cd.Q} {hLQ : LayW w LQ} {SR : NSerI w enc regLen Cd.R []}
    {LB : Lay aOut} {hLB : LayW w LB} {SO : NSerI w enc regLen out []}
    (S : Setup) (b : QueryBudget) {n nIO q_off mult kSl0 kSl1 constSS constOn xFin : ℕ}
    (hw64 : 64 ≤ w) (hn512 : 512 ≤ n) (hn : n ≤ nIO)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total)
    (hc0 : counts 0 ≤ b.q_total) (hc1 : counts 1 ≤ b.q_total)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 36 ≤ 500)
    (hSS : constSS ≤ 3400000000) (hOn : constOn ≤ 6800050000)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) + 200000000 * counts 1)
    (s : ArmSplitNums)
    (hHdl : 35 * R.handle.cost ≤ 12000 * stepCostBudgetRAM S b)
    (hTot : 35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) ≤
      12000 * stepCostBudgetRAM S b)
    (hFix : 35 * (R.init.cost + R.finish.cost) ≤ mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    let P := withKindFuels
      (compileRedB 35 w E EC R
        (natRC hw0 E EC R FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
          (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
          (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
          LX hLX SA LQ hLQ SR LB hLB SO 3))
      (pqCanonKindListOffOn mult (counts 0) n kSl0 kSl1 constOn s)
    P.tStep ≤ pqCanonTUnif S b nIO ∧
    P.tInit + b.q_total * P.tStep + P.tFin ≤ pqCanonTUnif S b nIO ∧
    RAMKindBudget P w n 2 counts (pqCanonTSplit S b q_off nIO) :=
  natRC_all_fuels_ok_gen S b hw64 hn512 hn counts hc0_eq hc1_eq hc0 hc1 hmult hkSl hSS hOn hxFin s
    le_rfl hHdl hTot hFix hSplit

/-- **Generalized 2-stage static fuel closer (`natRC2_all_fuels_ok_sum`)** allowing joint
`xInit + xRes + xFin` sharing across the fixed 2-stage phases. -/
private theorem natRC2_all_fuels_ok_sum {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {w : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {hw0 : 0 < w}
    {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    {FB HB : ℕ} {LX : Lay rIn} {hLX : LayW w LX} {SA : NSerI w enc regLen aIn []}
    {LQ : Lay Cd.Q} {hLQ : LayW w LQ}
    {rSerP : NSerI w enc regLen Cd.R [true]} {chSerP : NSerI w enc regLen ch [true]}
    {LB : Lay aOut} {hLB : LayW w LB} {SC : NSerI w enc regLen ch []}
    {LY : Lay rIn2} {hLY : LayW w LY} {SR : NSerI w enc regLen Cd.R []}
    {LBY : Lay (.prod aOut rIn2)} {hLBY : LayW w LBY} {SO : NSerI w enc regLen out []}
    (S : Setup) (b : QueryBudget)
    {n nIO q_off mult kSl0 kSl1 constSS constOn xInit xRes xFin : ℕ}
    (hw64 : 64 ≤ w) (hn512 : 512 ≤ n) (hn : n ≤ nIO)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total)
    (hc0 : counts 0 ≤ b.q_total) (hc1 : counts 1 ≤ b.q_total)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500)
    (hSS : constSS ≤ 3400000000) (hOn : constOn ≤ 6800050000)
    (hxSum : xInit + xRes + xFin ≤
      1000000000 +
      (55 * (nIO + 1) + 1700000000 +
        8800000000 * min (counts 0) 1 + 50000000 * counts 0 + 20000000 * counts 1) +
      (1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
        60 * ((counts 0 + 1) * (n + 1))))
    (s : ArmSplitNums)
    (hHdl : 35 * max R.handlePre.cost R.handlePost.cost ≤ 12000 * stepCostBudgetRAM S b)
    (hTot : 35 * (R.totalCost b.q_total + R.chDone.cost) ≤ 12000 * stepCostBudgetRAM S b)
    (hFix : 35 * (R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost) ≤
      mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    let P := withKindFuels2
      (compileRed2B 35 w E EC R
        (natRC2 hw0 E EC R FB HB
          xInit (4000000000 * (b.q_total + 1) + 150 * (n + 1)) 1000000000
          xRes (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
          (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
          30000 (30 * (nIO + 1) + 40000000) (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + constSS)
          (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
          (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
          LX hLX SA LQ hLQ rSerP chSerP LB hLB SC LY hLY SR LBY hLBY SO 3))
      (pqCanonKindList mult (counts 0) n kSl0 kSl1 constOn s)
      (pqCanonKindList mult (counts 0) n kSl0 kSl1 constOn s)
    P.tPre ≤ pqCanonTUnif S b nIO ∧
    P.tPost ≤ pqCanonTUnif S b nIO ∧
    RAMTwoStageTotalTime P b.q_total (pqCanonTUnif S b nIO) ∧
    RAMKindBudget2 P w n 2 counts (pqCanonTSplit S b q_off nIO) := by
  set rc := natRC2 hw0 E EC R FB HB
    xInit (4000000000 * (b.q_total + 1) + 150 * (n + 1)) 1000000000
    xRes (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
    (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
    30000 (30 * (nIO + 1) + 40000000) (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + constSS)
    (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
    (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
    LX hLX SA LQ hLQ rSerP chSerP LB hLB SC LY hLY SR LBY hLBY SO 3
  have hpc : rc.init.tPre = 1 + (70 * (nIO + 1) + 30000 + 5) ∧
      rc.init.tSuf = 7 + (2 + 2 * 10000) ∧ rc.init.xMax = xInit ∧
      rc.pre.tPre = (70 * (n + 1) + 30000) + 5 ∧
      rc.pre.tSuf = 15 + (2 + 2 * (26 * (n + 1) + constSS)) ∧
      rc.pre.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1) ∧
      rc.cd.tPre = 30000 + 5 ∧
      rc.cd.tSuf = 4 + (2 + 2 * (30 * (nIO + 1) + 40000000)) ∧ rc.cd.xMax = 1000000000 ∧
      rc.res.tPre = 70 * (nIO + 1) + 30000 + 11 ∧
      rc.res.tSuf = 7 + (2 + 2 * (26 * (nIO + 1) + constSS)) ∧
      rc.res.xMax = xRes ∧
      rc.post.tPre = (70 * (n + 1) + 30000) + 5 ∧
      rc.post.tSuf = 7 + (2 + 2 * (26 * (n + 1) + constSS)) ∧
      rc.post.xMax = 4000000000 * (b.q_total + 1) + 150 * (n + 1) ∧
      rc.fin.tPre = 70 * (nIO + 1) + 30000 + 11 ∧
      rc.fin.tSuf = 3 + (2 + 2 * (30 * (nIO + 1) + 40000000)) ∧ rc.fin.xMax = xFin :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  clear_value rc
  have hPre : 35 * R.handlePre.cost ≤ 12000 * stepCostBudgetRAM S b :=
    le_trans (Nat.mul_le_mul_left 35 (Nat.le_max_left _ _)) hHdl
  have hPost : 35 * R.handlePost.cost ≤ 12000 * stepCostBudgetRAM S b :=
    le_trans (Nat.mul_le_mul_left 35 (Nat.le_max_right _ _)) hHdl
  have hLin := Nat.mul_le_mul_left 20000 (stepCostBudgetRAM_lin_lb S b)
  have h2SS : 2 * constSS + 30023 ≤ 6800030023 := by omega
  have h1S : 2 * constSS + 30023 ≤ 7755520000 * (b.q_total + 1) :=
    le_trans h2SS (le_trans (by decide : 6800030023 ≤ 7755520000)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hIOS : 272 * (n + 1) ≤ 500 * ((b.q_total + 1) * (nIO + 1)) :=
    le_trans (Nat.mul_le_mul_left 272 (Nat.add_le_add_right hn 1))
      (le_trans (Nat.le_add_right _ _) (io_linear_bound (q := b.q_total) (kQ := 0) (kF := 272) hn (by decide) (by decide)))
  have htPre_val : (compileRed2B 35 w E EC R rc).tPre =
      35 * R.handlePre.cost + (4000000000 * (b.q_total + 1) + (2 * constSS + 30023)) + 272 * (n + 1) := by
    rw [compileRed2B_tPre, hpc.2.2.2.1, hpc.2.2.2.2.1, hpc.2.2.2.2.2.1]; ring
  have htPost_le : (compileRed2B 35 w E EC R rc).tPost ≤
      35 * R.handlePost.cost + (4000000000 * (b.q_total + 1) + (2 * constSS + 30023)) + 272 * (n + 1) := by
    rw [compileRed2B_tPost, hpc.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpc.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (compileRed2B 35 w E EC R rc).tPre ≤ pqCanonTUnif S b nIO
    rw [htPre_val]; unfold pqCanonTUnif; linarith only [hPre, hLin, h1S, hIOS]
  · change (compileRed2B 35 w E EC R rc).tPost ≤ pqCanonTUnif S b nIO
    unfold pqCanonTUnif; linarith only [htPost_le, hPost, hLin, h1S, hIOS]
  · unfold RAMTwoStageTotalTime
    change (compileRed2B 35 w E EC R rc).tInit + (compileRed2B 35 w E EC R rc).tCD +
        (compileRed2B 35 w E EC R rc).tRes + (compileRed2B 35 w E EC R rc).tFin +
        b.q_total * max (compileRed2B 35 w E EC R rc).tPre (compileRed2B 35 w E EC R rc).tPost ≤
      pqCanonTUnif S b nIO
    have hMaxS : max (compileRed2B 35 w E EC R rc).tPre (compileRed2B 35 w E EC R rc).tPost ≤
        35 * max R.handlePre.cost R.handlePost.cost +
          (4000000000 * (b.q_total + 1) + (2 * constSS + 30023)) + 272 * (n + 1) := by
      have hml := Nat.le_max_left R.handlePre.cost R.handlePost.cost
      have hmr := Nat.le_max_right R.handlePre.cost R.handlePost.cost
      exact Nat.max_le.mpr ⟨by linarith only [htPre_val, hml], by linarith only [htPost_le, hmr]⟩
    have hqS := Nat.mul_le_mul_left b.q_total hMaxS
    simp only [compileRed2B_tInit, compileRed2B_tCD, compileRed2B_tRes, compileRed2B_tFin,
      hpc.1, hpc.2.1, hpc.2.2.1,
      hpc.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.1,
      hpc.2.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.2.2.1,
      hpc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    refine le_trans (Nat.add_le_add_left hqS _) ?_
    have hm0 : min (counts 0) 1 ≤ b.q_total := le_trans (Nat.min_le_left _ _) hc0
    have hq0 := Nat.mul_le_mul_left 500000000 (quad_mono hc0)
    have hn60 : 60 * (n + 1) ≤ 60 * (nIO + 1) := Nat.mul_le_mul_left 60 (Nat.add_le_add_right hn 1)
    have hq60 : counts 0 * (60 * (n + 1)) ≤ b.q_total * (60 * (n + 1)) := Nat.mul_le_mul_right _ hc0
    have e60 : 60 * ((counts 0 + 1) * (n + 1)) = 60 * (n + 1) + counts 0 * (60 * (n + 1)) := by ring
    have hCostSum : R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost +
        b.q_total * max R.handlePre.cost R.handlePost.cost ≤ R.totalCost b.q_total + R.chDone.cost := by
      unfold TwoStageCostedReduction.totalCost
      have hRes := Nat.le_max_right R.chDone.cost R.resume.cost
      have hH := Nat.mul_le_mul_left b.q_total
        (le_trans (Nat.le_add_right (max R.handlePre.cost R.handlePost.cost) Cd.codecCost)
          (Nat.le_max_right I.uCost _))
      omega
    have hDec := Nat.mul_le_mul_left 20000 (stepCostBudgetRAM_decomp_full S b)
    have hEx1 : b.q_total * (4000000000 * (b.q_total + 1) + (2 * constSS + 30023)) +
        500000000 * (b.q_total * (b.q_total + 1)) ≤ 11755520000 * (b.q_total * (b.q_total + 1)) := by
      have h1 : 4000000000 * (b.q_total + 1) + (2 * constSS + 30023) ≤ 11255520000 * (b.q_total + 1) := by
        have := le_trans h2SS (le_trans (by decide : 6800030023 ≤ 7255520000)
          (Nat.le_mul_of_pos_right 7255520000 (Nat.succ_pos b.q_total))); linarith only [this]
      have hm := Nat.mul_le_mul_left b.q_total h1
      have e2 : b.q_total * (11255520000 * (b.q_total + 1)) + 500000000 * (b.q_total * (b.q_total + 1)) =
          11755520000 * (b.q_total * (b.q_total + 1)) := by ring
      linarith only [hm, e2]
    have hIO := io_linear_bound (q := b.q_total) (kQ := 332) (kF := 497) hn (by decide) (by decide)
    have hDq : b.q_total * (35 * max R.handlePre.cost R.handlePost.cost +
        (4000000000 * (b.q_total + 1) + (2 * constSS + 30023)) + 272 * (n + 1)) =
        35 * (b.q_total * max R.handlePre.cost R.handlePost.cost) +
        b.q_total * (4000000000 * (b.q_total + 1) + (2 * constSS + 30023)) +
        b.q_total * (272 * (n + 1)) := by ring
    have hIOq : b.q_total * (272 * (n + 1)) + b.q_total * (60 * (n + 1)) = b.q_total * (332 * (n + 1)) := by ring
    rw [hDq]; unfold pqCanonTUnif
    linarith only [hCostSum, hTot, hxSum, hm0, hq0, hc0, hc1, hn60, hq60, e60, hDec, hEx1, hIO, hIOq, hSS]
  · refine ramKindBudget2_two (compileRed2B 35 w E EC R rc) _ _ _ _ w n counts _ ?_
    simp only [Nat.max_self, compileRed2B_tInit, compileRed2B_tCD, compileRed2B_tRes,
      compileRed2B_tFin, hpc.1, hpc.2.1, hpc.2.2.1,
      hpc.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.1,
      hpc.2.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.2.2.1,
      hpc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hpc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hpc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    have hio := ramKindIO_le w n hw64 hn512
    have h0_io := Nat.mul_le_mul_left (counts 0) (Nat.add_le_add_left hio
      (mult * s.cOn + 4000000000 * (counts 0 + 1) + kSl0 * (n + 1) + constOn))
    have h1_io := Nat.mul_le_mul_left (counts 1)
      (Nat.add_le_add_left hio (mult * s.cOff + 400000000 + kSl1 * (n + 1) + 400000))
    have hn60 : 60 * (n + 1) ≤ 60 * (nIO + 1) := Nat.mul_le_mul_left 60 (Nat.add_le_add_right hn 1)
    have e60 : 60 * ((counts 0 + 1) * (n + 1)) = 60 * (n + 1) + counts 0 * (60 * (n + 1)) := by ring
    have hMultSp : mult * (s.cFix + counts 0 * s.cOn + counts 1 * s.cOff) ≤
        11000 * stepCostBudgetSplitRAM S b q_off := Nat.mul_le_mul hmult hSplit
    have hMultEq : mult * (s.cFix + counts 0 * s.cOn + counts 1 * s.cOff) =
        mult * s.cFix + counts 0 * (mult * s.cOn) + counts 1 * (mult * s.cOff) := by ring
    have hDec := stepCostBudgetSplitRAM_decomp S b q_off
    rw [← hc0_eq, ← hc1_eq] at hDec
    have hDec21 := Nat.mul_le_mul_left 21000 hDec
    have hcOn' : counts 0 * constOn ≤ 6800050000 * counts 0 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hOn
    have hm1 : min (counts 0) 1 ≤ counts 0 := Nat.min_le_left _ _
    have h2m : 2 * counts 0 ≤ counts 0 * (counts 0 + 1) := by
      cases counts 0 with
      | zero => decide
      | succ k => rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (k + 1) (Nat.succ_le_succ (Nat.succ_pos k))
    have hIOPart := io_split_bound (q := b.q_total) (k0 := kSl0 + 78) (k1 := kSl1 + 18) (kF := 497)
      hn hc0 hc1 (by omega) (by decide)
    have hD0 : counts 0 * ((mult * s.cOn + 4000000000 * (counts 0 + 1) + kSl0 * (n + 1) + constOn) +
        18 * (n + 1)) = counts 0 * (mult * s.cOn) + 4000000000 * (counts 0 * (counts 0 + 1)) +
        counts 0 * constOn + counts 0 * ((kSl0 + 18) * (n + 1)) := by ring
    have hD1 : counts 1 * ((mult * s.cOff + 400000000 + kSl1 * (n + 1) + 400000) + 18 * (n + 1)) =
        counts 1 * (mult * s.cOff) + 400400000 * counts 1 + counts 1 * ((kSl1 + 18) * (n + 1)) := by ring
    have hD0' : counts 0 * ((kSl0 + 18) * (n + 1)) + counts 0 * (60 * (n + 1)) =
        counts 0 * ((kSl0 + 78) * (n + 1)) := by ring
    unfold pqCanonTSplit
    refine le_trans (Nat.add_le_add (Nat.add_le_add_left h0_io _) h1_io) ?_
    rw [hD0, hD1]
    linarith only [hFix, hMultSp, hMultEq, hxSum, hn60, e60, hDec21, hcOn', hm1, h2m, hIOPart, hD0', hSS,
      Nat.zero_le (counts 0 * (counts 0 + 1))]

/-- **Public reusable 2-stage static fuel closer (`natRC2_all_fuels_ok`)** for `natRC2` +
`pqCanonKindList`, proving `tPre ≤ pqCanonTUnif`, `tPost ≤ pqCanonTUnif`,
`RAMTwoStageTotalTime ... (pqCanonTUnif S b nIO)`, and
`RAMKindBudget2 ... (pqCanonTSplit S b q_off nIO)` across arbitrary `(xFin, constSS, constOn)`. -/
theorem natRC2_all_fuels_ok {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {w : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool} {hw0 : 0 < w}
    {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out}
    {FB HB : ℕ} {LX : Lay rIn} {hLX : LayW w LX} {SA : NSerI w enc regLen aIn []}
    {LQ : Lay Cd.Q} {hLQ : LayW w LQ}
    {rSerP : NSerI w enc regLen Cd.R [true]} {chSerP : NSerI w enc regLen ch [true]}
    {LB : Lay aOut} {hLB : LayW w LB} {SC : NSerI w enc regLen ch []}
    {LY : Lay rIn2} {hLY : LayW w LY} {SR : NSerI w enc regLen Cd.R []}
    {LBY : Lay (.prod aOut rIn2)} {hLBY : LayW w LBY} {SO : NSerI w enc regLen out []}
    (S : Setup) (b : QueryBudget) {n nIO q_off mult kSl0 kSl1 constSS constOn xRes xFin : ℕ}
    (hw64 : 64 ≤ w) (hn512 : 512 ≤ n) (hn : n ≤ nIO)
    (counts : Fin 2 → ℕ) (hc0_eq : counts 0 = min b.q_on b.q_total)
    (hc1_eq : counts 1 = min q_off b.q_total)
    (hc0 : counts 0 ≤ b.q_total) (hc1 : counts 1 ≤ b.q_total)
    (hmult : mult ≤ 11000) (hkSl : kSl0 + kSl1 + 96 ≤ 500)
    (hSS : constSS ≤ 3400000000) (hOn : constOn ≤ 6800050000)
    (hxRes : xRes ≤ 55 * (nIO + 1) + 1700000000 +
      8800000000 * min (counts 0) 1 + 50000000 * counts 0 + 20000000 * counts 1)
    (hxFin : xFin ≤ 1000000000 + 500000000 * (counts 0 * (counts 0 + 1)) +
      60 * ((counts 0 + 1) * (n + 1)))
    (s : ArmSplitNums)
    (hHdl : 35 * max R.handlePre.cost R.handlePost.cost ≤ 12000 * stepCostBudgetRAM S b)
    (hTot : 35 * (R.totalCost b.q_total + R.chDone.cost) ≤ 12000 * stepCostBudgetRAM S b)
    (hFix : 35 * (R.init.cost + R.chDone.cost + R.resume.cost + R.finish.cost) ≤
      mult * s.cFix + 200000000)
    (hSplit : s.cFix + counts 0 * s.cOn + counts 1 * s.cOff ≤ stepCostBudgetSplitRAM S b q_off) :
    let P := withKindFuels2
      (compileRed2B 35 w E EC R
        (natRC2 hw0 E EC R FB HB
          1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) 1000000000
          xRes (4000000000 * (b.q_total + 1) + 150 * (n + 1)) xFin
          (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
          30000 (30 * (nIO + 1) + 40000000) (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + constSS)
          (70 * (n + 1) + 30000) (26 * (n + 1) + constSS)
          (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
          LX hLX SA LQ hLQ rSerP chSerP LB hLB SC LY hLY SR LBY hLBY SO 3))
      (pqCanonKindList mult (counts 0) n kSl0 kSl1 constOn s)
      (pqCanonKindList mult (counts 0) n kSl0 kSl1 constOn s)
    P.tPre ≤ pqCanonTUnif S b nIO ∧
    P.tPost ≤ pqCanonTUnif S b nIO ∧
    RAMTwoStageTotalTime P b.q_total (pqCanonTUnif S b nIO) ∧
    RAMKindBudget2 P w n 2 counts (pqCanonTSplit S b q_off nIO) :=
  natRC2_all_fuels_ok_sum S b hw64 hn512 hn counts hc0_eq hc1_eq hc0 hc1 hmult hkSl hSS hOn
    (Nat.add_le_add (Nat.add_le_add_left hxRes 1000000000) hxFin) s hHdl hTot hFix hSplit

/-! ## 5. All 33 Static Fuel Obligations Proved + Reduced `CanonArm{1,2}ExecOK` & Abstract Bridges -/

private theorem totalCost1_sum_le {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec Sg G}
    {rIn aIn aOut out : Ty Sg}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    R.init.cost + q * R.handle.cost + R.finish.cost ≤ R.totalCost q := by
  unfold CostedReduction.totalCost
  have h : q * R.handle.cost ≤ q * max I.uCost (R.handle.cost + Cd.codecCost) :=
    Nat.mul_le_mul_left q (le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _))
  omega

/-- **Reduced 1-stage arm execution package (`CanonArm1ExecOK`):** all 3 static fuel fields
(`tStep_le`, `total_le`, `kind_le`) of `CanonArm1PhaseOK` have been discharged; only `chain_halts`,
`honestResp`, and `queryCaps` remain. -/
structure CanonArm1ExecOK {ι ιW ιT In Out : Type} {G : OracleSpec ι}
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
  chain_halts :
    RAMHandleChainHaltsByKind wire R w RAMMacros.none 2 b.q_total counts
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQFix S b q_off) n nIO
      (min (pqCanonTUnif S b nIO) (pqCanonTSplit S b q_off nIO) + nIO + 2) ansW
  honestResp :
    RAMHandleChainHonestResp wire R w RAMMacros.none 2 b.q_total counts n honestIn honestW
  queryCaps :
    ∀ (x : In), honestIn x → (wire.cIn.encode x).length ≤ nIO →
    ∀ (oa : OracleComp (unifSpec + G) Bool),
      AdvGameBounded wire.game b.q_total counts n oa →
      advOK oa →
      ∀ j : Fin numClasses,
        IsQueryBoundP
          (simulateQ (MainSecurity.restrictAnsAt (spec := W) ansW)
            (R.evalKernel w RAMMacros.none wire (fun _ => oa) x b.q_total))
          (fun q => liftChalPred (W := MainSecurity.specAnsAt W ansW) (ps j) q = true)
          (caps j)

/-- **Reduced 2-stage arm execution package (`CanonArm2ExecOK`):** all 4 static fuel fields
(`tPre_le`, `tPost_le`, `total_le`, `kind_le`) of `CanonArm2PhaseOK` have been discharged; only
`chain_halts`, `honestResp`, and `queryCaps` remain. -/
structure CanonArm2ExecOK {ι ιT In₁ Ch In₂ Out : Type} {G : OracleSpec ι}
    {T : OracleSpec ιT} [BitCodec G.Domain] [∀ t : G.Domain, BitCodec (G.Range t)]
    (S : Setup) (b : QueryBudget) (w n nIO q_off : ℕ) (counts : Fin 2 → ℕ)
    (honestIn₁ : In₁ → Prop) (honestIn₂ : Ch → In₂ → Prop)
    (q_prim : ℕ) (wire : TwoStageWireSpec G primSpec primSpec T In₁ Ch In₂ Unit Bool Out)
    (R : TwoStageRAMTransducer) (chOK : Ch → Prop := fun _ => True)
    (advOK : OracleComp (unifSpec + G) Bool → Prop := fun _ => True) : Prop where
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
        (simulateQ (MainSecurity.restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
          let (_, mid) ← R.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ b.q_total
          R.eval2Kernel w RAMMacros.none wire mid x₂ b.q_total)
        (fun q => q.isRight = true)
        q_prim

/-! ### 5a. All 10 `KeyInd` static fuel obligations (`3 × 3 + 1 = 10` fields) -/

private theorem arm1_cost_triples {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {S : Setup} {b : QueryBudget}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    {origInit origHdl origFin origTot cFix K mult cClamp cHdlMult : ℕ}
    (hK : 35 * K ≤ mult) (hKM : 35 * K * cHdlMult ≤ 12000) (hK35 : 35 * K ≤ 10850)
    (hC : 35 * K * cClamp ≤ 200000000)
    (hi : R.init.cost ≤ K * (origInit + cClamp)) (hh : R.handle.cost ≤ K * origHdl)
    (hf : R.finish.cost ≤ K * origFin)
    (hSum : origInit + b.q_total * origHdl + origFin ≤ origTot)
    (hHdl0 : origHdl ≤ cHdlMult * stepCostBudgetRAM S b)
    (hTot0 : origTot ≤ stepCostBudgetRAM S b) (hFix0 : origInit + origFin ≤ cFix) :
    35 * R.handle.cost ≤ 12000 * stepCostBudgetRAM S b ∧
    35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) ≤ 12000 * stepCostBudgetRAM S b ∧
    35 * (R.init.cost + R.finish.cost) ≤ mult * cFix + 200000000 := by
  have hFl := stepCostBudgetRAM_floor S b
  have hqH : b.q_total * R.handle.cost ≤ K * (b.q_total * origHdl) := by
    have := Nat.mul_le_mul_left b.q_total hh; rwa [Nat.mul_left_comm] at this
  have h1 : 35 * R.handle.cost ≤ (35 * K * cHdlMult) * stepCostBudgetRAM S b := by
    calc 35 * R.handle.cost ≤ 35 * (K * origHdl) := Nat.mul_le_mul_left 35 hh
      _ ≤ 35 * (K * (cHdlMult * stepCostBudgetRAM S b)) :=
          Nat.mul_le_mul_left 35 (Nat.mul_le_mul_left K hHdl0)
      _ = (35 * K * cHdlMult) * stepCostBudgetRAM S b := by ring
  have h2 : 35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost) ≤
      (35 * K) * stepCostBudgetRAM S b + 35 * K * cClamp := by
    have ha : R.init.cost + b.q_total * R.handle.cost + R.finish.cost ≤ K * origTot + K * cClamp := by
      have hm := Nat.mul_le_mul_left K hSum
      have e : K * (origInit + b.q_total * origHdl + origFin) =
          K * origInit + K * (b.q_total * origHdl) + K * origFin := by ring
      have e2 : K * (origInit + cClamp) = K * origInit + K * cClamp := by ring
      omega
    calc 35 * (R.init.cost + b.q_total * R.handle.cost + R.finish.cost)
        ≤ 35 * (K * origTot + K * cClamp) := Nat.mul_le_mul_left 35 ha
      _ ≤ 35 * (K * stepCostBudgetRAM S b + K * cClamp) :=
          Nat.mul_le_mul_left 35 (Nat.add_le_add_right (Nat.mul_le_mul_left K hTot0) _)
      _ = (35 * K) * stepCostBudgetRAM S b + 35 * K * cClamp := by ring
  have h3 : 35 * (R.init.cost + R.finish.cost) ≤ (35 * K) * cFix + 35 * K * cClamp := by
    have ha : R.init.cost + R.finish.cost ≤ K * cFix + K * cClamp := by
      have hm := Nat.mul_le_mul_left K hFix0
      have e : K * (origInit + origFin) = K * origInit + K * origFin := by ring
      have e2 : K * (origInit + cClamp) = K * origInit + K * cClamp := by ring
      omega
    calc 35 * (R.init.cost + R.finish.cost) ≤ 35 * (K * cFix + K * cClamp) := Nat.mul_le_mul_left 35 ha
      _ = (35 * K) * cFix + 35 * K * cClamp := by ring
  exact ⟨le_trans h1 (Nat.mul_le_mul_right _ hKM),
    le_trans h2 (by have := Nat.mul_le_mul_right (stepCostBudgetRAM S b) hK35; omega),
    le_trans h3 (Nat.add_le_add (Nat.mul_le_mul_right cFix hK) hC)⟩

theorem ki_sig_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n)
    (N : KeyIndSplitNums) (hSp : ArmSplit1OK (sigKeyInd1KeyKindAtomicProgH S b)
      (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N.sig) :
    let R := (keyIndPqMFRedsOf S b hs.1.1 n (canonKeyIndNatFuels b n N)).sig
    R.tStep ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    RAMKindBudget R w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold ramWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := keyIndKindCounts_le_q_total b
  have hT := sigKH_toAuth_inRange S b
  have hTc : RedQueriesIn (AuthSigDdhTagInRange tightWidths)
      (pqSigDdhToAuthR (PqCanonClampIn.clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))) := by
    rw [PqCanonClampIn.pqSigDdhToAuthR_clampIn1]; exact PqCanonClampIn.redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (sigKeyInd1KeyKindAtomicProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost (_root_.SignalPqxdh.Costed.PB 32) ≤ 10000 := by decide
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonKiSigR S b w (by have := hs.1.1; omega)) (K := 55) (mult := 8120)
    (cClamp := 10004) (cHdlMult := 1) (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [canonKiSigR, reSampR]; rw [cost_reSampC]
        have hi := canonKiAuthSigDdhC_cost_le _ hTc.init
        dsimp only [canonAuthSigDdhR, mapQueryRed, canonAuthSigDdhC, pqSigDdhToAuthR,
          PqCanonClampIn.clampIn1] at hi ⊢; omega)
    (by dsimp only [canonKiSigR, reSampR]; rw [cost_reSampC]; exact canonKiAuthSigDdhC_cost_le _ hT.handle)
    (by dsimp only [canonKiSigR, reSampR]; rw [cost_reSampC]; exact canonKiAuthSigDdhC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using sigKH_handleCost_le_RAM S b)
    (sigH_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [keyIndPqMFRedsOf, canonKiSigNatRCG, canonKeyIndNatFuels]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (keyIndNIO_ge_n n) (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    N.sig hHdl hTot hFix hSp.split_le

theorem ki_gdh_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n)
    (N : KeyIndSplitNums) (hSp : ArmSplit1OK (fgKeyInd1KeyGapDhKindAtomicProgH S b)
      (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N.gdh) :
    let R := (keyIndPqMFRedsOf S b hs.1.1 n (canonKeyIndNatFuels b n N)).gdh
    R.tStep ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    RAMKindBudget R w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold ramWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := keyIndKindCounts_le_q_total b
  have hT := gdhKH_toAuth_inRange S b
  have hTc : RedQueriesIn (AuthSigDdhTagInRange tightWidths)
      (pqSigDdhToAuthR (PqCanonClampIn.clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))) := by
    rw [PqCanonClampIn.pqSigDdhToAuthR_clampIn1]; exact PqCanonClampIn.redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (fgKeyInd1KeyGapDhKindAtomicProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost
      (.prod (_root_.SignalPqxdh.Costed.PB 32) (_root_.SignalPqxdh.Costed.PB 32)) ≤ 10000 := by decide
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonKiGdhR S b w (by have := hs.1.1; omega)) (K := 55) (mult := 8120)
    (cClamp := 10004) (cHdlMult := 1) (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [canonKiGdhR, reSampR]; rw [cost_reSampC]
        have hi := canonKiAuthSigDdhC_cost_le _ hTc.init
        dsimp only [canonAuthSigDdhR, mapQueryRed, canonAuthSigDdhC, pqSigDdhToAuthR,
          PqCanonClampIn.clampIn1] at hi ⊢; omega)
    (by dsimp only [canonKiGdhR, reSampR]; rw [cost_reSampC]; exact canonKiAuthSigDdhC_cost_le _ hT.handle)
    (by dsimp only [canonKiGdhR, reSampR]; rw [cost_reSampC]; exact canonKiAuthSigDdhC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using gdhKH_handleCost_le_RAM S b)
    (gdhH_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [keyIndPqMFRedsOf, canonKiGdhNatRCG, canonKeyIndNatFuels]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (keyIndNIO_ge_n n) (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
    N.gdh hHdl hTot hFix hSp.split_le

private theorem stepCostBudgetRAM_one_le_five (S : Setup) {b b' : QueryBudget} (h0 : b.q_total = 0)
    (h1 : b'.q_total = 1) : stepCostBudgetRAM S b' ≤ 5 * stepCostBudgetRAM S b := by
  unfold stepCostBudgetRAM; dsimp only
  have hL : 587776 ≤ 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32) := by decide
  generalize 2 ^ 16 + 64 * ((authMaxWireLen : ℕ) - 32) = L at hL ⊢
  rw [h0, h1, Nat.zero_min, Nat.zero_min]
  have ha : min 1 S.N_dh ≤ 1 := Nat.min_le_left _ _
  have hb : min 1 S.N_sess_tot ≤ 1 := Nat.min_le_left _ _
  generalize min 1 S.N_dh = a at ha ⊢; generalize min 1 S.N_sess_tot = d at hb ⊢
  generalize Nat.log 2 S.N_dh = l1; generalize Nat.log 2 S.N_sess_tot = l2
  interval_cases a <;> interval_cases d <;> ring_nf <;> omega

private theorem shcrKH_handleCost_le_five_RAM (S : Setup) (b : QueryBudget) :
    max (shcrKeyInd1KeyKindAtomicProgH S b).handlePre.cost
        (shcrKeyInd1KeyKindAtomicProgH S b).handlePost.cost ≤ 5 * stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · let b' : QueryBudget := { q_ro := 0, q_roRoot := b.q_roRoot, q_total := 1, q_on := 0 }
    have hF : keyIndCoreFuels S b = keyIndCoreFuels S b' := by
      simp only [keyIndCoreFuels, b', h0, Nat.min_zero, Nat.zero_min]
    have ePre : (shcrKeyInd1KeyKindAtomicProgH S b).handlePre.cost =
        (shcrKeyInd1KeyKindAtomicProgH S b').handlePre.cost := by
      unfold shcrKeyInd1KeyKindAtomicProgH shcr1KeyKindHandlePreCH; rw [hF]
    have ePost : (shcrKeyInd1KeyKindAtomicProgH S b).handlePost.cost =
        (shcrKeyInd1KeyKindAtomicProgH S b').handlePost.cost := by
      unfold shcrKeyInd1KeyKindAtomicProgH shcr1KeyKindHandlePostCH; rw [hF]
    have h' := handleCost_le_of_totalCost (shcrKeyInd1KeyKindAtomicProgH S b') (q := 1) le_rfl
      (shcrKH_totalCost_le_RAM S b')
    have h5 := stepCostBudgetRAM_one_le_five S (b := b) (b' := b') h0 rfl
    rw [ePre, ePost]; omega
  · have := handleCost_le_of_totalCost _ hpos (shcrKH_totalCost_le_RAM S b); omega

/-- **Generalized `n ≤ ramWireMax`-free `KeyInd.shcr` static fuel closer** (`64 ≤ w`,
`ramWireMin ≤ n`, valid at Regime B `n = 2 ^ 130`). -/
theorem ki_shcr_fuels_ok_any_n (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hnMin : ramWireMin ≤ n)
    (N : KeyIndSplitNums) (hSp : ArmSplit2OK (shcrKeyInd1KeyKindAtomicProgH S b)
      (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N.shcr) :
    let R := (keyIndPqMFRedsOf S b hw64 n (canonKeyIndNatFuels b n N)).shcr
    R.tPre ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    R.tPost ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    RAMTwoStageTotalTime R b.q_total (pqCanonTUnif S b (keyIndNIO n)) ∧
    RAMKindBudget2 R w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold ramWireMin; decide) hnMin
  obtain ⟨hc0, hc1⟩ := keyIndKindCounts_le_q_total b
  have hT := shcrKH_toAuth_inRange S b
  have hHdl0 := shcrKH_handleCost_le_five_RAM S b
  have hTot0 := shcrKH_totalCost_le_RAM S b
  have hFl := stepCostBudgetRAM_floor S b
  have hTc : RedQueriesIn2 (AuthPTagInRange tightWidths)
      (pqPrimToAuthR2 (PqCanonClampIn.clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))) := by
    rw [PqCanonClampIn.pqPrimToAuthR2_clampIn2]; exact PqCanonClampIn.redQueriesIn2_clampIn2 _ _ hT
  have htc0 := PqCanonClampIn.totalCost_clampIn2_le (shcrKeyInd1KeyKindAtomicProgH S b) b.q_total
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (shcrKeyInd1KeyKindAtomicProgH S b).init
  have hr0 := PqCanonClampIn.cost_clampPhase3_le (shcrKeyInd1KeyKindAtomicProgH S b).resume
  have hf0' := PqCanonClampIn.cost_clampPhase3_le (shcrKeyInd1KeyKindAtomicProgH S b).finish
  have hct1 : PqCanonClampIn.clampTypeCost
      (.prod (_root_.SignalPqxdh.Costed.PB 1568) (_root_.SignalPqxdh.Costed.PB 3168)) ≤ 10000 := by decide
  have hct2 : PqCanonClampIn.clampTypeCost
      (.prod (_root_.SignalPqxdh.Costed.PB 32) (_root_.SignalPqxdh.Costed.PB 1568)) ≤ 10000 := by decide
  have hHdl : 35 * max (canonKiShcrHR2 S b w (by omega)).handlePre.cost
      (canonKiShcrHR2 S b w (by omega)).handlePost.cost ≤ 12000 * stepCostBudgetRAM S b := by
    dsimp only [canonKiShcrHR2, reSampR2, canonAuthPrimR2, mapQueryRed2, pqPrimToAuthR2,
      PqCanonClampIn.clampIn2]
    rw [cost_reSampC, cost_reSampC]
    have h1 := canonKiAuthPrimC_cost_le _ hT.handlePre
    have h2 := canonKiAuthPrimC_cost_le _ hT.handlePost
    dsimp only [canonAuthPrimC] at h1 h2
    have h12 : max _ _ ≤ 55 * (5 * stepCostBudgetRAM S b) :=
      Nat.max_le.mpr ⟨le_trans h1 (Nat.mul_le_mul_left 55 (le_trans (Nat.le_max_left _ _) hHdl0)),
        le_trans h2 (Nat.mul_le_mul_left 55 (le_trans (Nat.le_max_right _ _) hHdl0))⟩
    exact le_trans (Nat.mul_le_mul_left 35 h12)
      (by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))
  have hTot : 35 * ((canonKiShcrHR2 S b w (by omega)).totalCost b.q_total +
      (canonKiShcrHR2 S b w (by omega)).chDone.cost) ≤ 12000 * stepCostBudgetRAM S b := by
    have hmul := mapQueryRed2_totalCost_le_mul (K := 55) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g hg e => cost_canonAuthPTagQuery_ki (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
        (fun _ _ => rfl) g hg e)
      (pqPrimToAuthR2 (PqCanonClampIn.clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)))
      (redQueriesIn2_pqPrimToAuthR2_ki hTc) b.q_total
    have hrc : (canonKiShcrHR2 S b w (by omega)).totalCost b.q_total =
        (canonAuthPrimR2 tightWidths
          (pqPrimToAuthR2 (PqCanonClampIn.clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)))).totalCost b.q_total := by
      simp [canonKiShcrHR2, totalCost_reSampR2]
    have hcd : (canonKiShcrHR2 S b w (by omega)).chDone.cost ≤
        (canonKiShcrHR2 S b w (by omega)).totalCost b.q_total := by
      unfold TwoStageCostedReduction.totalCost; have := Nat.le_max_left
        (canonKiShcrHR2 S b w (by omega)).chDone.cost (canonKiShcrHR2 S b w (by omega)).resume.cost; omega
    simp only [pqPrimToAuthR2_totalCost] at hmul; rw [hrc] at hcd ⊢
    change (canonAuthPrimR2 tightWidths _).totalCost b.q_total ≤ _ at hmul
    have := le_trans hmul (Nat.mul_le_mul_left 55 (by omega : _ ≤ stepCostBudgetRAM S b + 30012))
    omega
  have hFix : 35 * ((canonKiShcrHR2 S b w (by omega)).init.cost +
      (canonKiShcrHR2 S b w (by omega)).chDone.cost +
      (canonKiShcrHR2 S b w (by omega)).resume.cost +
      (canonKiShcrHR2 S b w (by omega)).finish.cost) ≤ 8120 * N.shcr.cFix + 200000000 := by
    dsimp only [canonKiShcrHR2, reSampR2]; rw [cost_reSampC, cost_reSampC, cost_reSampC, cost_reSampC]
    have h1 := canonKiAuthPrimC_cost_le _ hTc.init; have h2 := canonKiAuthPrimC_cost_le _ hT.chDone
    have h3 := canonKiAuthPrimC_cost_le _ hTc.resume; have h4 := canonKiAuthPrimC_cost_le _ hTc.finish
    have hf0 := hSp.fix_le
    dsimp only [canonAuthPrimR2, mapQueryRed2, canonAuthPrimC, pqPrimToAuthR2,
      PqCanonClampIn.clampIn2] at h1 h2 h3 h4 ⊢; omega
  have hxSum0 : (5 * (keyIndNIO n + 1) + 1000000000) +
      (50 * (keyIndNIO n + 1) + 1700000000 + 800000000 * keyIndKindCounts b 0) +
      (1000000000 + 200000000 * keyIndKindCounts b 0 +
        60 * ((keyIndKindCounts b 0 + 1) * (n + 1))) ≤
      1000000000 + (55 * (keyIndNIO n + 1) + 1700000000 +
        8800000000 * min (keyIndKindCounts b 0) 1 +
        50000000 * keyIndKindCounts b 0 + 20000000 * keyIndKindCounts b 1) +
      (1000000000 + 500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) +
        60 * ((keyIndKindCounts b 0 + 1) * (n + 1))) := by
    have hq2 : 2 * keyIndKindCounts b 0 ≤ keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1) := by
      cases keyIndKindCounts b 0 with
      | zero => decide
      | succ k => rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left (k + 1) (Nat.succ_le_succ (Nat.succ_pos k))
    omega
  dsimp only [keyIndPqMFRedsOf, canonKiShcrHNatRC2Of, canonKiShcrHNatRC2, canonKeyIndNatFuels]
  exact natRC2_all_fuels_ok_sum S b hw64 hn512 (keyIndNIO_ge_n n) (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) hxSum0 N.shcr hHdl hTot hFix hSp.split_le

theorem ki_shcr_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedSide S b w n)
    (N : KeyIndSplitNums) (hSp : ArmSplit2OK (shcrKeyInd1KeyKindAtomicProgH S b)
      (keyIndKindCounts b) (stepCostBudgetSplitRAM S b b.q_ro) N.shcr) :
    let R := (keyIndPqMFRedsOf S b hs.1.1 n (canonKeyIndNatFuels b n N)).shcr
    R.tPre ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    R.tPost ≤ pqCanonTUnif S b (keyIndNIO n) ∧
    RAMTwoStageTotalTime R b.q_total (pqCanonTUnif S b (keyIndNIO n)) ∧
    RAMKindBudget2 R w n 2 (keyIndKindCounts b) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) :=
  ki_shcr_fuels_ok_any_n S b hs.1.1 hs.2.1 N hSp

/-! ### 5b. All 23 `Auth` static fuel obligations (`5 × 3 + 2 × 4 = 23` fields) -/

theorem au_sig_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit1OK (a1s2KindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.sig) :
    let R := (authPqMFRedsOf S b hs.1.1 n (canonAuthNatFuels b n N)).sig
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have hT := a1s2H_inRange S b
  have hTc := PqCanonClampIn.redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (a1s2KindProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost (_root_.ReductionDsl.PB 32) ≤ 10000 := by decide
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonAuSigR S b w (by have := hs.1.1; omega)) (K := 310) (mult := 10850)
    (cClamp := 10004) (cHdlMult := 1) le_rfl (by decide) le_rfl (by decide)
    (by dsimp only [canonAuSigR, reSampR]; rw [cost_reSampC]
        have hi := canonAuSigDdhC_cost_le _ hTc.init
        dsimp only [canonAuthSigDdhR, mapQueryRed, canonAuthSigDdhC, PqCanonClampIn.clampIn1] at hi ⊢; omega)
    (by dsimp only [canonAuSigR, reSampR]; rw [cost_reSampC]; exact canonAuSigDdhC_cost_le _ hT.handle)
    (by dsimp only [canonAuSigR, reSampR]; rw [cost_reSampC]; exact canonAuSigDdhC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using a1s2H_handleCost_le_RAM S b)
    (a1s2H_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [authPqMFRedsOf, canonAuSigNatRCG, canonAuthNatFuels]
  exact natRC_all_fuels_ok_offOn S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    N.sig hHdl hTot hFix hSp.split_le

theorem au_gdh_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit1OK (a1g2KindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.gdh) :
    let R := (authPqMFRedsOf S b hs.1.1 n (canonAuthNatFuels b n N)).gdh
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have hT := a1g2H_inRange S b
  have hTc := PqCanonClampIn.redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (a1g2KindProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) ≤ 10000 := by decide
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonAuGdhR S b w (by have := hs.1.1; omega)) (K := 310) (mult := 10850)
    (cClamp := 10004) (cHdlMult := 1) le_rfl (by decide) le_rfl (by decide)
    (by dsimp only [canonAuGdhR, reSampR]; rw [cost_reSampC]
        have hi := canonAuSigDdhC_cost_le _ hTc.init
        dsimp only [canonAuthSigDdhR, mapQueryRed, canonAuthSigDdhC, PqCanonClampIn.clampIn1] at hi ⊢; omega)
    (by dsimp only [canonAuGdhR, reSampR]; rw [cost_reSampC]; exact canonAuSigDdhC_cost_le _ hT.handle)
    (by dsimp only [canonAuGdhR, reSampR]; rw [cost_reSampC]; exact canonAuSigDdhC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using a1g2H_handleCost_le_RAM S b)
    (a1g2H_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [authPqMFRedsOf, canonAuGdhNatRCG, canonAuthNatFuels]
  exact natRC_all_fuels_ok_offOn S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
    N.gdh hHdl hTot hFix hSp.split_le

theorem au_ck_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit1OK (prfCk1KeyKindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.ck) :
    let R := (authPqMFRedsOf S b hs.1.1 n (canonAuthNatFuels b n N)).ck
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have hT := ckH_inRange S b
  have hTc := PqCanonClampIn.redQueriesIn_clampIn1 _ _ hT
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (prfCk1KeyKindProgH S b).init
  have hct : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) ≤ 10000 := by decide
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonAuCkR S b w (by have := hs.1.1; omega)) (K := 310) (mult := 10850)
    (cClamp := 10004) (cHdlMult := 1) le_rfl (by decide) le_rfl (by decide)
    (by dsimp only [canonAuCkR, reSampR]; rw [cost_reSampC]
        have hi := canonAuPrimC_cost_le _ hTc.init
        dsimp only [canonAuthPrimR, mapQueryRed, canonAuthPrimC, PqCanonClampIn.clampIn1] at hi ⊢; omega)
    (by dsimp only [canonAuCkR, reSampR]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.handle)
    (by dsimp only [canonAuCkR, reSampR]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using ckH_handleCost_le_RAM S b)
    (ckH_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [authPqMFRedsOf, canonAuCkNatRC, canonAuthNatFuels]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    N.ck hHdl hTot hFix hSp.split_le

theorem au_mk_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit1OK (prfMsgKeys1KeyKindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.msgk) :
    let R := (authPqMFRedsOf S b hs.1.1 n (canonAuthNatFuels b n N)).msgk
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have hT := mkH_tight S b
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonAuMkR S b w (by have := hs.1.1; omega)) (K := 310) (mult := 10850)
    (cClamp := 0) (cHdlMult := 1) le_rfl (by decide) le_rfl (by decide)
    (by dsimp only [canonAuMkR, reSampR]; rw [cost_reSampC, Nat.add_zero]; exact canonAuMkC_cost_le _ hT.init)
    (by dsimp only [canonAuMkR, reSampR]; rw [cost_reSampC]; exact canonAuMkC_cost_le _ hT.handle)
    (by dsimp only [canonAuMkR, reSampR]; rw [cost_reSampC]; exact canonAuMkC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using mkH_handleCost_le_RAM S b)
    (mkH_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [authPqMFRedsOf, canonAuMkNatRC, canonAuthNatFuels]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    N.msgk hHdl hTot hFix hSp.split_le

theorem au_int_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit1OK (prfHmac1KeyKindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.int) :
    let R := (authPqMFRedsOf S b hs.1.1 n (canonAuthNatFuels b n N)).int
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have hT := hmH_exact S b
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonAuHmR S b w (by have := hs.1.1; omega)) (K := 55) (mult := 10850)
    (cClamp := 0) (cHdlMult := 2) (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [canonAuHmR, reSampR]; rw [cost_reSampC, Nat.add_zero]; exact canonAuHmC_cost_le _ hT.init)
    (by dsimp only [canonAuHmR, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.handle)
    (by dsimp only [canonAuHmR, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (hmH_handleCost_le_two_RAM S b)
    (hmH_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [authPqMFRedsOf, canonAuHmNatRC, canonAuthNatFuels]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    N.int hHdl hTot hFix hSp.split_le

theorem au_shcr_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit2OK (shcrAuth1KeyKindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.shcr) :
    let R := (authPqMFRedsOf S b hs.1.1 n (canonAuthNatFuels b n N)).shcr
    R.tPre ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tPost ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMTwoStageTotalTime R b.q_total (pqCanonTUnif S b (authNIO n)) ∧
    RAMKindBudget2 R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have hT := shcrAH_inRange S b
  have hHdl0 := shcrAH_handleCost_le_RAM S b
  have hTot0 := shcrH_totalCost_le_RAM S b
  have hTc := PqCanonClampIn.redQueriesIn2_clampIn2 _ _ hT
  have htc0 := PqCanonClampIn.totalCost_clampIn2_le (shcrAuth1KeyKindProgH S b) b.q_total
  have hi0 := PqCanonClampIn.cost_clampPhase1_le (shcrAuth1KeyKindProgH S b).init
  have hr0 := PqCanonClampIn.cost_clampPhase3_le (shcrAuth1KeyKindProgH S b).resume
  have hf0' := PqCanonClampIn.cost_clampPhase3_le (shcrAuth1KeyKindProgH S b).finish
  have hct1 : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 1568) (_root_.ReductionDsl.PB 3168)) ≤ 9500 := by decide
  have hct2 : PqCanonClampIn.clampTypeCost
      (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 1568)) ≤ 3300 := by decide
  have hHdl : 35 * max (canonAuShcrR2 S b w (by have := hs.1.1; omega)).handlePre.cost
      (canonAuShcrR2 S b w (by have := hs.1.1; omega)).handlePost.cost ≤ 12000 * stepCostBudgetRAM S b := by
    dsimp only [canonAuShcrR2, reSampR2, canonAuthPrimR2, mapQueryRed2, PqCanonClampIn.clampIn2]
    rw [cost_reSampC, cost_reSampC]
    have h1 := canonAuPrimC_cost_le _ hT.handlePre
    have h2 := canonAuPrimC_cost_le _ hT.handlePost
    dsimp only [canonAuthPrimC] at h1 h2
    have h12 : max _ _ ≤ 310 * stepCostBudgetRAM S b :=
      Nat.max_le.mpr ⟨le_trans h1 (Nat.mul_le_mul_left 310 (le_trans (Nat.le_max_left _ _) hHdl0)),
        le_trans h2 (Nat.mul_le_mul_left 310 (le_trans (Nat.le_max_right _ _) hHdl0))⟩
    exact le_trans (Nat.mul_le_mul_left 35 h12)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))
  have hTot : 35 * ((canonAuShcrR2 S b w (by have := hs.1.1; omega)).totalCost b.q_total +
      (canonAuShcrR2 S b w (by have := hs.1.1; omega)).chDone.cost) ≤ 12000 * stepCostBudgetRAM S b := by
    have hmul := mapQueryRed2_totalCost_le_mul (K := 310) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g hg e => cost_canonAuthPTagQuery_au (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
        (fun _ _ => rfl) g hg e)
      (PqCanonClampIn.clampIn2 (shcrAuth1KeyKindProgH S b)) hTc b.q_total
    have hrc : (canonAuShcrR2 S b w (by have := hs.1.1; omega)).totalCost b.q_total =
        (canonAuthPrimR2 tightWidths (PqCanonClampIn.clampIn2 (shcrAuth1KeyKindProgH S b))).totalCost b.q_total := by
      simp [canonAuShcrR2, totalCost_reSampR2]
    have hcd0 :=
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostShcrH.shcrKindChDoneC_cost_le
        S (AuthKindFuels.ofBudget S b)
    have hcd : (canonAuShcrR2 S b w (by have := hs.1.1; omega)).chDone.cost ≤ 31000 := by
      dsimp only [canonAuShcrR2, reSampR2]; rw [cost_reSampC]
      have h2 := canonAuPrimC_cost_le _ hT.chDone
      dsimp only [canonAuthPrimR2, mapQueryRed2, canonAuthPrimC, shcrAuth1KeyKindProgH,
        PqCanonClampIn.clampIn2] at h2 ⊢; omega
    have hFl := stepCostBudgetRAM_floor S b
    change (canonAuthPrimR2 tightWidths _).totalCost b.q_total ≤ _ at hmul
    rw [← hrc] at hmul
    have := le_trans hmul (Nat.mul_le_mul_left 310 (by omega : _ ≤ stepCostBudgetRAM S b + 30012))
    omega
  have hFix : 35 * ((canonAuShcrR2 S b w (by have := hs.1.1; omega)).init.cost +
      (canonAuShcrR2 S b w (by have := hs.1.1; omega)).chDone.cost +
      (canonAuShcrR2 S b w (by have := hs.1.1; omega)).resume.cost +
      (canonAuShcrR2 S b w (by have := hs.1.1; omega)).finish.cost) ≤ 10850 * N.shcr.cFix + 200000000 := by
    dsimp only [canonAuShcrR2, reSampR2]; rw [cost_reSampC, cost_reSampC, cost_reSampC, cost_reSampC]
    have h1 := canonAuPrimC_cost_le _ hTc.init; have h2 := canonAuPrimC_cost_le _ hT.chDone
    have h3 := canonAuPrimC_cost_le _ hTc.resume; have h4 := canonAuPrimC_cost_le _ hTc.finish
    have hf0 := hSp.fix_le
    dsimp only [canonAuthPrimR2, mapQueryRed2, canonAuthPrimC, PqCanonClampIn.clampIn2] at h1 h2 h3 h4 ⊢
    omega
  dsimp only [authPqMFRedsOf, canonAuShcrNatRC2, canonAuthNatFuels]
  exact natRC2_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) le_rfl le_rfl N.shcr hHdl hTot hFix hSp.split_le

theorem au_cpa_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit2OK (aeadCpa1KeyKindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.cpa) :
    let R := (authPqMFRedsOf S b hs.1.1 n (canonAuthNatFuels b n N)).cpa
    R.tPre ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tPost ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMTwoStageTotalTime R b.q_total (pqCanonTUnif S b (authNIO n)) ∧
    RAMKindBudget2 R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have hT := cpaH_inRange S b
  have hHdl0 := cpaH_handleCost_le_RAM S b
  have hTot0 := cpaH_totalCost_le_RAM S b
  have hHdl : 35 * max (canonAuCpaR2 S b w (by have := hs.1.1; omega)).handlePre.cost
      (canonAuCpaR2 S b w (by have := hs.1.1; omega)).handlePost.cost ≤ 12000 * stepCostBudgetRAM S b := by
    dsimp only [canonAuCpaR2, reSampR2, canonAuthPrimR2, mapQueryRed2]
    rw [cost_reSampC, cost_reSampC]
    have h1 := canonAuPrimC_cost_le _ hT.handlePre
    have h2 := canonAuPrimC_cost_le _ hT.handlePost
    dsimp only [canonAuthPrimC] at h1 h2
    have h12 : max _ _ ≤ 310 * stepCostBudgetRAM S b :=
      Nat.max_le.mpr ⟨le_trans h1 (Nat.mul_le_mul_left 310 (le_trans (Nat.le_max_left _ _) hHdl0)),
        le_trans h2 (Nat.mul_le_mul_left 310 (le_trans (Nat.le_max_right _ _) hHdl0))⟩
    exact le_trans (Nat.mul_le_mul_left 35 h12)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))
  have hTot : 35 * ((canonAuCpaR2 S b w (by have := hs.1.1; omega)).totalCost b.q_total +
      (canonAuCpaR2 S b w (by have := hs.1.1; omega)).chDone.cost) ≤ 12000 * stepCostBudgetRAM S b := by
    have hmul := mapQueryRed2_totalCost_le_mul (K := 310) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g hg e => cost_canonAuthPTagQuery_au (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e')
        (fun _ _ => rfl) g hg e)
      (aeadCpa1KeyKindProgH S b) hT b.q_total
    have hrc : (canonAuCpaR2 S b w (by have := hs.1.1; omega)).totalCost b.q_total =
        (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b)).totalCost b.q_total := by
      simp [canonAuCpaR2, totalCost_reSampR2]
    have hcd : (canonAuCpaR2 S b w (by have := hs.1.1; omega)).chDone.cost ≤ 7800000 := by
      dsimp only [canonAuCpaR2, reSampR2]; rw [cost_reSampC]
      refine le_trans (canonAuPrimC_cost_le _ hT.chDone) ?_
      have hc1 : (aeadCpa1KeyKindProgH S b).chDone.cost ≤ 25004 := by
        dsimp only [aeadCpa1KeyKindProgH]; rw [shadowFstC_cost]
        exact Nat.add_le_add_right
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostCpaH.cpaKindChDoneC_cost_le 4
      exact le_trans (Nat.mul_le_mul_left 310 hc1) (by decide)
    have hFl := stepCostBudgetRAM_floor S b
    change (canonAuthPrimR2 tightWidths _).totalCost b.q_total ≤ _ at hmul
    rw [← hrc] at hmul
    have := le_trans hmul (Nat.mul_le_mul_left 310 hTot0)
    omega
  have hFix : 35 * ((canonAuCpaR2 S b w (by have := hs.1.1; omega)).init.cost +
      (canonAuCpaR2 S b w (by have := hs.1.1; omega)).chDone.cost +
      (canonAuCpaR2 S b w (by have := hs.1.1; omega)).resume.cost +
      (canonAuCpaR2 S b w (by have := hs.1.1; omega)).finish.cost) ≤ 10850 * N.cpa.cFix := by
    dsimp only [canonAuCpaR2, reSampR2]; rw [cost_reSampC, cost_reSampC, cost_reSampC, cost_reSampC]
    have h1 := canonAuPrimC_cost_le _ hT.init; have h2 := canonAuPrimC_cost_le _ hT.chDone
    have h3 := canonAuPrimC_cost_le _ hT.resume; have h4 := canonAuPrimC_cost_le _ hT.finish
    have hf0 := hSp.fix_le
    dsimp only [canonAuthPrimR2, mapQueryRed2, canonAuthPrimC] at h1 h2 h3 h4 ⊢; omega
  dsimp only [authPqMFRedsOf, canonAuCpaNatRC2, canonAuthNatFuels]
  exact natRC2_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) le_rfl
    N.cpa hHdl hTot (le_trans hFix (Nat.le_add_right _ _)) hSp.split_le

/-! ### 5c. `KeyIndCanonExecHyps` & `AuthCanonExecHyps` → `CanonPhaseHyps` → `Abstractδ` -/

/-- **Reduced `KeyInd` execution & simulation hypothesis bundle** at `canonKeyIndNatFuels`:
all 10 static fuel inequalities (`tStep_le`, `tPre_le`, `tPost_le`, `total_le`, `kind_le`),
`Res.desc` (`256 * descBits ≤ 2 ^ 35`, `2 ≤ τ` / `C ≥ 91` bypassed via `PqMFTightKeyInd`),
`Res.r_le`, `RedGenOK`, and hoisted `KeyIndAdvLinkSpqr` are discharged; only `SplitOK` (from
`PqCanonSplitCosts`), `CanonArm{1,2}ExecOK` (`chain_halts` + `honestResp` + `queryCaps`), and
`CanonKeyIndKernelSimH` / `KeyIndCompileSimHolesPqMF` remain. -/
structure KeyIndCanonExecHyps (S : Setup) where
  splits : QueryBudget → KeyIndSplitNums
  splits_ok : ∀ b, KeyIndSplitOK S b (splits b)
  sig_exec : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    CanonArm1ExecOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget SigInHonest
      SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (keyIndGame S))
      (keyIndPqMFReds S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n).sig
      (UnboundedAssembly.KeyIndAdvOK S (PqCanonRes.clampBudget b))
  gdh_exec : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    CanonArm1ExecOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) pqChalAnsBudget GdhInHonest
      SigDdhAnsHonest gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (keyIndGame S))
      (keyIndPqMFReds S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n).gdh
      (UnboundedAssembly.KeyIndAdvOK S (PqCanonRes.clampBudget b))
  shcr_exec : ∀ b w n, UnboundedSide S b w n → KeyIndBudgetClamped b →
    CanonArm2ExecOK S b w n (keyIndNIO n) b.q_ro (keyIndKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (keyIndGame S))
      (keyIndPqMFReds S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n).shcr
      (fun _ => True) (UnboundedAssembly.KeyIndAdvOK S (PqCanonRes.clampBudget b))
  kernel_sim : ∀ b w n (hs : UnboundedSide S b w n), KeyIndBudgetClamped b →
    ∀ (A : BoundedAdv (KeyIndAdversary S) b),
    AllGameQueriesFit n A.1.run →
    CanonKeyIndKernelSimH S b w keyIndAnsCap (by have := hs.1.1; omega)
      (keyIndPqMFReds S (fun b' _ n' => canonKeyIndNatFuels b' n' (splits b')) b w n) A

/-- **Reduced `Auth` execution & simulation hypothesis bundle** at `canonAuthNatFuels`:
all 23 static fuel inequalities (`tStep_le`, `tPre_le`, `tPost_le`, `total_le`, `kind_le`),
`Res.desc` (`256 * descBits ≤ 2 ^ 38`, `2 ≤ τ` / `C ≥ 91` bypassed via `PqMFTightAuth` /
`PqMFTightAuthCodec`), `Res.r_le`, `RedGenOK`, and hoisted `AuthAdvLinkSpqr` are discharged; only
`SplitOK` (from `PqCanonSplitCosts`), `CanonArm{1,2}ExecOK`, and `AuthCompileSimHolesPqMF` remain. -/
structure AuthSigExecOK (S : Setup) (splits : QueryBudget → AuthSplitNums) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    CanonArm1ExecOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      SigInHonest SigDdhAnsHonest sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (sigWire (authGame S))
      (authPqMFReds S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n).sig
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthGdhExecOK (S : Setup) (splits : QueryBudget → AuthSplitNums) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    CanonArm1ExecOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      GdhInHonest SigDdhAnsHonest gdhChalPreds
      ![authGdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b]
      (gdhWire (authGame S))
      (authPqMFReds S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n).gdh
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthShcrExecOK (S : Setup) (splits : QueryBudget → AuthSplitNums) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    CanonArm2ExecOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) ShcrIn₁Honest
      ShcrIn₂Honest (primQueryBudget S b) (shcrWire (authGame S))
      (authPqMFReds S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n).shcr
      (fun _ => True) (UnboundedAssembly.AuthAdvOK S b)

structure AuthCkExecOK (S : Setup) (splits : QueryBudget → AuthSplitNums) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    CanonArm1ExecOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqPrimAnsBudget
      CkInHonest PrimAnsHonest primChalPreds ![primQueryBudget S b]
      (ckWire (authGame S))
      (authPqMFReds S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n).ck
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthMkExecOK (S : Setup) (splits : QueryBudget → AuthSplitNums) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    CanonArm1ExecOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest MkAnsHonest mkChalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      (mkWire (authGame S))
      (authPqMFReds S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n).msgk
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthCpaExecOK (S : Setup) (splits : QueryBudget → AuthSplitNums) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    CanonArm2ExecOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) UnitInHonest
      CpaIn₂Honest (primQueryBudget S b) (cpaWire (authGame S))
      (authPqMFReds S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n).cpa (cpaChOK n)
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthIntExecOK (S : Setup) (splits : QueryBudget → AuthSplitNums) : Prop where
  ok : ∀ b w n, UnboundedAuthSide S b w n →
    CanonArm1ExecOK S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b) pqChalAnsBudget
      UnitInHonest IntAnsHonest intChalPreds ![S.N_recv_tot + 1, primQueryBudget S b]
      (intWire (authGame S))
      (authPqMFReds S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n).int
      (UnboundedAssembly.AuthAdvOK S b)

structure AuthSimHolesOK (S : Setup) (splits : QueryBudget → AuthSplitNums) where
  ok : ∀ b w n (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b),
    AllGameQueriesFit n A.1.run →
    AuthCanonKernelSimG S b w n authAnsCap (2 ^ 17) (2 ^ 17) (2 ^ 17) (by have := hs.1.1; omega)
      (authPqMFReds S (fun b' _ n' => canonAuthNatFuels b' n' (splits b')) b w n) A

structure AuthCanonExecHyps (S : Setup) where
  splits : QueryBudget → AuthSplitNums
  splits_ok : ∀ b, AuthSplitOK S b (splits b)
  sig_exec : AuthSigExecOK S splits
  gdh_exec : AuthGdhExecOK S splits
  shcr_exec : AuthShcrExecOK S splits
  ck_exec : AuthCkExecOK S splits
  mk_exec : AuthMkExecOK S splits
  cpa_exec : AuthCpaExecOK S splits
  int_exec : AuthIntExecOK S splits
  sim_holes : AuthSimHolesOK S splits

/-- Assembles `KeyIndCanonPhaseHyps S` from `KeyIndCanonExecHyps S` by discharging all 10 static
fuel obligations. -/
def KeyIndCanonExecHyps.toPhaseHyps {S : Setup} (H : KeyIndCanonExecHyps S) :
    KeyIndCanonPhaseHyps S where
  fuels b _ n := canonKeyIndNatFuels b n (H.splits b)
  sig_phase b w n hs hb := by
    obtain ⟨h1, h2, h3⟩ := ki_sig_fuels_ok S b hs (H.splits b) (H.splits_ok b).sig
    have hE := H.sig_exec b w n hs hb
    rw [keyIndPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  gdh_phase b w n hs hb := by
    obtain ⟨h1, h2, h3⟩ := ki_gdh_fuels_ok S b hs (H.splits b) (H.splits_ok b).gdh
    have hE := H.gdh_exec b w n hs hb
    rw [keyIndPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  shcr_phase b w n hs hb := by
    obtain ⟨h1, h2, h3, h4⟩ := ki_shcr_fuels_ok S b hs (H.splits b) (H.splits_ok b).shcr
    have hE := H.shcr_exec b w n hs hb
    rw [keyIndPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, h4, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  kernel_sim b w n hs hb A hFit := by
    have hK := H.kernel_sim b w n hs hb A hFit
    rwa [keyIndPqMFReds_of_ge64 _ _ _ hs.1.1] at hK

/-- Assembles `AuthCanonPhaseHyps S` from `AuthCanonExecHyps S` by discharging all 23 static fuel
obligations. -/
def AuthCanonExecHyps.toPhaseHyps {S : Setup} (H : AuthCanonExecHyps S) :
    AuthCanonPhaseHyps S where
  fuels b _ n := canonAuthNatFuels b n (H.splits b)
  sig_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_sig_fuels_ok S b hs (H.splits b) (H.splits_ok b).sig
    have hE := H.sig_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  gdh_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_gdh_fuels_ok S b hs (H.splits b) (H.splits_ok b).gdh
    have hE := H.gdh_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  shcr_phase b w n hs := by
    obtain ⟨h1, h2, h3, h4⟩ := au_shcr_fuels_ok S b hs (H.splits b) (H.splits_ok b).shcr
    have hE := H.shcr_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, h4, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  ck_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_ck_fuels_ok S b hs (H.splits b) (H.splits_ok b).ck
    have hE := H.ck_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  mk_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_mk_fuels_ok S b hs (H.splits b) (H.splits_ok b).msgk
    have hE := H.mk_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  cpa_phase b w n hs := by
    obtain ⟨h1, h2, h3, h4⟩ := au_cpa_fuels_ok S b hs (H.splits b) (H.splits_ok b).cpa
    have hE := H.cpa_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, h4, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  int_phase b w n hs := by
    obtain ⟨h1, h2, h3⟩ := au_int_fuels_ok S b hs (H.splits b) (H.splits_ok b).int
    have hE := H.int_exec.ok b w n hs
    rw [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hE
    exact ⟨h1, h2, h3, hE.chain_halts, hE.honestResp, hE.queryCaps⟩
  kernel_sim b w n hs A hFit := by
    have hK := H.sim_holes.ok b w n hs A hFit
    rwa [authPqMFReds_of_ge64 _ _ _ hs.1.1] at hK

/-- Legacy top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at `(2 ^ 35, 2 ^ 38)`. -/
theorem pqxdhCorrectAndSecureAbstractδ_of_canonExecHyps
    (HK : ∀ S : Setup, KeyIndCanonExecHyps S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonExecHyps S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδ_of_canonPhaseHyps
    (fun S => (HK S).toPhaseHyps) HTLKi
    (fun S => (HA S).toPhaseHyps) HTLAu

/-- **Top-level PQXDH correctness + Abstract Word-RAM Security (Lemma 1) at tight
`(2 ^ 35, 2 ^ 38)`** from `KeyIndCanonExecHyps`, `AuthCanonExecHyps`, and SC1/SC7p transducer-linker
witnesses. -/
theorem pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonExecHyps
    (HK : ∀ S : Setup, KeyIndCanonExecHyps S)
    (HTLKi : ∀ S : Setup, KeyIndTransducerLinks S (2 ^ 35))
    (HA : ∀ S : Setup, AuthCanonExecHyps S)
    (HTLAu : ∀ S : Setup, AuthTransducerLinks S (2 ^ 38)) :
    PqxdhCorrectAndSecureAbstractδAt (2 ^ 35) (2 ^ 38) :=
  pqxdhCorrectAndSecureAbstractδAt_35_38_of_canonPhaseHyps
    (fun S => (HK S).toPhaseHyps) HTLKi
    (fun S => (HA S).toPhaseHyps) HTLAu

/-! ## 6. Machine-Checked SIM Fuel & Regime A / Regime B Witnesses -/

/-- **Regime A (`w = 64, n = 2 ^ 20`)** SIM fuel & `.pow8` `> 40×` slack witness:
`queryX (.inl .pow8) ≤ 8,950,000` (`447×` inside `xOn ≥ 4B` and `111×` inside `xInit = 1B`) and
all `au*CapG authAnsCap` / phase fuels satisfy `Fits 64`. -/
example (x : Bytes) (hx : x.length ≤ 32) :
    RAMWordWindow 64 ∧
    (pqECNatAuthPrimG 64 (by decide) authAnsCap).queryX (.inl .pow8) x ≤ 8950000 ∧
    (pqECNatAuthSigDdhCapG 64 (by decide) authAnsCap).queryX (.inl (.inl .pow8)) x ≤ 8950000 ∧
    (∀ g, Fits 64 (auAuthPrimCapG authAnsCap g)) ∧
    (∀ g, Fits 64 (auAuthSigDdhCapG authAnsCap g)) ∧
    (∀ g, Fits 64 (auPrfMkCapG authAnsCap g)) ∧
    (∀ g, Fits 64 (auPrfHmacCapG authAnsCap g)) ∧
    Fits 64 (26 * (authNIO (2 ^ 20) + 1) + 3400000000) ∧
    Fits 64 (100 * (authNIO (2 ^ 20) + 1) + 40000000) ∧
    Fits 64 (30 * (authNIO (2 ^ 20) + 1) + 40000000) :=
  ⟨⟨by decide, by decide⟩,
   pqECNatAuthPrimG_pow8_queryX_le (by decide) (by decide) x hx,
   pqECNatAuthSigDdhCapG_pow8_queryX_le (by decide) (by decide) x hx,
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG_le (by decide) g) (by decide),
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auAuthSigDdhCapG_le (by decide) g) (by decide),
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPrfMkCapG_le (by decide) g) (by decide),
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPrfHmacCapG_le (by decide) g) (by decide),
   by decide, by decide, by decide⟩

/-- **Regime B (`w = 192, n = 2 ^ 130 + 2 ^ 18`)** SIM fuel & `.pow8` `> 40×` slack witness. -/
example (x : Bytes) (hx : x.length ≤ 32) :
    RAMWordWindow 192 ∧
    (pqECNatAuthPrimG 192 (by decide) authAnsCap).queryX (.inl .pow8) x ≤ 8950000 ∧
    (pqECNatAuthSigDdhCapG 192 (by decide) authAnsCap).queryX (.inl (.inl .pow8)) x ≤ 8950000 ∧
    (∀ g, Fits 192 (auAuthPrimCapG authAnsCap g)) ∧
    (∀ g, Fits 192 (auAuthSigDdhCapG authAnsCap g)) ∧
    (∀ g, Fits 192 (auPrfMkCapG authAnsCap g)) ∧
    (∀ g, Fits 192 (auPrfHmacCapG authAnsCap g)) ∧
    Fits 192 (26 * (authNIO (2 ^ 130 + 2 ^ 18) + 1) + 3400000000) ∧
    Fits 192 (100 * (authNIO (2 ^ 130 + 2 ^ 18) + 1) + 40000000) ∧
    Fits 192 (30 * (authNIO (2 ^ 130 + 2 ^ 18) + 1) + 40000000) :=
  ⟨⟨by decide, by decide⟩,
   pqECNatAuthPrimG_pow8_queryX_le (by decide) (by decide) x hx,
   pqECNatAuthSigDdhCapG_pow8_queryX_le (by decide) (by decide) x hx,
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPTagCapG_le (by decide) g) (by decide),
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auAuthSigDdhCapG_le (by decide) g) (by decide),
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPrfMkCapG_le (by decide) g) (by decide),
   fun g => Computational.Proofs.WordRAM.Compile.Phase.fits_mono
     (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.auPrfHmacCapG_le (by decide) g) (by decide),
   by decide, by decide, by decide⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
