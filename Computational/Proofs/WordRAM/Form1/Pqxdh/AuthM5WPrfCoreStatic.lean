/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base
import Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf
import Computational.Proofs.WordRAM.Compile.PqSampR
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Static Obligations, Tight `costAtS`, Offline Guards, & `mk` Query Caps for Audit-M5 PRF Arms (`AuthM5WPrfCoreStatic`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Discharges all static and query-cap fields of `M5CkArmPack` and `M5MkArmPack` across all 4
Audit-M5 PRF arms (`ckSend`, `ckRecv`, `mkSend`, `mkRecv`):
1. `compReq ≤ 2000000` across all 3 phases of all 4 arms;
2. `hp_fix_le` (`35 * (init.cost + finish.cost) ≤ 10850 * sp.cFix + 200000000`) for all 4 arms;
3. Tight per-kind `costAtS`: `35 * costAtS ≤ 1925 * sp.cOn` (`55×` exact tag widening) on online
   (`authQueryKind t = 0`) queries and `35 * costAtS ≤ 35 * sp.cOff` (`1×` `DispatchesToS` onto
   0-query RO/RORoot/halted arms) on offline (`authQueryKind t = 1`) queries;
4. Offline (`(authGame S).kind t = 1`) `GuardedQueriesWithin` for all 4 arms;
5. `m5MkSend_wireRedR_queryCaps` and `m5MkRecv_wireRedR_queryCaps` at
   `![S.N_recv_tot + 1, primQueryBudget S b]`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec ShortAnsAt)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface Ops Sig Ty Var
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup authSpec isAuthRecvQuery primQueryBudget)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag PTag authCodec msgKeyPrfOracle pqAuthPrimIface
  pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfMk compRename compRename_queries
  mapComp mapComp_queries_le tlAuthPrim tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (roFixedShadowArmC_queries_zero roRootFixedShadowArmC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (m5InitPrin1KeyB
  m5CorruptB m5GenSpkB m5GenOpkB m5RegisterB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
  (roM5ShadowArmC_queries_zero roRootM5ShadowArmC_queries_zero)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend
  (ckSendArm_roQuery ckSendArm_roRootQuery mkSendArm_roQuery mkSendArm_roRootQuery mkSendBaseArmC
   mkSendKindFinishC mkSendKindInitC mkSendShadowStTy mkSendStTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (ckSendArm_recvH ckSendArm_sendH ckSendKindHandleCH mkSendArm_recvH mkSendArm_sendH
   mkSendKindFinishCH mkSendKindHandleCH mkSendKindInitCH mkSendLegRecvHC mkSendLegSendHC
   mkSendShadowStHTy prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
  (prfMkSend1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot
  (prfMkRecvKindFinishC prfMkRecvKindInitC slotBaseArmChalC slotHaltedAtomE slotRoArmC
   slotRoRootArmC slotSyncMetaC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (ckRecvArm_recvH ckRecvArm_sendH m5SlotShadowStHTy mkRecvArm_recvH mkRecvArm_sendH
   prfCkRecv1KeyKindProgH prfCkRecvKindHandleCH prfMkRecv1KeyKindProgH prfMkRecvKindFinishCH
   prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
  (prfMkRecv1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5Base (qin_liftM5Comp1 qin_liftM5PrimChal1
  qin_roM5ShadowArmC qin_roRootM5ShadowArmC qin_syncM5ShadowRespC)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs
  (canonM5CkRecvR canonM5CkSendR canonM5MkRecvR canonM5MkSendR m5CkRecvSplitNums m5CkRecvSplitOK
   m5CkSendSplitNums m5CkSendSplitOK m5MkRecvSplitNums m5MkRecvSplitOK m5MkSendSplitNums
   m5MkSendSplitOK prfCkRecv1KeyKindProgH_splitCert prfCkSend1KeyKindProgH_splitCert
   prfMkRecv1KeyKindProgH_splitCert prfMkSend1KeyKindProgH_splitCert)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
  (ckSendH_finish_nb ckSendH_finish_pb ckSendH_handle_nb ckSendH_handle_pb ckSendH_inRange
   ckSendH_init_nb ckSendH_init_pb compQueriesB mkSendH_finish_nb mkSendH_finish_pb
   mkSendH_handle_nb mkSendH_handle_pb mkSendH_inRange mkSendH_init_nb mkSendH_init_pb
   queriesIn_of_compQueriesB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot
  (ckRecvH_finish_nb ckRecvH_finish_pb ckRecvH_handle_nb ckRecvH_handle_pb ckRecvH_inRange
   ckRecvH_init_nb ckRecvH_init_pb mkRecvH_finish_nb mkRecvH_finish_pb mkRecvH_handle_nb
   mkRecvH_handle_pb mkRecvH_inRange mkRecvH_init_nb mkRecvH_init_pb)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB authPhaseB_clampPhase1
  canonAuthPrimC_stats canonPrfMkC_stats compNB_clampPhase1 compNodes_reSampC of_authPhaseB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (compReq_asmExtCodeC_le_7_nodes)
open Computational.Proofs.WordRAM.Compile.PqQueriesInAuthPrf (qin_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (wireHandlerImpl wireRed wireRedR)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_eq_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (QueriesLeave mk_prim_queryBound_of_prog
  wirePred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimCore (AuCkShortDom auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCore (ge6_of_ge64 pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (AuMkShortDom
  guardedQueriesWithin_of_queries_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
  (cost_canonAuthPTagQuery_overhead cost_widenPBE_overhead pureEval?_canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPTagQuery canonAuthPrimC
  canonAuthPrimR canonPrfMkC canonPrfMkQuery canonPrfMkR canonSaltE fit32VarE
  mapQueryComp pqPrfMkWireSecW querySerReSamp tightWidths zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auMkJ auMkWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthShcrQBounds (canonPrimReSamp_queries_unit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1
  clampTypeCost cost_clampPhase1_le redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (auPTagHmExactB canonAuMkC_cost_le
  canonAuPrimC_cost_le costAtS_reSampC mapQueryComp_costAtS_le_mul mapQueryComp_cost_le_mul)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer pqPrfMkQuerySer)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPrfMkCapG
  pqECNatAuthPrimG pqECNatPrfMkG pqECNatReSampG queryRG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded AuthAdvOK
  UnboundedAuthSide mkChalPreds pqChalAnsBudget pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)

/-! ## §1. Static `compReq ≤ 2000000` Across All 3 Phases of All 4 Arms -/

private theorem phase_compReq_authPrim_le {w L0 S0 Q0 N0 : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c0 : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true)
    (hBound : 7 * (N0 + 25 * Q0) ≤ 2000000) :
    compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c0)) ≤ 2000000 := by
  have pQ := (of_authPhaseB hPB).2.2
  have mN := compNodes_le_of_nb hNB
  have hst := (canonAuthPrimC_stats tightWidths c0).2.2.2.1
  have cR := compReq_asmExtCodeC_le_7_nodes (I := pqAuthPrimIface) hw hw0 (pqBaseSampFn w hw0) rfl _
    (queryRG (querySerReSamp (pqAuthPrimQuerySer hw0) (pqBaseSampFn w hw0)) hw0 (auAuthPrimCapG authAnsCap))
    (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c0))
  rw [compNodes_reSampC] at cR
  have hmul := Nat.mul_le_mul_left 25 pQ
  dsimp only [pqECNatAuthPrimG, pqECNatReSampG]
  omega

private theorem phase_compReq_prfMk_le {w L0 S0 Q0 N0 : ℕ} (hw : 64 ≤ w) (hw6 : 6 ≤ w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c0 : Comp pqAtomicOps pqPrfMkIface Γ t)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true)
    (hBound : 7 * (N0 + 25 * Q0) ≤ 2000000) :
    compReq (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (reSampC (pqBaseSampFn w (by omega)) (canonPrfMkC tightWidths c0)) ≤ 2000000 := by
  have hw0 : 0 < w := by omega
  have pQ := (of_authPhaseB hPB).2.2
  have mN := compNodes_le_of_nb hNB
  have hst := (canonPrfMkC_stats tightWidths c0).2.2.2.1
  have cR := compReq_asmExtCodeC_le_7_nodes (I := pqPrfMkIface) hw hw0 (pqBaseSampFn w hw0) rfl _
    (queryRG (querySerReSamp (pqPrfMkQuerySer hw6) (pqBaseSampFn w hw0)) hw0 (auPrfMkCapG authAnsCap))
    (reSampC (pqBaseSampFn w hw0) (canonPrfMkC tightWidths c0))
  rw [compNodes_reSampC] at cR
  have hmul := Nat.mul_le_mul_left 25 pQ
  dsimp only [pqECNatPrfMkG, pqECNatReSampG]
  omega

theorem m5CkSend_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) :
    let EC := pqECNatAuthPrimG w (pos64 hw) authAnsCap
    let R := canonM5CkSendR S b w (pos64 hw)
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  dsimp only [canonM5CkSendR, reSampR, canonAuthPrimR, clampIn1, prfCkSend1KeyKindProgH]
  exact ⟨phase_compReq_authPrim_le hw (pos64 hw) _
      (authPhaseB_clampPhase1 (ckSendH_init_pb S b)) (compNB_clampPhase1 (ckSendH_init_nb S b)) (by decide),
    phase_compReq_authPrim_le hw (pos64 hw) _ (ckSendH_handle_pb S b) (ckSendH_handle_nb S b) (by decide),
    phase_compReq_authPrim_le hw (pos64 hw) _ (ckSendH_finish_pb S b) (ckSendH_finish_nb S b) (by decide)⟩

theorem m5CkRecv_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) :
    let EC := pqECNatAuthPrimG w (pos64 hw) authAnsCap
    let R := canonM5CkRecvR S b w (pos64 hw)
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  dsimp only [canonM5CkRecvR, reSampR, canonAuthPrimR, clampIn1, prfCkRecv1KeyKindProgH]
  exact ⟨phase_compReq_authPrim_le hw (pos64 hw) _
      (authPhaseB_clampPhase1 (ckRecvH_init_pb S b)) (compNB_clampPhase1 (ckRecvH_init_nb S b)) (by decide),
    phase_compReq_authPrim_le hw (pos64 hw) _ (ckRecvH_handle_pb S b) (ckRecvH_handle_nb S b) (by decide),
    phase_compReq_authPrim_le hw (pos64 hw) _ (ckRecvH_finish_pb S b) (ckRecvH_finish_nb S b) (by decide)⟩

theorem m5MkSend_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) :
    let EC := pqECNatPrfMkG w (ge6_of_ge64 hw) authAnsCap
    let R := canonM5MkSendR S b w (pos64 hw)
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  dsimp only [canonM5MkSendR, reSampR, canonPrfMkR, prfMkSend1KeyKindProgH]
  exact ⟨phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkSendH_init_pb S b) (mkSendH_init_nb S b) (by decide),
    phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkSendH_handle_pb S b) (mkSendH_handle_nb S b) (by decide),
    phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkSendH_finish_pb S b) (mkSendH_finish_nb S b) (by decide)⟩

theorem m5MkRecv_compReq_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) :
    let EC := pqECNatPrfMkG w (ge6_of_ge64 hw) authAnsCap
    let R := canonM5MkRecvR S b w (pos64 hw)
    compReq (pqAuthEMF w) EC R.init ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.handle ≤ 2000000 ∧
    compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  dsimp only [canonM5MkRecvR, reSampR, canonPrfMkR, prfMkRecv1KeyKindProgH]
  exact ⟨phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkRecvH_init_pb S b) (mkRecvH_init_nb S b) (by decide),
    phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkRecvH_handle_pb S b) (mkRecvH_handle_nb S b) (by decide),
    phase_compReq_prfMk_le hw (ge6_of_ge64 hw) _ (mkRecvH_finish_pb S b) (mkRecvH_finish_nb S b) (by decide)⟩

/-! ## §2. Fixed-Phase Cost Bounds (`hp_fix_le`) for All 4 Arms -/

theorem m5CkSend_hp_fix_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    35 * ((canonM5CkSendR S b w hw).init.cost + (canonM5CkSendR S b w hw).finish.cost) ≤
      10850 * (m5CkSendSplitNums S b).cFix + 200000000 := by
  have hT := ckSendH_inRange S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le (prfCkSend1KeyKindProgH S b).init
  have hct : clampTypeCost (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) ≤ 10000 := by
    decide
  dsimp only [canonM5CkSendR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuPrimC_cost_le _ hTc.init
  have hf := canonAuPrimC_cost_le _ hT.finish
  have hf0 := (m5CkSendSplitOK S b).fix_le
  dsimp only [canonAuthPrimR, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryRed,
    canonAuthPrimC, clampIn1] at hi hf ⊢
  omega

theorem m5CkRecv_hp_fix_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    35 * ((canonM5CkRecvR S b w hw).init.cost + (canonM5CkRecvR S b w hw).finish.cost) ≤
      10850 * (m5CkRecvSplitNums S b).cFix + 200000000 := by
  have hT := ckRecvH_inRange S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le (prfCkRecv1KeyKindProgH S b).init
  have hct : clampTypeCost (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32)) ≤ 10000 := by
    decide
  dsimp only [canonM5CkRecvR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuPrimC_cost_le _ hTc.init
  have hf := canonAuPrimC_cost_le _ hT.finish
  have hf0 := (m5CkRecvSplitOK S b).fix_le
  dsimp only [canonAuthPrimR, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryRed,
    canonAuthPrimC, clampIn1] at hi hf ⊢
  omega

private def mkExactTagB : pqPrfMkIface.Tag → Bool
  | .inl t => auPTagHmExactB t
  | .inr s => decide (s.val = 32)

private abbrev CkExactTag (t : AuthPTag) : Prop := auPTagHmExactB t = true
private abbrev MkExactTag (g : pqPrfMkIface.Tag) : Prop := mkExactTagB g = true

private theorem cost_canonAuthPTagQuery_hm55 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t0 : AuthPTag) (hg : CkExactTag t0) (e : Expr pqAtomicOps Γ t0.dom) :
    (canonAuthPTagQuery tightWidths inj t0 e).cost ≤ 55 * (e.cost + t0.qCost) := by
  refine (cost_canonAuthPTagQuery_overhead tightWidths inj hinj t0 e).trans ?_
  have hTW :
      tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  rcases t0 with t | t <;> cases t <;>
    simp only [CkExactTag, auPTagHmExactB, decide_eq_true_eq,
      Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonAuthPTag,
      AutoPqCanonMiscRen.canonAuthPTagOverhead, AutoPqCanonMiscRen.widenPBEOverhead,
      AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost] at hg ⊢ <;>
    (try split_ifs) <;> omega

private theorem cost_canonPrfMkQuery_hm55 {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (hg : MkExactTag g) (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) :
    (canonPrfMkQuery tightWidths g e).cost ≤ 55 * (Comp.query g e).cost := by
  rcases g with t0 | s
  · exact cost_canonAuthPTagQuery_hm55
      (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ => rfl) t0 hg e
  · let s' : ℕ+ := s
    have hs : s'.val = 32 := of_decide_eq_true hg
    have hs32 : (s' + (32 : ℕ+)).val = s'.val + 32 := rfl
    dsimp only [canonPrfMkQuery, Comp.cost, msgKeyPrfOracle] at e ⊢
    have h32 : (32 : ℕ+).val = 32 := rfl
    have hMk : tightWidths.prfMk.val = 32 := rfl
    have h1 := cost_widenPBE_overhead (32 : ℕ+) tightWidths.prfMk (zero32E (Γ := Γ))
    have h2 := cost_widenPBE_overhead (32 : ℕ+) tightWidths.prfMk (fit32VarE s' (Γ := Γ))
    have hW0 : AutoPqCanonMiscRen.widenPBEOverhead (32 : ℕ+) tightWidths.prfMk = 0 := rfl
    rw [hW0, Nat.add_zero] at h1 h2
    have hz0 : (zero32E (Γ := Γ)).cost ≤ 70 := by
      simp only [zero32E, Expr.cost, AtomicPureOp.cost, List.length_replicate, h32]; omega
    have hf0 : (fit32VarE s' (Γ := Γ)).cost ≤ 2 * s'.val + 170 := by
      simp only [fit32VarE, zero32E, Expr.cost, AtomicPureOp.cost,
        List.length_replicate, h32, hs32]; omega
    dsimp only [s'] at hs h2 hf0; clear hs32 s'
    unfold canonSaltE; simp only [Expr.cost]; omega

private theorem canonAuMkC_exact_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (hc : QueriesIn MkExactTag c) :
    (canonPrfMkC tightWidths c).cost ≤ 55 * c.cost := by
  have h := mapQueryComp_cost_le_mul (K := 55) (by decide)
    (fun g e => canonPrfMkQuery tightWidths g e)
    (fun g hg e => cost_canonPrfMkQuery_hm55 g hg e) c hc
  simpa [canonPrfMkC] using h

private theorem qin_exact_ck {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ t} (h : compQueriesB auPTagHmExactB c = true) :
    QueriesIn CkExactTag c :=
  queriesIn_of_compQueriesB auPTagHmExactB (fun _ h => h) c h

private theorem qin_exact_mk {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrfMkIface Γ t} (h : compQueriesB mkExactTagB c = true) :
    QueriesIn MkExactTag c :=
  queriesIn_of_compQueriesB mkExactTagB (fun _ h => h) c h

private theorem qin_shadowInitC_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {u σR sh : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps I Γ (.prod u σR)} {sh0 : Expr pqAtomicOps (.prod u σR :: Γ) sh}
    (hc : QueriesIn U c) :
    QueriesIn U (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowInitC c sh0) :=
  ⟨hc, trivial⟩

private theorem qin_shadowFstC_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps I (σR :: Γ) r} (hc : QueriesIn U c) :
    QueriesIn U (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowFstC (sh := sh) c) :=
  ⟨trivial, Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename hc⟩

private theorem qin_shadowArmC_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {sh A St Q R : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps I [A, St, Q] (.prod R St)}
    (h : QueriesIn U arm) : QueriesIn U (shadowArmC (sh := sh) arm) := by
  dsimp only [shadowArmC]
  exact ⟨trivial, ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename h, trivial⟩⟩

private theorem qin_shadowBindC_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {U : I.Tag → Prop} {sh A St Q R t : Ty pqAtomicSig}
    {body : Comp pqAtomicOps I [A, St, sh, Q] (.prod t sh)}
    {post : Comp pqAtomicOps I [t, A, St, Q] (.prod R St)}
    (hb : QueriesIn U body) (hp : QueriesIn U post) :
    QueriesIn U (shadowBindC body post) := by
  dsimp only [shadowBindC]
  exact ⟨trivial, ⟨trivial, ⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename hb,
    ⟨⟨trivial, Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename hp⟩, trivial⟩⟩⟩⟩

theorem m5MkSend_hp_fix_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    35 * ((canonM5MkSendR S b w hw).init.cost + (canonM5MkSendR S b w hw).finish.cost) ≤
      10850 * (m5MkSendSplitNums S b).cFix + 200000000 := by
  have hiQ : QueriesIn MkExactTag (prfMkSend1KeyKindProgH S b).init := by
    refine qin_shadowInitC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  have hfQ : QueriesIn MkExactTag (prfMkSend1KeyKindProgH S b).finish := by
    refine qin_shadowFstC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  dsimp only [canonM5MkSendR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuMkC_exact_cost_le _ hiQ
  have hf := canonAuMkC_exact_cost_le _ hfQ
  have hf0 := (m5MkSendSplitOK S b).fix_le
  dsimp only [canonPrfMkR, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryRed,
    canonPrfMkC] at hi hf ⊢
  omega

theorem m5MkRecv_hp_fix_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w) :
    35 * ((canonM5MkRecvR S b w hw).init.cost + (canonM5MkRecvR S b w hw).finish.cost) ≤
      10850 * (m5MkRecvSplitNums S b).cFix + 200000000 := by
  have hiQ : QueriesIn MkExactTag (prfMkRecv1KeyKindProgH S b).init := by
    refine qin_shadowInitC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  have hfQ : QueriesIn MkExactTag (prfMkRecv1KeyKindProgH S b).finish :=
    qin_shadowFstC_loc trivial
  dsimp only [canonM5MkRecvR, reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonAuMkC_exact_cost_le _ hiQ
  have hf := canonAuMkC_exact_cost_le _ hfQ
  have hf0 := (m5MkRecvSplitOK S b).fix_le
  dsimp only [canonPrfMkR, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryRed,
    canonPrfMkC] at hi hf ⊢
  omega

/-! ## §3. Tight Per-Kind `costAtS` (`1925 * cOn` Online & `35 * cOff` Offline) for All 4 Arms -/

private theorem ckSendH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn CkExactTag (ckSendKindHandleCH S F) := by
  unfold ckSendKindHandleCH
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck ?_)) (qin_exact_ck ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck ?_)) (qin_exact_ck ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck ?_)) (qin_exact_ck ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck ?_)) (qin_exact_ck ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · exact qin_shadowArmC_loc trivial
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl

private theorem ckRecvH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn CkExactTag (prfCkRecvKindHandleCH S F) := by
  unfold prfCkRecvKindHandleCH
  refine ⟨trivial, qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck ?_)) (qin_exact_ck ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck ?_)) (qin_exact_ck ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck ?_)) (qin_exact_ck ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlAuthPrim (qin_exact_ck ?_)) (qin_exact_ck ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl
  · exact qin_shadowArmC_loc trivial
  · refine qin_shadowArmC_loc (qin_exact_ck ?_); as_aux_lemma => kernel_rfl

private theorem mkSendH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag (mkSendKindHandleCH S F) := by
  unfold mkSendKindHandleCH
  refine qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlPrfMk (qin_exact_mk ?_)) (qin_exact_mk ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlPrfMk (qin_exact_mk ?_)) (qin_exact_mk ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlPrfMk (qin_exact_mk ?_)) (qin_exact_mk ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlPrfMk (qin_exact_mk ?_)) (qin_exact_mk ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · exact qin_shadowArmC_loc trivial
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl

private theorem mkRecvH_handle_exact (S : Setup) (F : AuthKindFuels) :
    QueriesIn MkExactTag (prfMkRecvKindHandleCH S F) := by
  unfold prfMkRecvKindHandleCH
  refine ⟨trivial, qin_dispatchAuthQ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc
      (show QueriesIn MkExactTag (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1 tlPrfMk
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp _) _) from
        qin_liftM5Comp1 tlPrfMk (qin_exact_mk ?_))
      (qin_exact_mk ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc
      (show QueriesIn MkExactTag (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1 tlPrfMk
          (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp _) _) from
        qin_liftM5Comp1 tlPrfMk (qin_exact_mk ?_))
      (qin_exact_mk ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlPrfMk (qin_exact_mk ?_)) (qin_exact_mk ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowBindC_loc (qin_liftM5Comp1 tlPrfMk (qin_exact_mk ?_)) (qin_exact_mk ?_)
    · as_aux_lemma => kernel_rfl
    · as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl
  · exact qin_shadowArmC_loc trivial
  · refine qin_shadowArmC_loc (qin_exact_mk ?_); as_aux_lemma => kernel_rfl

theorem canonM5CkSend_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5CkSendR S b w hw).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonM5CkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (m5CkSendSplitNums S b).cOn := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfCkSend1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert : costAtS (ckSendKindHandleCH S F) ρ ≤ (m5CkSendSplitNums S b).cOn :=
    (prfCkSend1KeyKindProgH_splitCert S b).on_le st t h0
  have hRe : costAtS (canonM5CkSendR S b w hw).handle ρ =
      costAtS (canonAuthPrimC tightWidths (ckSendKindHandleCH S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw) _ ρ
  have h55 : costAtS (canonAuthPrimC tightWidths (ckSendKindHandleCH S F)) ρ ≤
      55 * costAtS (ckSendKindHandleCH S F) ρ := by
    simpa [canonAuthPrimC] using mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
      (fun g hg e => cost_canonAuthPTagQuery_hm55
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
      (ckSendKindHandleCH S F) (ckSendH_handle_exact S F) ρ
  have h1 := le_trans (le_of_eq hRe) (le_trans h55 (Nat.mul_le_mul_left 55 hCert))
  exact le_trans (Nat.mul_le_mul_left 35 h1) (by omega)

theorem canonM5CkRecv_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5CkRecvR S b w hw).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonM5CkRecvR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (m5CkRecvSplitNums S b).cOn := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfCkRecv1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert : costAtS (prfCkRecvKindHandleCH S F) ρ ≤ (m5CkRecvSplitNums S b).cOn :=
    (prfCkRecv1KeyKindProgH_splitCert S b).on_le st t h0
  have hRe : costAtS (canonM5CkRecvR S b w hw).handle ρ =
      costAtS (canonAuthPrimC tightWidths (prfCkRecvKindHandleCH S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw) _ ρ
  have h55 : costAtS (canonAuthPrimC tightWidths (prfCkRecvKindHandleCH S F)) ρ ≤
      55 * costAtS (prfCkRecvKindHandleCH S F) ρ := by
    simpa [canonAuthPrimC] using mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
      (fun g hg e => cost_canonAuthPTagQuery_hm55
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
      (prfCkRecvKindHandleCH S F) (ckRecvH_handle_exact S F) ρ
  have h1 := le_trans (le_of_eq hRe) (le_trans h55 (Nat.mul_le_mul_left 55 hCert))
  exact le_trans (Nat.mul_le_mul_left 35 h1) (by omega)

theorem canonM5MkSend_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5MkSendR S b w hw).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonM5MkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (m5MkSendSplitNums S b).cOn := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfMkSend1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert : costAtS (mkSendKindHandleCH S F) ρ ≤ (m5MkSendSplitNums S b).cOn :=
    (prfMkSend1KeyKindProgH_splitCert S b).on_le st t h0
  have hRe : costAtS (canonM5MkSendR S b w hw).handle ρ =
      costAtS (canonPrfMkC tightWidths (mkSendKindHandleCH S F)) ρ :=
    costAtS_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw) _ ρ
  have h55 : costAtS (canonPrfMkC tightWidths (mkSendKindHandleCH S F)) ρ ≤
      55 * costAtS (mkSendKindHandleCH S F) ρ := by
    simpa [canonPrfMkC] using mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonPrfMkQuery tightWidths g e)
      (fun g e ρ' => by
        rcases g with t0 | _
        · exact pureEval?_canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ _ => rfl) t0 e ρ'
        · rfl)
      (fun g hg e => cost_canonPrfMkQuery_hm55 g hg e)
      (mkSendKindHandleCH S F) (mkSendH_handle_exact S F) ρ
  have h1 := le_trans (le_of_eq hRe) (le_trans h55 (Nat.mul_le_mul_left 55 hCert))
  exact le_trans (Nat.mul_le_mul_left 35 h1) (by omega)

theorem canonM5MkRecv_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5MkRecvR S b w hw).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonM5MkRecvR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (m5MkRecvSplitNums S b).cOn := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [(prfMkRecv1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert : costAtS (prfMkRecvKindHandleCH S F) ρ ≤ (m5MkRecvSplitNums S b).cOn :=
    (prfMkRecv1KeyKindProgH_splitCert S b).on_le st t h0
  have hRe : costAtS (canonM5MkRecvR S b w hw).handle ρ =
      costAtS (canonPrfMkC tightWidths (prfMkRecvKindHandleCH S F)) ρ :=
    costAtS_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw) _ ρ
  have h55 : costAtS (canonPrfMkC tightWidths (prfMkRecvKindHandleCH S F)) ρ ≤
      55 * costAtS (prfMkRecvKindHandleCH S F) ρ := by
    simpa [canonPrfMkC] using mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonPrfMkQuery tightWidths g e)
      (fun g e ρ' => by
        rcases g with t0 | _
        · exact pureEval?_canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e') (fun _ _ _ => rfl) t0 e ρ'
        · rfl)
      (fun g hg e => cost_canonPrfMkQuery_hm55 g hg e)
      (prfMkRecvKindHandleCH S F) (mkRecvH_handle_exact S F) ρ
  have h1 := le_trans (le_of_eq hRe) (le_trans h55 (Nat.mul_le_mul_left 55 hCert))
  exact le_trans (Nat.mul_le_mul_left 35 h1) (by omega)

/-- Generic `mapQueryComp` is the identity on query-free computations. -/
private theorem mapQueryComp_eq_self_of_noQuery {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) →
      Comp pqAtomicOps I Γ (I.cod g))
    {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ u)
    (hz : QueriesIn (fun _ => False) c) :
    mapQueryComp fQ c = c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => exact False.elim hz
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [mapQueryComp]; rw [ih1 hz.1, ih2 hz.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [mapQueryComp]; rw [ih hz]

private theorem dispatchAuthQ_costAtS_off_eq {S : Setup} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) →
      Comp pqAtomicOps I Γ (I.cod g))
    {St : Ty pqAtomicSig}
    {a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12}
    (hzRo : QueriesIn (fun _ => False) armRo)
    (hzRt : QueriesIn (fun _ => False) armRoRoot)
    (st : St.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    let h := dispatchAuthQ (I := I) (Γ := [St, (authCodec S).Q]) (out := .prod (authCodec S).R St)
      (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12
    costAtS (mapQueryComp fQ h) (.cons st (.cons ((authCodec S).qenc t) .nil)) =
      costAtS h (.cons st (.cons ((authCodec S).qenc t) .nil)) := by
  intro h
  let ρ : Env [St, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  cases t with
  | roQuery _ =>
      have hDc : DispatchesToS (mapQueryComp fQ h) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS h ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1
      rw [mapQueryComp_eq_self_of_noQuery fQ (compRename _ armRo)
        (Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename hzRo)]
  | roRootQuery _ _ =>
      have hDc : DispatchesToS (mapQueryComp fQ h) ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hDr : DispatchesToS h ρ _ _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]
      congr 1
      rw [mapQueryComp_eq_self_of_noQuery fQ (compRename _ armRoRoot)
        (Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_compRename hzRt)]
  | _ => cases h1

private theorem shadowArmC_queries_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)) :
    (shadowArmC (sh := sh) arm).queries w ws = arm.queries w ws := by
  simp only [shadowArmC, Comp.queries, compRename_queries]; omega

private theorem ckSend_ro_noQuery (S : Setup) (F : AuthKindFuels) :
    QueriesIn (fun _ => False)
      (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
        (ckSendArm_roQuery S F)) ∧
    QueriesIn (fun _ => False)
      (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
        (ckSendArm_roRootQuery S F)) :=
  ⟨qin_shadowArmC_loc ⟨qin_roM5ShadowArmC aiAuthPrim true F.K_cap _ _, trivial⟩,
   qin_shadowArmC_loc ⟨qin_roRootM5ShadowArmC aiAuthPrim true F.K_cap _ _, trivial⟩⟩

private theorem mkSend_ro_noQuery (S : Setup) (F : AuthKindFuels) :
    QueriesIn (fun _ => False)
      (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
        (mkSendArm_roQuery S F)) ∧
    QueriesIn (fun _ => False)
      (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
        (mkSendArm_roRootQuery S F)) :=
  ⟨qin_shadowArmC_loc ⟨qin_roM5ShadowArmC aiPrfMk true F.K_cap _ _, trivial⟩,
   qin_shadowArmC_loc ⟨qin_roRootM5ShadowArmC aiPrfMk true F.K_cap _ _, trivial⟩⟩

private theorem slot_ro_noQuery {ι : Type} {T : OracleSpec ι}
    (A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T) (F : AuthKindFuels)
    {Q : Ty pqAtomicSig} :
    QueriesIn (fun _ => False)
      (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
        (slotRoArmC (Γ := [Q]) A F.K_cap)) ∧
    QueriesIn (fun _ => False)
      (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
        (slotRoRootArmC (Γ := [Q]) A F.K_cap)) :=
  ⟨qin_shadowArmC_loc ⟨qin_roM5ShadowArmC A false F.K_cap _ _, trivial⟩,
   qin_shadowArmC_loc ⟨trivial, ⟨qin_roRootM5ShadowArmC A false F.K_cap _ _, trivial⟩⟩⟩

private theorem ckSend_ro_queries_zero (S : Setup) (F : AuthKindFuels) :
    (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
      (ckSendArm_roQuery S F)).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
      (ckSendArm_roRootQuery S F)).queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [shadowArmC_queries_loc]; dsimp only [ckSendArm_roQuery, Comp.queries]
    rw [Nat.add_zero]; exact roM5ShadowArmC_queries_zero aiAuthPrim true (fun _ => 1) F.K_cap _ _
  · rw [shadowArmC_queries_loc]; dsimp only [ckSendArm_roRootQuery, Comp.queries]
    rw [Nat.add_zero]; exact roRootM5ShadowArmC_queries_zero aiAuthPrim true (fun _ => 1) F.K_cap _ _

private theorem mkSend_ro_queries_zero (S : Setup) (F : AuthKindFuels) :
    (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
      (mkSendArm_roQuery S F)).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
      (mkSendArm_roRootQuery S F)).queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [shadowArmC_queries_loc]; dsimp only [mkSendArm_roQuery, Comp.queries]
    rw [Nat.add_zero]; exact roM5ShadowArmC_queries_zero aiPrfMk true (fun _ => 1) F.K_cap _ _
  · rw [shadowArmC_queries_loc]; dsimp only [mkSendArm_roRootQuery, Comp.queries]
    rw [Nat.add_zero]; exact roRootM5ShadowArmC_queries_zero aiPrfMk true (fun _ => 1) F.K_cap _ _

private theorem slot_ro_queries_zero {ι : Type} {T : OracleSpec ι}
    (A : Computational.Proofs.SignalPqxdh.AtomicLift.AtomicIface T) (F : AuthKindFuels)
    {Q : Ty pqAtomicSig} :
    (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
      (slotRoArmC (Γ := [Q]) A F.K_cap)).queries (fun _ => 1) (fun _ => 0) = 0 ∧
    (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
      (slotRoRootArmC (Γ := [Q]) A F.K_cap)).queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [shadowArmC_queries_loc]; dsimp only [slotRoArmC, Comp.queries]
    rw [Nat.add_zero]; exact roM5ShadowArmC_queries_zero A false (fun _ => 1) F.K_cap _ _
  · rw [shadowArmC_queries_loc]; dsimp only [slotRoRootArmC, Comp.queries]
    rw [roRootM5ShadowArmC_queries_zero A false (fun _ => 1) F.K_cap _ _]; rfl

theorem canonM5CkSend_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5CkSendR S b w hw).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonM5CkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (m5CkSendSplitNums S b).cOff := by
  let F := AuthKindFuels.ofBudget S b
  have hCert := (prfCkSend1KeyKindProgH_splitCert S b).off_le st t h1
  have hRe : costAtS (canonM5CkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) =
      costAtS (canonAuthPrimC tightWidths (ckSendKindHandleCH S F))
        (.cons st (.cons ((authCodec S).qenc t) .nil)) :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw) _ _
  have hEq : costAtS (canonAuthPrimC tightWidths (ckSendKindHandleCH S F))
        (.cons st (.cons ((authCodec S).qenc t) .nil)) =
      costAtS (ckSendKindHandleCH S F) (.cons st (.cons ((authCodec S).qenc t) .nil)) :=
    dispatchAuthQ_costAtS_off_eq (S := S) (I := pqAuthPrimIface)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (ckSend_ro_noQuery S F).1 (ckSend_ro_noQuery S F).2 st t h1
  refine Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans hEq)) hCert)

theorem canonM5MkSend_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5MkSendR S b w hw).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonM5MkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (m5MkSendSplitNums S b).cOff := by
  let F := AuthKindFuels.ofBudget S b
  have hCert := (prfMkSend1KeyKindProgH_splitCert S b).off_le st t h1
  have hRe : costAtS (canonM5MkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) =
      costAtS (canonPrfMkC tightWidths (mkSendKindHandleCH S F))
        (.cons st (.cons ((authCodec S).qenc t) .nil)) :=
    costAtS_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw) _ _
  have hEq : costAtS (canonPrfMkC tightWidths (mkSendKindHandleCH S F))
        (.cons st (.cons ((authCodec S).qenc t) .nil)) =
      costAtS (mkSendKindHandleCH S F) (.cons st (.cons ((authCodec S).qenc t) .nil)) :=
    dispatchAuthQ_costAtS_off_eq (S := S) (I := pqPrfMkIface)
      (fun g e => canonPrfMkQuery tightWidths g e)
      (mkSend_ro_noQuery S F).1 (mkSend_ro_noQuery S F).2 st t h1
  refine Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans hEq)) hCert)

theorem canonM5CkRecv_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5CkRecvR S b w hw).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonM5CkRecvR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (m5CkRecvSplitNums S b).cOff := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [m5SlotShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert := (prfCkRecv1KeyKindProgH_splitCert S b).off_le st t h1
  have hRe : costAtS (canonM5CkRecvR S b w hw).handle ρ =
      costAtS (canonAuthPrimC tightWidths (prfCkRecvKindHandleCH S F)) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw) _ ρ
  have hEq : costAtS (canonAuthPrimC tightWidths (prfCkRecvKindHandleCH S F)) ρ =
      costAtS (prfCkRecvKindHandleCH S F) ρ := by
    unfold prfCkRecvKindHandleCH canonAuthPrimC
    dsimp only [mapQueryComp, costAtS]
    split_ifs
    · rfl
    · exact congrArg (fun x => (slotHaltedAtomE (.fst .v0)).cost + x + 1)
        (dispatchAuthQ_costAtS_off_eq (S := S) (I := pqAuthPrimIface)
          (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
          (slot_ro_noQuery aiAuthPrim F).1 (slot_ro_noQuery aiAuthPrim F).2 st t h1)
  refine Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans hEq)) hCert)

theorem canonM5MkRecv_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5MkRecvR S b w hw).σ.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1) :
    35 * costAtS (canonM5MkRecvR S b w hw).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      35 * (m5MkRecvSplitNums S b).cOff := by
  let F := AuthKindFuels.ofBudget S b
  let ρ : Env [m5SlotShadowStHTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
  have hCert := (prfMkRecv1KeyKindProgH_splitCert S b).off_le st t h1
  have hRe : costAtS (canonM5MkRecvR S b w hw).handle ρ =
      costAtS (canonPrfMkC tightWidths (prfMkRecvKindHandleCH S F)) ρ :=
    costAtS_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw) _ ρ
  have hEq : costAtS (canonPrfMkC tightWidths (prfMkRecvKindHandleCH S F)) ρ =
      costAtS (prfMkRecvKindHandleCH S F) ρ := by
    unfold prfMkRecvKindHandleCH canonPrfMkC
    dsimp only [mapQueryComp, costAtS]
    split_ifs
    · rfl
    · exact congrArg (fun x => (slotHaltedAtomE (.fst .v0)).cost + x + 1)
        (dispatchAuthQ_costAtS_off_eq (S := S) (I := pqPrfMkIface)
          (fun g e => canonPrfMkQuery tightWidths g e)
          (slot_ro_noQuery aiPrfMk F).1 (slot_ro_noQuery aiPrfMk F).2 st t h1)
  refine Nat.mul_le_mul_left 35 (le_trans (le_of_eq (hRe.trans hEq)) hCert)

/-! ## §4. Offline (`kind t = 1`) `GuardedQueriesWithin` for All 4 Arms -/

private theorem canonMkReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    (reSampC (pqBaseSampFn w hw) (canonPrfMkC tightWidths c)).queries (fun _ => 1) (fun _ => 0) =
      c.queries (fun _ => 1) (fun _ => 0) :=
  (Computational.Proofs.WordRAM.Compile.ReSamp.queries_reSampC (I := pqPrfMkIface)
    (f := pqBaseSampFn w hw) (fun _ => 1) (fun _ => 0) (canonPrfMkC tightWidths c)).trans
    (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonPrfMkC_queries tightWidths
      (fun _ => rfl) (fun _ => rfl) c)

private theorem dispatchAuthQ_mapQuery_guarded_kind1_loc {ι₁ : Type} {T₁ : OracleSpec ι₁}
    {I₁ : Iface pqAtomicSig T₁} (S : Setup) (f : SampFn I₁)
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I₁.Tag), Expr pqAtomicOps Γ (I₁.dom g) →
      Comp pqAtomicOps I₁ Γ (I₁.cod g))
    (hQ : ∀ {Γ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig} (c : Comp pqAtomicOps I₁ Γ u),
      (reSampC f (mapQueryComp fQ c)).queries (fun _ => 1) (fun _ => 0) =
        c.queries (fun _ => 1) (fun _ => 0))
    {St : Ty pqAtomicSig}
    (A : AnsPred (reSampI I₁ f)) (Q : ∀ g : I₁.Tag, (I₁.dom g).denote → Prop) (Q_cap : ℕ)
    (s : St.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1)
    {a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12}
    (hzRo : armRo.queries (fun _ => 1) (fun _ => 0) = 0)
    (hzRt : armRoRoot.queries (fun _ => 1) (fun _ => 0) = 0) :
    GuardedQueriesWithin (reSampI I₁ f) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC f (mapQueryComp fQ
        (dispatchAuthQ (I := I₁) (Γ := [St, (authCodec S).Q]) (out := .prod (authCodec S).R St)
          (.var (.succ .zero)) a1 a2 a3 a4 a5 a6 a7 a8 armRo armRoRoot a11 a12)))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  cases t with
  | roQuery sec =>
      dsimp only [dispatchAuthQ, mapQueryComp, reSampC, wireEval, authCodec,
        _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      change (reSampC f (mapQueryComp fQ (compRename _ armRo))).queries (fun _ => 1) (fun _ => 0) = 0
      rw [hQ]; exact (compRename_queries _ _ _ armRo).trans hzRo
  | roRootQuery rk dh =>
      dsimp only [dispatchAuthQ, mapQueryComp, reSampC, wireEval, authCodec,
        _root_.SignalPqxdh.Costed.authQenc, Expr.eval, Env.get, Expr.v0]
      refine guardedQueriesWithin_of_queries_zero A Q Q_cap _ _ ?_
      change (reSampC f (mapQueryComp fQ (compRename _ armRoRoot))).queries (fun _ => 1) (fun _ => 0) = 0
      rw [hQ]; exact (compRename_queries _ _ _ armRoRoot).trans hzRt
  | _ => cases hk

set_option linter.style.haveILetI false in
theorem canonM5CkSend_handle_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    letI := (kiPrWS w hw).domCodec
    letI := (kiPrWS w hw).pairCodec
    ∀ (s : (canonM5CkSendR S b w hw).σ.denote) (t : AuthQuery S), (authGame S).kind t = 1 →
      GuardedQueriesWithin (kiPrJ w hw)
        (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw))
          (pqPrimAnsBudget ∘ (kiPrWS w hw).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw g x y)
        AuCkShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
        (wireEval (canonM5CkSendR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  intro s t hk
  let F := AuthKindFuels.ofBudget S b
  exact dispatchAuthQ_mapQuery_guarded_kind1_loc S (pqBaseSampFn w hw)
    (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun c => canonPrimReSamp_queries_unit w hw c) _ AuCkShortDom
    (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) s t hk
    (ckSend_ro_queries_zero S F).1 (ckSend_ro_queries_zero S F).2

set_option linter.style.haveILetI false in
theorem canonM5CkRecv_handle_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    letI := (kiPrWS w hw).domCodec
    letI := (kiPrWS w hw).pairCodec
    ∀ (s : (canonM5CkRecvR S b w hw).σ.denote) (t : AuthQuery S), (authGame S).kind t = 1 →
      GuardedQueriesWithin (kiPrJ w hw)
        (fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw))
          (pqPrimAnsBudget ∘ (kiPrWS w hw).wireIso.toQ) ⟨g, x⟩ y ∧ auCkAns w hw g x y)
        AuCkShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
        (wireEval (canonM5CkRecvR S b w hw).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  intro s t hk
  let F := AuthKindFuels.ofBudget S b
  change GuardedQueriesWithin (kiPrJ w hw) _ AuCkShortDom (fun _ => 1) _
    (wireEval (reSampC (pqBaseSampFn w hw) (canonAuthPrimC tightWidths (prfCkRecvKindHandleCH S F)))
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
  unfold prfCkRecvKindHandleCH canonAuthPrimC
  dsimp only [mapQueryComp, reSampC, wireEval]
  split_ifs
  · exact guardedQueriesWithin_of_queries_zero _ AuCkShortDom _
      (Comp.ret (I := kiPrJ w hw) (Γ := [m5SlotShadowStHTy, (authCodec S).Q])
        (.pair Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE .v0))
      (.cons s (.cons ((authCodec S).qenc t) .nil)) rfl
  · exact dispatchAuthQ_mapQuery_guarded_kind1_loc S (pqBaseSampFn w hw)
      (fun g e => canonAuthPTagQuery tightWidths (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun c => canonPrimReSamp_queries_unit w hw c) _ AuCkShortDom
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) s t hk
      (slot_ro_queries_zero aiAuthPrim F).1 (slot_ro_queries_zero aiAuthPrim F).2

set_option linter.style.haveILetI false in
theorem canonM5MkSend_handle_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 6 ≤ w) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw
    letI := (auMkWS w hw).domCodec
    letI := (auMkWS w hw).pairCodec
    ∀ (s : (canonM5MkSendR S b w hw0).σ.denote) (t : AuthQuery S), (authGame S).kind t = 1 →
      GuardedQueriesWithin (auMkJ w hw)
        (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw))
          (pqChalAnsBudget ∘ (auMkWS w hw).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
        AuMkShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
        (wireEval (canonM5MkSendR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only
  intro s t hk
  let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw
  let F := AuthKindFuels.ofBudget S b
  exact dispatchAuthQ_mapQuery_guarded_kind1_loc S (pqBaseSampFn w hw0)
    (fun g e => canonPrfMkQuery tightWidths g e)
    (fun c => canonMkReSamp_queries_unit w hw0 c) _ AuMkShortDom
    (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) s t hk
    (mkSend_ro_queries_zero S F).1 (mkSend_ro_queries_zero S F).2

set_option linter.style.haveILetI false in
theorem canonM5MkRecv_handle_kind1_guarded (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 6 ≤ w) :
    let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw
    letI := (auMkWS w hw).domCodec
    letI := (auMkWS w hw).pairCodec
    ∀ (s : (canonM5MkRecvR S b w hw0).σ.denote) (t : AuthQuery S), (authGame S).kind t = 1 →
      GuardedQueriesWithin (auMkJ w hw)
        (fun g x y => ShortAnsAt (wireSpec (auMkJ w hw))
          (pqChalAnsBudget ∘ (auMkWS w hw).wireIso.toQ) ⟨g, x⟩ y ∧ auMkAns w hw0 g x y)
        AuMkShortDom (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
        (wireEval (canonM5MkRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  dsimp only
  intro s t hk
  let hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw
  let F := AuthKindFuels.ofBudget S b
  change GuardedQueriesWithin (auMkJ w hw) _ AuMkShortDom (fun _ => 1) _
    (wireEval (reSampC (pqBaseSampFn w hw0) (canonPrfMkC tightWidths (prfMkRecvKindHandleCH S F)))
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
  unfold prfMkRecvKindHandleCH canonPrfMkC
  dsimp only [mapQueryComp, reSampC, wireEval]
  split_ifs
  · let cmRet : Comp pqAtomicOps (auMkJ w hw) [m5SlotShadowStHTy, (authCodec S).Q]
        (.prod (authCodec S).R m5SlotShadowStHTy) :=
      .ret (.pair Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.aNoneAtomicE .v0)
    exact guardedQueriesWithin_of_queries_zero (I₁ := auMkJ w hw) _ AuMkShortDom _
      cmRet (.cons s (.cons ((authCodec S).qenc t) .nil)) rfl
  · exact dispatchAuthQ_mapQuery_guarded_kind1_loc S (pqBaseSampFn w hw0)
      (fun g e => canonPrfMkQuery tightWidths g e)
      (fun c => canonMkReSamp_queries_unit w hw0 c) _ AuMkShortDom
      (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1) s t hk
      (slot_ro_queries_zero aiPrfMk F).1 (slot_ro_queries_zero aiPrfMk F).2

/-! ## §5. `wireRedR_queryCaps` for `mkSend` & `mkRecv` (`![S.N_recv_tot + 1, primQueryBudget S b]`) -/

section MkQueryCaps

private def wtMkPrf : pqPrfMkIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private noncomputable def mkP0 (f : SampFn pqPrfMkIface) :
    (unifSpec + wireSpec (reSampI pqPrfMkIface f)).Domain → Bool :=
  wirePred ((pqPrfMkWireSecW tightWidths).reSamp f) (mkChalPreds 0)

private theorem mkP0_inl (f : SampFn pqPrfMkIface) (u0 : ℕ) : ¬(mkP0 f (.inl u0) = true) := by
  simp [mkP0, wirePred]

private theorem mkP0_wt (f : SampFn pqPrfMkIface) (g : (reSampI pqPrfMkIface f).Tag)
    (x : ((reSampI pqPrfMkIface f).dom g).denote) (h : mkP0 f (.inr ⟨g, x⟩) = true) :
    1 ≤ wtMkPrf g := by
  rcases g with _ | _
  · simp [mkP0, wirePred, Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec.reSamp,
      pqPrfMkWireSecW, mkChalPreds] at h
  · exact le_rfl

private theorem ql_to_qb {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {Post : α → ℕ → Prop} {oa : OracleComp spec α} {n : ℕ}
    (h : QueriesLeave P Post oa n) : IsQueryBoundP oa (fun q => P q = true) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact isQueryBoundP_pure _ _ n
  | query_bind q k ih =>
      simp only [QueriesLeave, OracleComp.construct_query_bind] at h
      rw [OracleComp.isQueryBoundP_query_bind_iff]
      by_cases hP : P q = true
      · simp only [hP, not_true_eq_false, false_or, ↓reduceIte] at h ⊢
        exact ⟨h.1, fun u => ih u (h.2 u)⟩
      · have hPf : P q = false := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
        exact fun u => ih u (h u)

private theorem ql_mono {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {Post₁ Post₂ : α → ℕ → Prop}
    (hImp : ∀ a r, Post₁ a r → Post₂ a r) {oa : OracleComp spec α} {n : ℕ}
    (h : QueriesLeave P Post₁ oa n) : QueriesLeave P Post₂ oa n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => exact hImp a n h
  | query_bind q k ih =>
      simp only [QueriesLeave, OracleComp.construct_query_bind] at h ⊢
      by_cases hP : P q = true
      · simp only [hP, ↓reduceIte] at h ⊢; exact ⟨h.1, fun u => ih u (h.2 u)⟩
      · have hPf : P q = false := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact fun u => ih u (h u)

private theorem ql_bind {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : spec.Domain → Bool} {Mid : α → ℕ → Prop} {Post : β → ℕ → Prop}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {n : ℕ}
    (h1 : QueriesLeave P Mid oa n)
    (h2 : ∀ a r, Mid a r → QueriesLeave P Post (ob a) r) :
    QueriesLeave P Post (oa >>= ob) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simpa only [pure_bind] using h2 a n h1
  | query_bind q k ih =>
      simp only [QueriesLeave, OracleComp.construct_query_bind] at h1
      rw [bind_assoc]
      simp only [QueriesLeave, OracleComp.construct_query_bind]
      by_cases hP : P q = true
      · simp only [hP, ↓reduceIte] at h1 ⊢; exact ⟨h1.1, fun u => ih u (h1.2 u)⟩
      · have hPf : P q = false := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact fun u => ih u (h1 u)

private theorem ql_map {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {P : spec.Domain → Bool} {Post : β → ℕ → Prop} (f : α → β)
    {oa : OracleComp spec α} {n : ℕ}
    (h : QueriesLeave P (fun a r => Post (f a) r) oa n) :
    QueriesLeave P Post (f <$> oa) n := by
  rw [map_eq_bind_pure_comp]
  exact ql_bind h (fun a r hr => hr)

private theorem ql_of_bound {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {oa : OracleComp spec α} {k n : ℕ}
    (hB : IsQueryBoundP oa (fun q => P q = true) k) (hkn : k ≤ n) :
    QueriesLeave P (fun a r => a ∈ support oa ∧ n - k ≤ r) oa n := by
  induction oa using OracleComp.inductionOn generalizing k n with
  | pure a => exact ⟨by simp, Nat.sub_le n k⟩
  | query_bind q f ih =>
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hB
      simp only [QueriesLeave, OracleComp.construct_query_bind]
      by_cases hP : P q = true
      · simp only [hP, not_true_eq_false, false_or, ↓reduceIte] at hB ⊢
        refine ⟨by omega, fun u => ?_⟩
        refine ql_mono (fun a r ⟨ha, hr⟩ => ⟨?_, by omega⟩) (ih u (hB.2 u) (by omega))
        rw [mem_support_bind_iff]
        exact ⟨u, by simp, ha⟩
      · have hPf : P q = false := Bool.eq_false_iff.mpr hP
        simp only [hPf, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hB ⊢
        intro u
        refine ql_mono (fun a r ⟨ha, hr⟩ => ⟨?_, hr⟩) (ih u (hB u) hkn)
        rw [mem_support_bind_iff]
        exact ⟨u, by simp, ha⟩

private theorem ql_of_zero {ι : Type} {spec : OracleSpec ι} {α : Type}
    {P : spec.Domain → Bool} {oa : OracleComp spec α} {n : ℕ}
    (hB : IsQueryBoundP oa (fun q => P q = true) 0) :
    QueriesLeave P (fun a r => a ∈ support oa ∧ n ≤ r) oa n := by
  simpa only [Nat.sub_zero] using ql_of_bound hB (Nat.zero_le n)

private theorem canonPrfMkC_queries_wtMkPrf {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    (canonPrfMkC tightWidths c).queries wtMkPrf (fun _ => 0) = c.queries wtMkPrf (fun _ => 0) :=
  Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.canonPrfMkC_queries tightWidths
    (fun _ => rfl) (fun _ => rfl) c

private theorem wireEval_mk_qb (f : SampFn pqPrfMkIface) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) (ρ : Env Γ) :
    IsQueryBoundP (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ)
      (fun q => mkP0 f q = true) (c.queries wtMkPrf (fun _ => 0)) := by
  have h1 := Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes.wireEval_weighted_queryBound
    (J := reSampI pqPrfMkIface f) (P := fun q => mkP0 f q = true) wtMkPrf (mkP0_inl f) (mkP0_wt f)
    (reSampC f (canonPrfMkC tightWidths c)) ρ
  have hq : (reSampC f (canonPrfMkC tightWidths c)).queries (I := reSampI pqPrfMkIface f) wtMkPrf (fun _ => 0) =
      c.queries wtMkPrf (fun _ => 0) :=
    (Computational.Proofs.WordRAM.Compile.ReSamp.queries_reSampC (I := pqPrfMkIface) (f := f)
      wtMkPrf (fun _ => 0) (canonPrfMkC tightWidths c)).trans (canonPrfMkC_queries_wtMkPrf c)
  rwa [hq] at h1

private theorem ql_wireEval_mk (f : SampFn pqPrfMkIface) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrfMkIface Γ t) (ρ : Env Γ) {k n : ℕ}
    (hk : c.queries wtMkPrf (fun _ => 0) ≤ k) (hkn : k ≤ n) :
    QueriesLeave (mkP0 f)
      (fun a r => a ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ) ∧ n - k ≤ r)
      (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ) n :=
  ql_of_bound ((wireEval_mk_qb f c ρ).mono hk) hkn

private theorem fin2_cases_loc {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j := by
  intro j; fin_cases j <;> [exact h0; exact h1]

/-! ### Shared `canonPrfMkC` Renaming & `dispatchAuthQ` Unfolding Helpers -/

private theorem castPB_exprRename_loc {a b : ℕ+} (h : a = b) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT a)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.castPB h e) =
      CanonComp.castPB h (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  cases h; rfl

private theorem widenPBE_exprRename_loc (k M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (CanonComp.PBT k)) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenPBE k M e) =
      CanonComp.widenPBE k M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenPBE
  split_ifs with h hlt
  · exact castPB_exprRename_loc h ξ e
  · exact castPB_exprRename_loc (CanonComp.k_add_pnatSub hlt) ξ _
  · rfl

private theorem widenSigDom_exprRename_loc (m M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.prod (CanonComp.PBT m) (CanonComp.PBT 64)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSigDom m M e) =
      CanonComp.widenSigDom m M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSigDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
      Computational.Proofs.SignalPqxdh.AtomicLift.liftRen]
    rw [widenPBE_exprRename_loc]; rfl

private theorem widenSpqrRecvDom_exprRename_loc (c M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (CanonComp.PBT c))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenSpqrRecvDom c M e) =
      CanonComp.widenSpqrRecvDom c M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenSpqrRecvDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
      Computational.Proofs.SignalPqxdh.AtomicLift.liftRen]
    rw [widenPBE_exprRename_loc]; rfl

private theorem widenDmkDom_exprRename_loc (s M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁ (.prod (CanonComp.PBT 32) (.opt (CanonComp.PBT s)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenDmkDom s M e) =
      CanonComp.widenDmkDom s M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenDmkDom
  split_ifs with h
  · cases h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
      Computational.Proofs.SignalPqxdh.AtomicLift.liftRen]
    rw [widenPBE_exprRename_loc]; rfl

private theorem widenAeadDom_exprRename_loc (a b A B : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t)
    (e : Expr pqAtomicOps Δ₁
      (.prod _root_.SignalPqxdh.Costed.msgKeysT (.prod (CanonComp.PBT a) (CanonComp.PBT b)))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.widenAeadDom a b A B e) =
      CanonComp.widenAeadDom a b A B (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  unfold CanonComp.widenAeadDom
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
      Computational.Proofs.SignalPqxdh.AtomicLift.liftRen]
    rw [widenPBE_exprRename_loc, widenPBE_exprRename_loc]; rfl

private theorem canonSaltE_exprRename_loc (s M : ℕ+) {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Δ₁ t → Var Δ₂ t) (e : Expr pqAtomicOps Δ₁ (.opt (CanonComp.PBT s))) :
    Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ (CanonComp.canonSaltE s M e) =
      CanonComp.canonSaltE s M (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) := by
  dsimp only [CanonComp.canonSaltE, Computational.Proofs.SignalPqxdh.AtomicLift.exprRename]
  rw [widenPBE_exprRename_loc, widenPBE_exprRename_loc]; rfl

private theorem reSampC_compRename_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps I Δ₁ τ) :
    reSampC f (compRename ξ c0) = compRename ξ (reSampC f c0) := by
  induction c0 generalizing Δ₂ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 _) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 _) (ih2 _)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 _) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 _) (ih2 _)
  | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih _)
  | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih _)
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih _)
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih _)
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih _)
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih _)

private theorem canonPrfMkQ_compRename_loc {Δ₁ Δ₂ : List (Ty pqAtomicSig)}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (g : pqPrfMkIface.Tag)
    (e : Expr pqAtomicOps Δ₁ (pqPrfMkIface.dom g)) :
    CanonComp.canonPrfMkQuery tightWidths g (Computational.Proofs.SignalPqxdh.AtomicLift.exprRename ξ e) =
      compRename ξ (CanonComp.canonPrfMkQuery tightWidths g e) := by
  rcases g with t0 | s0
  · rcases t0 with t1 | t1
    · cases t1 with
      | sigSign m =>
          exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inl (.sigSign tightWidths.sig))))
            (widenSigDom_exprRename_loc m tightWidths.sig ξ e).symm
      | sigVerify m =>
          exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inl (.sigVerify tightWidths.sig))))
            (widenSigDom_exprRename_loc m tightWidths.sig ξ e).symm
      | hkdfDerive96 m =>
          exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inl (.hkdfDerive96 tightWidths.hkdf))))
            (widenPBE_exprRename_loc m tightWidths.hkdf ξ e).symm
      | _ => rfl
    · cases t1 with
      | rootCreateChain | chainKdfSeed | chainKdfNext => rfl
      | spqrInitSend p c =>
          dsimp only [CanonComp.canonPrfMkQuery, CanonComp.canonAuthPTagQuery]
          split_ifs with h
          · obtain ⟨rfl, rfl⟩ := h; rfl
          · refine congrArg
              (Comp.bind (Comp.query (I := pqPrfMkIface) (Sum.inl (.inr (.spqrInitSend tightWidths.spqrP tightWidths.spqrC))) _))
              (congrArg Comp.ret ?_)
            dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
              Computational.Proofs.SignalPqxdh.AtomicLift.liftRen]
            rw [widenPBE_exprRename_loc, widenPBE_exprRename_loc]; rfl
      | spqrInitRecv p c =>
          dsimp only [CanonComp.canonPrfMkQuery, CanonComp.canonAuthPTagQuery]
          split_ifs with hp
          · subst hp
            exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC))))
              (widenSpqrRecvDom_exprRename_loc c tightWidths.spqrRecvC ξ e).symm
          · refine congrArg₂ Comp.bind
              (congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inr (.spqrInitRecv tightWidths.spqrP tightWidths.spqrRecvC))))
                (widenSpqrRecvDom_exprRename_loc c tightWidths.spqrRecvC ξ e).symm)
              (congrArg Comp.ret ?_)
            dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
              Computational.Proofs.SignalPqxdh.AtomicLift.liftRen]
            rw [widenPBE_exprRename_loc]; rfl
      | deriveMsgKeys s =>
          exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inr (.deriveMsgKeys tightWidths.dmk))))
            (widenDmkDom_exprRename_loc s tightWidths.dmk ξ e).symm
      | aeadEnc a m c =>
          dsimp only [CanonComp.canonPrfMkQuery, CanonComp.canonAuthPTagQuery]
          split_ifs with hc
          · subst hc
            exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))))
              (widenAeadDom_exprRename_loc a m tightWidths.encA tightWidths.encM ξ e).symm
          · refine congrArg₂ Comp.bind
              (congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inr (.aeadEnc tightWidths.encA tightWidths.encM tightWidths.encC))))
                (widenAeadDom_exprRename_loc a m tightWidths.encA tightWidths.encM ξ e).symm)
              (congrArg Comp.ret ?_)
            rw [widenPBE_exprRename_loc]; rfl
      | aeadDec a c m =>
          dsimp only [CanonComp.canonPrfMkQuery, CanonComp.canonAuthPTagQuery]
          split_ifs with hm
          · subst hm
            exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))))
              (widenAeadDom_exprRename_loc a c tightWidths.decA tightWidths.decC ξ e).symm
          · refine congrArg₂ Comp.bind
              (congrArg (Comp.query (I := pqPrfMkIface) (Sum.inl (.inr (.aeadDec tightWidths.decA tightWidths.decC tightWidths.decM))))
                (widenAeadDom_exprRename_loc a c tightWidths.decA tightWidths.decC ξ e).symm)
              (congrArg Comp.ret ?_)
            dsimp only [Computational.Proofs.SignalPqxdh.AtomicLift.exprRename,
              Computational.Proofs.SignalPqxdh.AtomicLift.liftRen]
            rw [widenPBE_exprRename_loc]; rfl
  · exact congrArg (Comp.query (I := pqPrfMkIface) (Sum.inr tightWidths.prfMk))
      (canonSaltE_exprRename_loc s0 tightWidths.prfMk ξ e).symm

private theorem mapQueryComp_canonPrfMk_compRename {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ) :
    canonPrfMkC tightWidths (compRename ξ c0) = compRename ξ (canonPrfMkC tightWidths c0) := by
  induction c0 generalizing Δ₂ with
  | ret _ | sample _ _ => rfl
  | query g e => exact canonPrfMkQ_compRename_loc ξ g e
  | bind _ _ ih1 ih2 => exact congrArg₂ Comp.bind (ih1 _) (ih2 _)
  | ite _ _ _ ih1 ih2 => exact congrArg₂ (Comp.ite _) (ih1 _) (ih2 _)
  | caseOpt _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseOpt _) (ih1 _) (ih2 _)
  | caseSum _ _ _ ih1 ih2 => exact congrArg₂ (Comp.caseSum _) (ih1 _) (ih2 _)
  | iter n _ _ ih => exact congrArg (Comp.iter n _) (ih _)
  | findM K _ _ ih => exact congrArg (Comp.findM K _) (ih _)
  | anyM K _ _ ih => exact congrArg (Comp.anyM K _) (ih _)
  | mapM K _ _ ih => exact congrArg (Comp.mapM K _) (ih _)
  | consumeFirstM K _ _ _ ih => exact congrArg (fun q => Comp.consumeFirstM K _ q _) (ih _)
  | foldM K _ _ _ ih => exact congrArg (Comp.foldM K _ _) (ih _)

private theorem reSamp_canonPrfMk_compRename (f : SampFn pqPrfMkIface)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ) :
    reSampC f (canonPrfMkC tightWidths (compRename ξ c0)) =
      compRename ξ (reSampC f (canonPrfMkC tightWidths c0)) :=
  (congrArg (reSampC f) (mapQueryComp_canonPrfMk_compRename ξ c0)).trans
    (reSampC_compRename_loc f ξ _)

private theorem wireEval_reSamp_canonPrfMk_rename (f : SampFn pqPrfMkIface)
    {Δ₁ Δ₂ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (ξ : ∀ {a}, Var Δ₁ a → Var Δ₂ a) (c0 : Comp pqAtomicOps pqPrfMkIface Δ₁ τ)
    (ρ : Env Δ₁) (ρ' : Env Δ₂) (hρ : ∀ {a} (v : Var Δ₁ a), ρ'.get (ξ v) = ρ.get v) :
    wireEval (reSampC f (canonPrfMkC tightWidths (compRename ξ c0))) ρ' =
      wireEval (reSampC f (canonPrfMkC tightWidths c0)) ρ :=
  (congrArg (fun k => wireEval k ρ') (reSamp_canonPrfMk_compRename f ξ c0)).trans
    (Computational.Proofs.WordRAM.Compile.NatRangeCut.wireEval_rename _ ξ ρ ρ' hρ)

private theorem wireEval_reSamp_canonPrfMk_shadowArmC (f : SampFn pqPrfMkIface)
    {a σR sh r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (arm : Comp pqAtomicOps pqPrfMkIface (a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (shadowArmC arm))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (canonPrfMkC tightWidths arm)) (.cons xv (.cons st.1 ρ)) >>=
        fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2))) := by
  dsimp only [shadowArmC, canonPrfMkC, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
  simp only [pure_bind]
  exact congrArg (fun m => m >>= fun (r0 : r.denote × σR.denote) => pure (r0.1, (r0.2, st.2)))
    (wireEval_reSamp_canonPrfMk_rename f _ arm _ _ (fun {_} v => by cases v with | zero => rfl | succ v => cases v <;> rfl))

private theorem wireEval_reSamp_canonPrfMk_shadowBindC (f : SampFn pqPrfMkIface)
    {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (pre : Comp pqAtomicOps pqPrfMkIface (a :: σR :: sh :: Γ) (.prod t sh))
    (post : Comp pqAtomicOps pqPrfMkIface (t :: a :: σR :: Γ) (.prod r σR))
    (xv : a.denote) (st : (Ty.prod σR sh).denote) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (shadowBindC pre post))) (.cons xv (.cons st ρ)) =
      (wireEval (reSampC f (canonPrfMkC tightWidths pre)) (.cons xv (.cons st.1 (.cons st.2 ρ))) >>=
        fun (p : t.denote × sh.denote) =>
          wireEval (reSampC f (canonPrfMkC tightWidths post)) (.cons p.1 (.cons xv (.cons st.1 ρ))) >>=
            fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2))) := by
  dsimp only [shadowBindC, canonPrfMkC, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
  simp only [pure_bind]
  have hPre := wireEval_reSamp_canonPrfMk_rename f
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shPreRen (σH := .prod σR sh))
    pre (.cons xv (.cons st.1 (.cons st.2 ρ))) (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ))))
    (fun {_} v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl)
  refine (congrArg (fun m => m >>= _) hPre).trans ?_
  congr 1; ext p
  exact congrArg (fun m => m >>= fun (q0 : r.denote × σR.denote) => pure (q0.1, (q0.2, p.2)))
    (wireEval_reSamp_canonPrfMk_rename f
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shPostRen (p := .prod t sh) (sh := sh) (σH := .prod σR sh))
      post (.cons p.1 (.cons xv (.cons st.1 ρ)))
      (.cons p.1 (.cons p (.cons st.2 (.cons st.1 (.cons xv (.cons st ρ))))))
      (fun {_} v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v <;> rfl))

private theorem wireEval_reSamp_canonPrfMk_liftM5Comp1 (f : SampFn pqPrfMkIface)
    {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a))
    (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1 tlPrfMk c e))) ρ =
      wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c))) (.cons (e.eval ρ) .nil) := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1,
    canonPrfMkC, mapQueryComp, reSampC, wireEval]
  simp only [pure_bind]
  exact wireEval_reSamp_canonPrfMk_rename f _ (mapComp tlPrfMk c) (.cons (e.eval ρ) .nil)
    (.cons (e.eval ρ) ρ) (fun {_} v => by cases v with | zero => rfl | succ v => nomatch v)

private noncomputable def dispMkEval (S : Setup) {σ out : Ty pqAtomicSig}
    (f : SampFn pqPrfMkIface) (ρ : Env [σ, (authCodec S).Q])
    (a0 a1 : Comp pqAtomicOps pqPrfMkIface [.nat, σ, (authCodec S).Q] out)
    (a2 : Comp pqAtomicOps pqPrfMkIface [.prod .nat .nat, σ, (authCodec S).Q] out)
    (a3 : Comp pqAtomicOps pqPrfMkIface [.prod .nat (.prod .nat .nat), σ, (authCodec S).Q] out)
    (a4 a5 : Comp pqAtomicOps pqPrfMkIface [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy, σ, (authCodec S).Q] out)
    (a6 a7 : Comp pqAtomicOps pqPrfMkIface [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy, σ, (authCodec S).Q] out)
    (a8 : Comp pqAtomicOps pqPrfMkIface [ReductionDsl.PB 192, σ, (authCodec S).Q] out)
    (a9 : Comp pqAtomicOps pqPrfMkIface [.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32), σ, (authCodec S).Q] out)
    (a10 : Comp pqAtomicOps pqPrfMkIface [.unit, σ, (authCodec S).Q] out)
    (a11 : Comp pqAtomicOps pqPrfMkIface [ReductionDsl.PB 32, σ, (authCodec S).Q] out)
    (qv : (authCodec S).Q.denote) :
    OracleComp (unifSpec + wireSpec (reSampI pqPrfMkIface f)) out.denote :=
  match qv with
  | .inl x => wireEval (reSampC f (canonPrfMkC tightWidths a0)) (.cons x ρ)
  | .inr (.inl x) => wireEval (reSampC f (canonPrfMkC tightWidths a1)) (.cons x ρ)
  | .inr (.inr (.inl x)) => wireEval (reSampC f (canonPrfMkC tightWidths a2)) (.cons x ρ)
  | .inr (.inr (.inr (.inl x))) => wireEval (reSampC f (canonPrfMkC tightWidths a3)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inl x)))) => wireEval (reSampC f (canonPrfMkC tightWidths a4)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => wireEval (reSampC f (canonPrfMkC tightWidths a5)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) => wireEval (reSampC f (canonPrfMkC tightWidths a6)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a7)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a8)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a9)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a10)) (.cons x ρ)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) => wireEval (reSampC f (canonPrfMkC tightWidths a11)) (.cons x ρ)

private theorem wireEval_reSamp_canonPrfMk_dispatchAuthQ (S : Setup) {σ out : Ty pqAtomicSig}
    (f : SampFn pqPrfMkIface) (st : σ.denote) (q : (authCodec S).Q.denote)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) :
    wireEval (reSampC f (canonPrfMkC tightWidths
        (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) (.cons st (.cons q .nil)) =
      dispMkEval S f (.cons st (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 q := by
  dsimp only [dispatchAuthQ, dispMkEval, canonPrfMkC, mapQueryComp, reSampC, wireEval, Expr.eval, Env.get]
  rcases q with x | x | x | x | x | x | x | x | x | x | x | x
  · rfl
  all_goals
    dsimp only [wireEval, Expr.eval, Env.get, ReductionDsl.Expr.v0]
    exact wireEval_reSamp_canonPrfMk_rename f _ _ (.cons x (.cons st (.cons _ .nil))) _
      (fun {_} v => by cases v <;> rfl)

private theorem dispMk_elim (S : Setup) {σ out : Ty pqAtomicSig}
    (f : SampFn pqPrfMkIface) (st : σ.denote) (q : (authCodec S).Q.denote)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
    {P : OracleComp (unifSpec + wireSpec (reSampI pqPrfMkIface f)) out.denote → Prop}
    (h : P (dispMkEval S f (.cons st (.cons q .nil)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 q)) :
    P (wireEval (reSampC f (canonPrfMkC tightWidths
        (dispatchAuthQ (Γ := [σ, (authCodec S).Q]) (out := out) (.var (.succ .zero))
          a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))) (.cons st (.cons q .nil))) :=
  (wireEval_reSamp_canonPrfMk_dispatchAuthQ S f st q a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11).symm ▸ h

private def legacyMkWt : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem liftPrimComp_queries_zero_loc
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c).queries legacyMkWt (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 => simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, Comp.queries, ih1, ih2]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, Comp.queries, ih1, ih2, max_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, Comp.queries, ih, Nat.mul_zero]

private theorem queryDeriveMk_queries_loc
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ
      (.opt (_root_.SignalPqxdh.LegacyCosted.B 32))) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryDeriveMk e).queries
      legacyMkWt (fun _ => 0) = 1 := rfl

/-! ### Part A: `m5MkRecv_wireRedR_queryCaps` (`0` chal on init/finish/non-recv, `≤ 1` on recv) -/

private theorem compQueries_wtMkPrf_zero_of_B {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (hB : compQueriesB (fun g => decide (wtMkPrf g = 0)) c = true) :
    c.queries wtMkPrf (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query g _ => exact of_decide_eq_true hB
  | bind c k ihc ihk =>
      simp only [compQueriesB, Bool.and_eq_true] at hB
      simp only [Comp.queries, ihc hB.1, ihk hB.2]
  | ite _ c k ihc ihk | caseOpt _ c k ihc ihk | caseSum _ c k ihc ihk =>
      simp only [compQueriesB, Bool.and_eq_true] at hB
      simp only [Comp.queries, ihc hB.1, ihk hB.2, max_self]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [Comp.queries, ih hB, Nat.mul_zero]

private theorem wireRedR_reSamp_canonPrfMk_eq {S : Setup} (f : SampFn pqPrfMkIface)
    (R : CostedReduction pqAtomicOps pqPrfMkIface (authSpec S) (authCodec S) .unit .unit .bool .bool)
    (oa : OracleComp (unifSpec + authSpec S) Bool) :
    wireRedR (reSampR f (canonPrfMkR tightWidths R)) (fun _ => oa) () =
      wireRed (wireEval (reSampC f (canonPrfMkC tightWidths R.init)) (.cons () .nil))
        (wireHandlerImpl (C := authCodec S) (reSampC f (canonPrfMkC tightWidths R.handle)))
        (fun s bv => wireEval (reSampC f (canonPrfMkC tightWidths R.finish)) (.cons s (.cons bv .nil)))
        (fun _ => oa) := rfl

private theorem liftM5PrimChal1_queries_zero {a r : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a)) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5PrimChal1 tlPrfMk c e).queries
      wtMkPrf (fun _ => 0) = 0 := by
  dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5PrimChal1,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1, Comp.queries]
  exact (Nat.zero_add _).trans ((compRename_queries _ _ _ _).trans
    (Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
      (fun g e => by rcases g with t | s <;> (try cases t) <;> rfl) _).trans
      (liftPrimComp_queries_zero_loc c).le)))

private theorem mkRecv_handle_chal_le (S : Setup) (F : AuthKindFuels) (f : SampFn pqPrfMkIface)
    (st : m5SlotShadowStHTy.denote) (t : AuthQuery S) :
    IsQueryBoundP
      (wireEval (reSampC f (canonPrfMkC tightWidths (prfMkRecvKindHandleCH S F)))
        (.cons st (.cons ((authCodec S).qenc t) .nil)))
      (fun q => mkP0 f q = true)
      (if isAuthRecvQuery (.inr t) then 1 else 0) := by
  unfold prfMkRecvKindHandleCH
  change IsQueryBoundP (if (slotHaltedAtomE (.fst .v0)).eval (.cons st (.cons ((authCodec S).qenc t) .nil)) = true
    then pure _
    else wireEval (reSampC f (canonPrfMkC tightWidths (dispatchAuthQ (.var (.succ .zero)) _ _ _ _ _ _ _ _ _ _ _ _)))
      (.cons st (.cons ((authCodec S).qenc t) .nil))) _ _
  by_cases hHalt : (slotHaltedAtomE (.fst .v0)).eval (.cons st (.cons ((authCodec S).qenc t) .nil)) = true
  · simp only [hHalt, ↓reduceIte]; exact isQueryBoundP_pure _ _ _
  · have hHaltF : (slotHaltedAtomE (.fst .v0)).eval (.cons st (.cons ((authCodec S).qenc t) .nil)) = false :=
      Bool.eq_false_iff.mpr hHalt
    simp only [hHaltF, Bool.false_eq_true, ↓reduceIte]
    refine dispMk_elim S f st ((authCodec S).qenc t) _ _ _ _ _ _ _ _ _ _ _ _
      (P := fun oa => IsQueryBoundP oa (fun q => mkP0 f q = true) (if isAuthRecvQuery (.inr t) then 1 else 0)) ?_
    have hq0 : ∀ {A : Ty pqAtomicSig}
        (arm : Comp pqAtomicOps pqPrfMkIface [A, m5SlotShadowStHTy, (authCodec S).Q]
          (.prod (authCodec S).R m5SlotShadowStHTy))
        (a : A.denote),
        arm.queries wtMkPrf (fun _ => 0) = 0 →
        IsQueryBoundP
          (wireEval (reSampC f (canonPrfMkC tightWidths arm))
            (.cons a (.cons st (.cons ((authCodec S).qenc t) .nil))))
          (fun q => mkP0 f q = true) 0 := fun arm a hz => by
      have h := wireEval_mk_qb f arm (.cons a (.cons st (.cons ((authCodec S).qenc t) .nil)))
      rwa [hz] at h
    have hq1 : ∀ {A : Ty pqAtomicSig}
        (arm : Comp pqAtomicOps pqPrfMkIface [A, m5SlotShadowStHTy, (authCodec S).Q]
          (.prod (authCodec S).R m5SlotShadowStHTy))
        (a : A.denote),
        arm.queries wtMkPrf (fun _ => 0) ≤ 1 →
        IsQueryBoundP
          (wireEval (reSampC f (canonPrfMkC tightWidths arm))
            (.cons a (.cons st (.cons ((authCodec S).qenc t) .nil))))
          (fun q => mkP0 f q = true) 1 := fun arm a hle =>
      (wireEval_mk_qb f arm (.cons a (.cons st (.cons ((authCodec S).qenc t) .nil)))).mono hle
    cases t with
    | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | roQuery _ | roRootQuery _ _
    | revealDhSecrets | registerKey _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hq0 _ _ ?_
        exact (shadowArmC_queries_loc wtMkPrf (fun _ => 0) _).trans
          (compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl))
    | sendOPK _ _ _ _ _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hq0 _ _ ?_
        have hsb : ∀ {a σR sh t0 r0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
            (pre : Comp pqAtomicOps pqPrfMkIface (a :: σR :: sh :: Γ) (.prod t0 sh))
            (post : Comp pqAtomicOps pqPrfMkIface (t0 :: a :: σR :: Γ) (.prod r0 σR)),
            (shadowBindC pre post).queries wtMkPrf (fun _ => 0) =
              pre.queries wtMkPrf (fun _ => 0) + post.queries wtMkPrf (fun _ => 0) := by
          intro a σR sh t0 r0 Γ pre post
          dsimp only [shadowBindC, Comp.queries]; rw [compRename_queries, compRename_queries]; omega
        exact (hsb _ _).trans (congrArg₂ (· + ·)
          (liftM5PrimChal1_queries_zero
            (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotSendClosedHC
              S F.K_on F.K_ro true) _)
          (compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)))
    | sendNoOPK _ _ _ _ _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hq0 _ _ ?_
        have hsb : ∀ {a σR sh t0 r0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
            (pre : Comp pqAtomicOps pqPrfMkIface (a :: σR :: sh :: Γ) (.prod t0 sh))
            (post : Comp pqAtomicOps pqPrfMkIface (t0 :: a :: σR :: Γ) (.prod r0 σR)),
            (shadowBindC pre post).queries wtMkPrf (fun _ => 0) =
              pre.queries wtMkPrf (fun _ => 0) + post.queries wtMkPrf (fun _ => 0) := by
          intro a σR sh t0 r0 Γ pre post
          dsimp only [shadowBindC, Comp.queries]; rw [compRename_queries, compRename_queries]; omega
        exact (hsb _ _).trans (congrArg₂ (· + ·)
          (liftM5PrimChal1_queries_zero
            (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotSendClosedHC
              S F.K_on F.K_ro false) _)
          (compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)))
    | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
        dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
        simp only [↓reduceIte]
        refine hq1 _ _ ?_
        have hsb : ∀ {a σR sh t0 r0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
            (pre : Comp pqAtomicOps pqPrfMkIface (a :: σR :: sh :: Γ) (.prod t0 sh))
            (post : Comp pqAtomicOps pqPrfMkIface (t0 :: a :: σR :: Γ) (.prod r0 σR)),
            (shadowBindC pre post).queries wtMkPrf (fun _ => 0) =
              pre.queries wtMkPrf (fun _ => 0) + post.queries wtMkPrf (fun _ => 0) := by
          intro a σR sh t0 r0 Γ pre post
          dsimp only [shadowBindC, Comp.queries]; rw [compRename_queries, compRename_queries]; omega
        have h1 : ∀ (opk : Bool) {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ _),
            (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1
              tlPrfMk (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotRecvChalClosedHC
                S F.K_on F.K_ro opk) e).queries wtMkPrf (fun _ => 0) ≤ 1 := by
          intro opk Γ e
          dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1,
            Comp.queries]
          refine (Nat.zero_add _).trans_le ((compRename_queries _ _ _ _).trans_le ?_)
          refine (mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
            (fun g e => by rcases g with t | s <;> (try cases t) <;> rfl) _).trans ?_
          dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotRecvChalClosedHC,
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotRecvChalHC,
            Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.evalSlotTargetForgedChalKC,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
            _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV, Comp.queries]
          simp only [liftPrimComp_queries_zero_loc, queryDeriveMk_queries_loc]
          omega
        exact (hsb _ _).trans_le (Nat.add_le_add (h1 _ _)
          (compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)).le)

private theorem mkRecv_loop_ql (S : Setup) (f : SampFn pqPrfMkIface)
    (cHdl : Comp pqAtomicOps (reSampI pqPrfMkIface f)
      [m5SlotShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5SlotShadowStHTy))
    (hStep : ∀ st t,
      IsQueryBoundP (wireEval cHdl (.cons st (.cons ((authCodec S).qenc t) .nil)))
        (fun q => mkP0 f q = true) (if isAuthRecvQuery (.inr t) then 1 else 0))
    (m : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (recvRem r : ℕ) (st : m5SlotShadowStHTy.denote),
      IsQueryBoundP m isAuthRecvQuery recvRem → recvRem ≤ r →
      QueriesLeave (mkP0 f) (fun _ _ => True)
        ((simulateQ (wireHandlerImpl (C := authCodec S) cHdl) m).run st) r := by
  induction m using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _; trivial
  | query_bind q k ih =>
      intro recvRem r st hRecv hle
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hRecv
      rcases q with u | t
      · have hrun : (simulateQ (wireHandlerImpl (C := authCodec S) cHdl)
            (liftM ((unifSpec + authSpec S).query (.inl u)) >>= k)).run st =
            ((liftM ((unifSpec + wireSpec (reSampI pqPrfMkIface f)).query (.inl u)) : OracleComp _ _) >>=
              fun a => (simulateQ (wireHandlerImpl (C := authCodec S) cHdl) (k a)).run st) := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]
        have hnot : ¬isAuthRecvQuery (S := S) (.inl u) := fun h => by simp [isAuthRecvQuery] at h
        simp only [hnot, not_false_eq_true, true_or, true_and] at hRecv
        refine ql_bind (ql_of_zero ?_) (fun a r' ⟨_, hr'⟩ => ih a recvRem r' st (hRecv a) (le_trans hle hr'))
        rw [OracleComp.isQueryBoundP_query_iff]; intro hP; exact absurd hP (mkP0_inl f u)
      · have hrun : (simulateQ (wireHandlerImpl (C := authCodec S) cHdl)
            (liftM ((unifSpec + authSpec S).query (.inr t)) >>= k)).run st =
            (((fun p => ((authCodec S).rdec t p.1, p.2)) <$>
              wireEval cHdl (.cons st (.cons ((authCodec S).qenc t) .nil))) >>=
              fun v => (simulateQ (wireHandlerImpl (C := authCodec S) cHdl) (k v.1)).run v.2) := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk]
        rw [hrun]
        by_cases hr : isAuthRecvQuery (.inr t)
        · simp only [hr, not_true_eq_false, false_or] at hRecv
          have hge1 : 1 ≤ r := by have := hRecv.1; omega
          refine ql_bind (ql_map (Post := fun _ r' => r - 1 ≤ r')
            (fun p : ((authCodec S).R.prod m5SlotShadowStHTy).denote => ((authCodec S).rdec t p.1, p.2))
            (ql_mono (fun _ _ ⟨_, h⟩ => h)
              (ql_of_bound (by simpa only [hr, ↓reduceIte] using hStep st t) hge1))) ?_
          intro v r' hr'
          exact ih v.1 (recvRem - 1) r' v.2 (hRecv.2 v.1) (by omega)
        · simp only [hr, not_false_eq_true, true_or, true_and] at hRecv
          refine ql_bind (ql_map (Post := fun _ r' => r ≤ r')
            (fun p : ((authCodec S).R.prod m5SlotShadowStHTy).denote => ((authCodec S).rdec t p.1, p.2))
            (ql_mono (fun _ _ ⟨_, h⟩ => h)
              (ql_of_zero (by simpa only [hr, ↓reduceIte] using hStep st t)))) ?_
          intro v r' hr'
          exact ih v.1 recvRem r' v.2 (hRecv v.1) (le_trans hle hr')

private theorem mkRecv_init_q0 (S : Setup) (b : QueryBudget) :
    (prfMkRecvKindInitCH S b).queries wtMkPrf (fun _ => 0) = 0 := by
  dsimp only [prfMkRecvKindInitCH,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowInitC,
    Comp.queries]
  exact compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)

private theorem mkRecv_fin_q0 :
    prfMkRecvKindFinishCH.queries wtMkPrf (fun _ => 0) = 0 := by
  dsimp only [prfMkRecvKindFinishCH,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowFstC,
    Comp.queries]
  exact (Nat.zero_add _).trans ((compRename_queries _ _ _ _).trans
    (compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)))

theorem m5MkRecv_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hOK : AuthAdvOK S b oa) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1))
          (canonPrfMkR tightWidths (prfMkRecv1KeyKindProgH S b))) (fun _ => oa) ())
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (pos64 hs.1.1)))
          (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) := by
  refine fin2_cases_loc ?_ ?_
  · set f := pqBaseSampFn w (pos64 hs.1.1)
    rw [wireRedR_reSamp_canonPrfMk_eq]
    dsimp only [prfMkRecv1KeyKindProgH, Matrix.cons_val_zero]
    refine ql_to_qb (P := mkP0 f) (Post := fun _ _ => True) ?_
    unfold wireRed
    have hInitQb := wireEval_mk_qb f (prfMkRecvKindInitCH S b) (.cons () .nil)
    rw [mkRecv_init_q0 S b] at hInitQb
    refine ql_bind (ql_of_zero hInitQb) ?_
    intro initRes r1 ⟨_, hr1⟩
    refine ql_bind (mkRecv_loop_ql S f _
      (mkRecv_handle_chal_le S (AuthKindFuels.ofBudget S b) f) oa S.N_recv_tot r1 initRes.2 hOK.2.2.1 (by omega)) ?_
    intro res r2 _
    have hFinQb := wireEval_mk_qb f prfMkRecvKindFinishCH (.cons res.2 (.cons res.1 .nil))
    rw [mkRecv_fin_q0] at hFinQb
    exact ql_mono (fun _ _ _ => trivial) (ql_of_zero hFinQb)
  · have hq := prfMkRecv1KeyKindProgH_q_prim S b
    generalize prfMkRecv1KeyKindProgH S b = kP at hq ⊢
    exact (mk_prim_queryBound_of_prog (pqBaseSampFn w (pos64 hs.1.1)) kP hq oa hAdv.1 ()).mono le_rfl

/-! ### Part B: `m5MkSend_wireRedR_queryCaps` (Potential `(if sc ≤ idx then 1 else 0) + recvRem`) -/

private def mkSendIdx (st : mkSendShadowStHTy.denote) : ℕ := st.1.1.2.1
private def mkSendSc (st : mkSendShadowStHTy.denote) : ℕ := st.1.1.2.2.1
private def mkSendPot (st : mkSendShadowStHTy.denote) : ℕ := if mkSendSc st ≤ mkSendIdx st then 1 else 0

private theorem mkSendPot_le_one (st : mkSendShadowStHTy.denote) : mkSendPot st ≤ 1 := by
  unfold mkSendPot; split_ifs <;> omega

private theorem wireEval_canonMk_liftPrim_qb (f : SampFn pqPrfMkIface)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ)) :
    IsQueryBoundP
      (wireEval (reSampC f (canonPrfMkC tightWidths
        (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
          (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c)))) ρ)
      (fun q => mkP0 f q = true) 0 := by
  let cm := mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
    (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c)
  have h0 : cm.queries wtMkPrf (fun _ => 0) = 0 :=
    Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
      (fun g e => by rcases g with t | s <;> (try cases t) <;> rfl) _).trans
      (by rw [liftPrimComp_queries_zero_loc]))
  have hq := wireEval_mk_qb f cm ρ
  rwa [h0] at hq

private theorem weMk_bind (f : SampFn pqPrfMkIface)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ)) :
    wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (.bind c k)))) ρ =
      (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c))) ρ >>= fun x =>
        wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk k))) (.cons x ρ)) := rfl

private theorem weMk_ret (f : SampFn pqPrfMkIface)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ)) :
    wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (.ret e)))) ρ =
      pure ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ) := rfl

private theorem weMk_ite (f : SampFn pqPrfMkIface)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (cond : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (c1 c2 : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ)) :
    wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (.ite cond c1 c2)))) ρ =
      if (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr cond).eval ρ = true then
        wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c1))) ρ
      else wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c2))) ρ := rfl

private theorem weMk_caseOpt (f : SampFn pqPrfMkIface)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt a))
    (c1 : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ b)
    (c2 : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ)) :
    wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (.caseOpt e c1 c2)))) ρ =
      match (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with
      | none => wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c1))) ρ
      | some x => wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c2))) (.cons x ρ) := by
  dsimp only [mapComp, canonPrfMkC, mapQueryComp, reSampC, wireEval]
  cases (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ <;> rfl

private theorem weMk_letC (f : SampFn pqPrfMkIface)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ)) :
    wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k)))) ρ =
      wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk k)))
        (.cons ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ) ρ) := by
  change (pure _ >>= fun x => _) = _
  rw [pure_bind]; rfl

private theorem support_wireEval_mapQ_bind_loc (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {c : Comp pqAtomicOps pqPrfMkIface Γ a} {k : Comp pqAtomicOps pqPrfMkIface (a :: Γ) b}
    {ρ : Env Γ} {y : b.denote}
    (hy : y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths (.bind c k))) ρ)) :
    ∃ x ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ),
      y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths k)) (.cons x ρ)) := by
  change y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ >>= fun x =>
    wireEval (reSampC f (canonPrfMkC tightWidths k)) (.cons x ρ)) at hy
  rwa [mem_support_bind_iff] at hy

private theorem support_wireEval_mapQ_ret_loc (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {ρ : Env Γ} {y : a.denote}
    (hy : y ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths (.ret e))) ρ)) :
    y = e.eval ρ := by
  change y ∈ support (pure (e.eval ρ)) at hy
  rwa [support_pure, Set.mem_singleton_iff] at hy

private theorem ql_ite {ι : Type} {T : OracleSpec ι} {α : Type} {p : T.Domain → Bool}
    {Post : α → ℕ → Prop} {b : Bool} {t f : OracleComp T α} {r : ℕ}
    (ht : b = true → QueriesLeave p Post t r) (hf : b = false → QueriesLeave p Post f r) :
    QueriesLeave p Post (if b = true then t else f) r := by
  cases b
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hf rfl
  · simpa only [↓reduceIte] using ht rfl

private theorem weAtomMk_bind (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ a) (k : Comp pqAtomicOps pqPrfMkIface (a :: Γ) b)
    (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (.bind c k))) ρ =
      (wireEval (reSampC f (canonPrfMkC tightWidths c)) ρ >>= fun x =>
        wireEval (reSampC f (canonPrfMkC tightWidths k)) (.cons x ρ)) := rfl

private theorem weAtomMk_ret (f : SampFn pqPrfMkIface)
    {Γ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ a) (ρ : Env Γ) :
    wireEval (reSampC f (canonPrfMkC tightWidths (.ret e))) ρ = pure (e.eval ρ) := rfl

set_option linter.constructorNameAsVariable false in
private theorem mkSend_sync_ql (f : SampFn pqPrfMkIface) (cap : ℕ)
    {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy mkSendStTy)))
    (roBothE : Expr pqAtomicOps Γ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy)
    (ρ : Env Γ) (r : ℕ) :
    QueriesLeave (mkP0 f)
      (fun p r' => p.2.1.2.1 = (rsE.eval ρ).2.2.1 ∧ p.2.1.2.2.1 = (rsE.eval ρ).2.2.2.1 ∧ r ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.syncMkSendShadowRespC cap rsE roBothE))) ρ) r := by
  have hq0 : (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.syncMkSendShadowRespC
      cap rsE roBothE).queries wtMkPrf (fun _ => 0) = 0 := by
    dsimp only [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.syncMkSendShadowRespC,
      Comp.queries]
    rw [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase.syncRoBothC_queries_zero]
  have hPres : ∀ p ∈ support (wireEval (reSampC f (canonPrfMkC tightWidths
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.syncMkSendShadowRespC cap rsE roBothE))) ρ),
      p.2.1.2.1 = (rsE.eval ρ).2.2.1 ∧ p.2.1.2.2.1 = (rsE.eval ρ).2.2.2.1 := by
    intro p hp
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.syncMkSendShadowRespC at hp
    generalize Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.syncRoBothC (I := pqPrfMkIface) cap
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RoCacheE
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkAtomMstE (.snd (.fst .v0))))
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RootRoCacheE
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkAtomMstE (.snd (.fst .v0))))
      (.snd .v0) = cSync at hp
    obtain ⟨u, hu, hp1⟩ := support_wireEval_mapQ_bind_loc f hp
    have huEq := support_wireEval_mapQ_ret_loc f hu; subst huEq
    obtain ⟨both', _, hp2⟩ := support_wireEval_mapQ_bind_loc f hp1
    have hpEq := support_wireEval_mapQ_ret_loc f hp2; subst hpEq
    exact ⟨rfl, rfl⟩
  generalize Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.syncMkSendShadowRespC
    cap rsE roBothE = cS at hq0 hPres ⊢
  have hqb := wireEval_mk_qb f cS ρ
  rw [hq0] at hqb
  exact ql_mono (fun p r' ⟨hp, hr'⟩ => ⟨(hPres p hp).1, (hPres p hp).2, hr'⟩) (ql_of_zero hqb)

private theorem pot_inc_le (sc idx : ℕ) :
    (if sc + 1 ≤ idx then 1 else 0) ≤ (if sc ≤ idx then 1 else 0) := by
  split_ifs <;> omega

private def LegMkQL {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    (Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy t).denote → ℕ → Prop)
    (r : ℕ) : Prop :=
  match c with
  | .ret e => Post ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ) r
  | .sample _ _ => ∀ x r', r ≤ r' → Post x r'
  | .query g _ =>
      match g with
      | .inl _ => ∀ x r', r ≤ r' → Post x r'
      | .inr _ => 1 ≤ r ∧ ∀ x r', r - 1 ≤ r' → Post x r'
  | .bind c k => LegMkQL c ρ (fun x r' => LegMkQL k (.cons x ρ) Post r') r
  | .ite b ct cf =>
      if (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr b).eval ρ = true
      then LegMkQL ct ρ Post r else LegMkQL cf ρ Post r
  | .caseOpt e cn cs =>
      match (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with
      | none => LegMkQL cn ρ Post r
      | some x => LegMkQL cs (.cons x ρ) Post r
  | .caseSum e cl cr =>
      match (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with
      | .inl x => LegMkQL cl (.cons x ρ) Post r
      | .inr y => LegMkQL cr (.cons y ρ) Post r
  | .iter _ _ b | .findM _ _ b | .anyM _ _ b | .mapM _ _ b | .consumeFirstM _ _ b _ | .foldM _ _ _ b =>
      b.queries legacyMkWt (fun _ => 0) = 0 ∧ ∀ x r', r ≤ r' → Post x r'

private theorem legMkQL_mono {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {P Q : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy t).denote → ℕ → Prop} {r : ℕ}
    (hPQ : ∀ x r', P x r' → Q x r') (h : LegMkQL c ρ P r) : LegMkQL c ρ Q r := by
  induction c generalizing r with
  | ret e => exact hPQ _ _ h
  | sample _ _ => intro x r' hr'; exact hPQ _ _ (h x r' hr')
  | query g _ =>
      cases g with
      | inl _ => intro x r' hr'; exact hPQ _ _ (h x r' hr')
      | inr _ => exact ⟨h.1, fun x r' hr' => hPQ _ _ (h.2 x r' hr')⟩
  | bind c k ihc ihk => exact ihc ρ (fun x r' h' => ihk (.cons x ρ) hPQ h') h
  | ite b ct cf iht ihf =>
      dsimp only [LegMkQL] at h ⊢
      split_ifs at h ⊢
      · exact iht ρ hPQ h
      · exact ihf ρ hPQ h
  | caseOpt e cn cs ihn ihs =>
      dsimp only [LegMkQL] at h ⊢
      cases hEq : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with
      | none => simp only [hEq] at h; exact ihn ρ hPQ h
      | some x => simp only [hEq] at h; exact ihs (.cons x ρ) hPQ h
  | caseSum e cl cr ihl ihr =>
      dsimp only [LegMkQL] at h ⊢
      cases hEq : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with
      | inl x => simp only [hEq] at h; exact ihl (.cons x ρ) hPQ h
      | inr y => simp only [hEq] at h; exact ihr (.cons y ρ) hPQ h
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
      exact ⟨h.1, fun x r' hr' => hPQ _ _ (h.2 x r' hr')⟩

private theorem legMkQL_liftPrim {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy t).denote → ℕ → Prop} {r : ℕ}
    (h : ∀ x r', r ≤ r' → Post x r') :
    LegMkQL (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) ρ Post r := by
  induction c generalizing r with
  | ret e => exact h _ _ le_rfl
  | sample _ _ => exact h
  | query _ _ => exact h
  | bind c k ihc ihk => exact ihc ρ (fun x r' hr' => ihk (.cons x ρ) (fun y r'' hr'' => h y r'' (le_trans hr' hr'')))
  | ite b ct cf iht ihf =>
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, LegMkQL]
      split_ifs
      · exact iht ρ h
      · exact ihf ρ h
  | caseOpt e cn cs ihn ihs =>
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, LegMkQL]
      cases (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with
      | none => exact ihn ρ h
      | some x => exact ihs (.cons x ρ) h
  | caseSum e cl cr ihl ihr =>
      dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, LegMkQL]
      cases (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with
      | inl x => exact ihl (.cons x ρ) h
      | inr y => exact ihr (.cons y ρ) h
  | iter _ _ b _ | findM _ _ b _ | anyM _ _ b _ | mapM _ _ b _ | consumeFirstM _ _ b _ _ | foldM _ _ _ b _ =>
      exact ⟨liftPrimComp_queries_zero_loc b, h⟩

private theorem legMkQL_letC {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy b).denote → ℕ → Prop} {r : ℕ}
    (h : LegMkQL k (.cons ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ) ρ) Post r) :
    LegMkQL (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) ρ Post r := h

private theorem legMkQL_bind {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {Mid : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a).denote → ℕ → Prop}
    {Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy b).denote → ℕ → Prop} {r : ℕ}
    (hc : LegMkQL c ρ Mid r) (hk : ∀ x r', Mid x r' → LegMkQL k (.cons x ρ) Post r') :
    LegMkQL (.bind c k) ρ Post r :=
  legMkQL_mono c ρ hk hc

private theorem legMkQL_ite {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (bE : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool)
    (ct cf : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ a)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a).denote → ℕ → Prop} {r : ℕ}
    (ht : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr bE).eval ρ = true → LegMkQL ct ρ Post r)
    (hf : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr bE).eval ρ = false → LegMkQL cf ρ Post r) :
    LegMkQL (.ite bE ct cf) ρ Post r := by
  dsimp only [LegMkQL]
  rcases h : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr bE).eval ρ with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf h
  · simp only [↓reduceIte]; exact ht h

private theorem legMkQL_caseOpt {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ (.opt a))
    (cn : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ b)
    (cs : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy b).denote → ℕ → Prop} {r : ℕ}
    (hn : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ = none → LegMkQL cn ρ Post r)
    (hs : ∀ x, (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ = some x → LegMkQL cs (.cons x ρ) Post r) :
    LegMkQL (.caseOpt e cn cs) ρ Post r := by
  dsimp only [LegMkQL]
  rcases h : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with _ | x
  · exact hn h
  · exact hs x h

private theorem legMkQL_ret {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a).denote → ℕ → Prop} {r : ℕ}
    (h : Post ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ) r) :
    LegMkQL (.ret e) ρ Post r := h

private theorem legMkQL_bind_liftPrim {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy b).denote → ℕ → Prop} {r : ℕ}
    (hk : ∀ x r', r ≤ r' → LegMkQL k (.cons x ρ) Post r') :
    LegMkQL (.bind (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c) k) ρ Post r :=
  legMkQL_liftPrim c ρ hk

private theorem legMkQL_sound (f : SampFn pqPrfMkIface)
    {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {t : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy t).denote → ℕ → Prop} {r : ℕ}
    (h : LegMkQL c ρ Post r) :
    QueriesLeave (mkP0 f) Post
      (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk c))) ρ) r := by
  induction c generalizing r with
  | ret e => exact h
  | sample s e =>
      have h0 : (mapComp tlPrfMk (.sample s e : Comp _ _ _ _)).queries wtMkPrf (fun _ => 0) = 0 := by
        cases s <;> rfl
      have hqb := wireEval_mk_qb f (mapComp tlPrfMk (.sample s e)) ρ
      rw [h0] at hqb
      exact ql_mono (fun x r' ⟨_, hr'⟩ => h x r' hr') (ql_of_zero hqb)
  | query g e =>
      cases g with
      | inl p =>
          have h0 : (mapComp tlPrfMk (Comp.query (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) (.inl p) e)).queries
              wtMkPrf (fun _ => 0) = 0 := by
            cases p <;> rfl
          have hqb := wireEval_mk_qb f
            (mapComp tlPrfMk (Comp.query (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) (.inl p) e)) ρ
          rw [h0] at hqb
          exact ql_mono (fun x r' ⟨_, hr'⟩ => h x r' hr') (ql_of_zero hqb)
      | inr s =>
          have h1 : (mapComp tlPrfMk (Comp.query (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) (.inr s) e)).queries
              wtMkPrf (fun _ => 0) ≤ 1 :=
            (mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
              (fun g e => by rcases g with p | s' <;> (try cases p) <;> rfl)
              (Comp.query (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) (.inr s) e)).trans
              (by dsimp only [Comp.queries, legacyMkWt]; omega)
          exact ql_mono (fun x r' ⟨_, hr'⟩ => h.2 x r' hr')
            (ql_wireEval_mk f
              (mapComp tlPrfMk (Comp.query (I := _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface) (.inr s) e)) ρ h1 h.1)
  | bind c k ihc ihk =>
      rw [weMk_bind]
      exact ql_bind (ihc ρ h) (fun x r' h' => ihk (.cons x ρ) h')
  | ite b ct cf iht ihf =>
      rw [weMk_ite]
      dsimp only [LegMkQL] at h
      split_ifs at h ⊢
      · exact iht ρ h
      · exact ihf ρ h
  | caseOpt e cn cs ihn ihs =>
      rw [weMk_caseOpt]
      dsimp only [LegMkQL] at h
      cases hEq : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with
      | none => simp only [hEq] at h; exact ihn ρ h
      | some x => simp only [hEq] at h; exact ihs (.cons x ρ) h
  | caseSum e cl cr ihl ihr =>
      dsimp only [mapComp, canonPrfMkC, mapQueryComp, reSampC, wireEval, LegMkQL] at h ⊢
      cases hEq : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ with
      | inl x => simp only [hEq] at h; exact ihl (.cons x ρ) h
      | inr y => simp only [hEq] at h; exact ihr (.cons y ρ) h
  | iter n e b _ =>
      have h0 : (mapComp tlPrfMk (.iter n e b)).queries wtMkPrf (fun _ => 0) = 0 :=
        Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
          (fun g e => by rcases g with p | s <;> (try cases p) <;> rfl) (.iter n e b)).trans
          (by dsimp only [Comp.queries]; rw [h.1, Nat.mul_zero]))
      have hqb := wireEval_mk_qb f (mapComp tlPrfMk (.iter n e b)) ρ
      rw [h0] at hqb
      exact ql_mono (fun x r' ⟨_, hr'⟩ => h.2 x r' hr') (ql_of_zero hqb)
  | findM n e b _ =>
      have h0 : (mapComp tlPrfMk (.findM n e b)).queries wtMkPrf (fun _ => 0) = 0 :=
        Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
          (fun g e => by rcases g with p | s <;> (try cases p) <;> rfl) (.findM n e b)).trans
          (by dsimp only [Comp.queries]; rw [h.1, Nat.mul_zero]))
      have hqb := wireEval_mk_qb f (mapComp tlPrfMk (.findM n e b)) ρ
      rw [h0] at hqb
      exact ql_mono (fun x r' ⟨_, hr'⟩ => h.2 x r' hr') (ql_of_zero hqb)
  | anyM n e b _ =>
      have h0 : (mapComp tlPrfMk (.anyM n e b)).queries wtMkPrf (fun _ => 0) = 0 :=
        Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
          (fun g e => by rcases g with p | s <;> (try cases p) <;> rfl) (.anyM n e b)).trans
          (by dsimp only [Comp.queries]; rw [h.1, Nat.mul_zero]))
      have hqb := wireEval_mk_qb f (mapComp tlPrfMk (.anyM n e b)) ρ
      rw [h0] at hqb
      exact ql_mono (fun x r' ⟨_, hr'⟩ => h.2 x r' hr') (ql_of_zero hqb)
  | mapM n e b _ =>
      have h0 : (mapComp tlPrfMk (.mapM n e b)).queries wtMkPrf (fun _ => 0) = 0 :=
        Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
          (fun g e => by rcases g with p | s <;> (try cases p) <;> rfl) (.mapM n e b)).trans
          (by dsimp only [Comp.queries]; rw [h.1, Nat.mul_zero]))
      have hqb := wireEval_mk_qb f (mapComp tlPrfMk (.mapM n e b)) ρ
      rw [h0] at hqb
      exact ql_mono (fun x r' ⟨_, hr'⟩ => h.2 x r' hr') (ql_of_zero hqb)
  | consumeFirstM n e b mk _ =>
      have h0 : (mapComp tlPrfMk (.consumeFirstM n e b mk)).queries wtMkPrf (fun _ => 0) = 0 :=
        Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
          (fun g e => by rcases g with p | s <;> (try cases p) <;> rfl) (.consumeFirstM n e b mk)).trans
          (by dsimp only [Comp.queries]; rw [h.1, Nat.mul_zero]))
      have hqb := wireEval_mk_qb f (mapComp tlPrfMk (.consumeFirstM n e b mk)) ρ
      rw [h0] at hqb
      exact ql_mono (fun x r' ⟨_, hr'⟩ => h.2 x r' hr') (ql_of_zero hqb)
  | foldM n e z b _ =>
      have h0 : (mapComp tlPrfMk (.foldM n e z b)).queries wtMkPrf (fun _ => 0) = 0 :=
        Nat.eq_zero_of_le_zero ((mapComp_queries_le tlPrfMk legacyMkWt (fun _ => 0) wtMkPrf
          (fun g e => by rcases g with p | s <;> (try cases p) <;> rfl) (.foldM n e z b)).trans
          (by dsimp only [Comp.queries]; rw [h.1, Nat.mul_zero]))
      have hqb := wireEval_mk_qb f (mapComp tlPrfMk (.foldM n e z b)) ρ
      rw [h0] at hqb
      exact ql_mono (fun x r' ⟨_, hr'⟩ => h.2 x r' hr') (ql_of_zero hqb)

private theorem legMkQL_letas {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    {a b : Ty _root_.SignalPqxdh.LegacyCosted.pqSig}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ a)
    (k : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface (a :: Γ) b)
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Γ))
    {Post : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy b).denote → ℕ → Prop} {r : ℕ}
    (x : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a).denote)
    (hx : (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr e).eval ρ = x)
    (h : LegMkQL k (.cons x ρ) Post r) :
    LegMkQL (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC e k) ρ Post r := by
  dsimp only [LegMkQL, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  rw [hx]; exact h

private theorem mkSend_finishPrepared_leg
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (s : Var Γ₁ mkSendStTy)
    (p : Var Γ₂ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5SendTy)
    (mkSeed : Var Γ₃ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (ck1_1 : Var Γ₄ (_root_.SignalPqxdh.LegacyCosted.B 32))
    (sh : Var Γ₅ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.idealShadowTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₅ Δ]
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ))
    (recvRem r : ℕ)
    (hr : (if ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)).eval ρ).2.2.1 ≤
              ((Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr
              (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)).eval ρ).2.1 then 1 else 0) + recvRem ≤ r) :
    LegMkQL
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.finishPreparedSendMkChalHC
        s p mkSeed ck1_1 sh) ρ
      (fun q r' => (if q.1.2.2.2.1 ≤ q.1.2.2.1 then 1 else 0) + recvRem ≤ r') r := by
  set sV := (Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v s)).eval ρ
  have hInc : (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r :=
    le_trans (Nat.add_le_add_right (pot_inc_le sV.2.2.1 sV.2.1) recvRem) hr
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.finishPreparedSendMkChalHC
  refine legMkQL_letas _ _ _ sV.1 rfl <|
    legMkQL_letas _ _ _ sV.2.1 rfl <|
    legMkQL_letas _ _ _ sV.2.2.1 rfl <|
    legMkQL_letas _ _ _ sV.2.2.2.1 rfl <|
    legMkQL_letas _ _ _ sV.2.2.2.2 rfl <|
    legMkQL_letas _ _ _ (sV.2.2.1 + 1) rfl <|
    legMkQL_bind_liftPrim _ _ _ fun sp? r1 hr1 =>
    legMkQL_caseOpt _ _ _ _
      (fun _ => legMkQL_ret _ _ (by
        change (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r1; exact le_trans hInc hr1))
      fun sp _ => legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ ?_
  refine legMkQL_bind _ _ _
      (Mid := fun _ r2 => (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r2) ?_
    (fun mk r2 hr2 =>
      legMkQL_letC _ _ _ <|
      legMkQL_bind_liftPrim _ _ _ fun aeadCt r3 hr3 =>
      legMkQL_bind_liftPrim _ _ _ fun rsh r4 hr4 =>
      legMkQL_letC _ _ _ <| legMkQL_ret _ _ (by
        change (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r4
        exact le_trans hr2 (le_trans hr3 hr4)))
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.sampleMkSendChalKC
  refine legMkQL_ite _ _ _ _
    (fun _ => legMkQL_ite _ _ _ _
      (fun _ => fun _ r2 hr2 => le_trans hInc (le_trans hr1 hr2))
      (fun _ => legMkQL_ite _ _ _ _
        (fun hEq => by
          have hEqNat : sV.2.2.1 = sV.2.1 := beq_iff_eq.mp hEq
          have hPot1 : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) = 1 := by
            have hle : sV.2.2.1 ≤ sV.2.1 := le_of_eq hEqNat; simp [hle]
          have hPot0 : (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) = 0 := by
            have hnot : ¬(sV.2.2.1 + 1 ≤ sV.2.1) := by dsimp only [Ty.denote] at hEqNat ⊢; omega
            simp [hnot]
          exact ⟨by rw [hPot1] at hr; omega, fun _ r2 hr2 => by rw [hPot0]; rw [hPot1] at hr; omega⟩)
        (fun _ => legMkQL_liftPrim _ _ (fun _ r2 hr2 => le_trans hInc (le_trans hr1 hr2)))))
    (fun _ => legMkQL_liftPrim _ _ (fun _ r2 hr2 => le_trans hInc (le_trans hr1 hr2)))

private theorem mkSend_legSend_ql (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (f : SampFn pqPrfMkIface)
    (sV : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy mkSendStTy).denote)
    (xV : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authSendQAtomicTy.denote)
    (shV : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA.denote)
    (recvRem r : ℕ) (hr : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r) :
    QueriesLeave (mkP0 f)
      (fun p r' => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (mkSendLegSendHC S K_on K_ro opk))))
        (.cons ((sV, xV), shV) .nil)) r := by
  refine legMkQL_sound f (mkSendLegSendHC S K_on K_ro opk) (.cons ((sV, xV), shV) .nil) ?_
  have hInc : (if sV.2.2.1 + 1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r :=
    le_trans (Nat.add_le_add_right (pot_inc_le sV.2.2.1 sV.2.1) recvRem) hr
  unfold mkSendLegSendHC
  refine legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <|
    legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <|
    legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <|
    legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <|
    legMkQL_ite _ _ _ _
      (fun _ => hInc)
      (fun _ => legMkQL_bind_liftPrim _ _ _ fun p? r1 hr1 =>
        legMkQL_caseOpt _ _ _ _
          (fun _ => le_trans hInc hr1)
          fun p _ => legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <|
            legMkQL_bind_liftPrim _ _ _ fun ckPair r2 hr2 =>
            legMkQL_letC _ _ _ <| legMkQL_letC _ _ _ <|
            mkSend_finishPrepared_leg _ _ _ _ _ _ recvRem r2 (le_trans hr (le_trans hr1 hr2)))

private theorem evalRecvScheduleMkChalKC_leg (K_on K_ro : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (idx : Var Γ₁ .nat)
    (slots : Var Γ₂ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.slotOfSidTy)
    (mst : Var Γ₃ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy)
    (p : Var Γ₄ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.preparedM5RecvTy)
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₃ Δ]
    [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₄ Δ]
    (ρ : Env (Computational.Proofs.SignalPqxdh.AtomicLift.embedCtx Δ)) (r1 : ℕ) (hr1 : 1 ≤ r1) :
    LegMkQL
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalRecvScheduleMkChalKC
        K_on K_ro idx slots mst p) ρ (fun _ r2 => r1 - 1 ≤ r2) r1 := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalRecvScheduleMkChalKC
  refine legMkQL_letC _ _ _ <| legMkQL_caseOpt _ _ _ _
    (fun _ => legMkQL_liftPrim _ _ (fun _ r2 hr2 => by omega))
    fun sess _ => legMkQL_ite _ _ _ _
      (fun _ => by
        unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalTypeARecvMkChalKC
        refine legMkQL_letC _ _ _ <| legMkQL_bind_liftPrim _ _ _ fun sp? r2 hr2 =>
          legMkQL_caseOpt _ _ _ _
            (fun _ => legMkQL_ret _ _ (by omega))
            fun sp _ => legMkQL_letC _ _ _ <| legMkQL_bind _ _ _ (Mid := fun _ r3 => r2 - 1 ≤ r3) ?_
              fun mkPair r3 hr3 => legMkQL_bind_liftPrim _ _ _ fun pt? r4 hr4 =>
                legMkQL_caseOpt _ _ _ _ (fun _ => legMkQL_ret _ _ (by omega))
                  (fun _ _ => legMkQL_ret _ _ (by omega))
        unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalTypeAMkChalKC
        refine legMkQL_caseOpt _ _ _ _
          (fun _ => legMkQL_bind_liftPrim _ _ _ fun _ r3 hr3 => legMkQL_ret _ _ (by omega))
          fun _ _ => legMkQL_letC _ _ _ <| legMkQL_ite _ _ _ _
            (fun _ => legMkQL_ite _ _ _ _
              (fun _ => legMkQL_ret _ _ (by omega))
              (fun _ => legMkQL_liftPrim _ _ (fun _ r3 hr3 => by omega)))
            (fun _ => legMkQL_ite _ _ _ _
              (fun _ => legMkQL_bind _ _ _ ⟨by omega, fun _ r3 hr3 => hr3⟩ fun _ r3 hr3 => legMkQL_ret _ _ hr3)
              (fun _ => legMkQL_bind_liftPrim _ _ _ fun _ r3 hr3 => legMkQL_ret _ _ (by omega))))
      (fun _ => legMkQL_liftPrim _ _ (fun _ r2 hr2 => by omega))

private theorem mkSend_legRecv_ql (S : Setup) (K_on K_ro : ℕ) (opk : Bool) (f : SampFn pqPrfMkIface)
    (sV : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy mkSendStTy).denote)
    (xV : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy.denote)
    (shV : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA.denote)
    (recvRem r : ℕ) (hr : (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + (recvRem + 1) ≤ r) :
    QueriesLeave (mkP0 f)
      (fun p r' => (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (mapComp tlPrfMk (mkSendLegRecvHC S K_on K_ro opk))))
        (.cons ((sV, xV), shV) .nil)) r := by
  refine legMkQL_sound f (mkSendLegRecvHC S K_on K_ro opk) (.cons ((sV, xV), shV) .nil) ?_
  unfold mkSendLegRecvHC
  refine legMkQL_letas _ _ _ sV rfl <| legMkQL_letas _ _ _ xV rfl <| legMkQL_letas _ _ _ shV rfl <|
    legMkQL_letas _ _ _ sV.1 rfl <| legMkQL_letas _ _ _ sV.2.1 rfl <| legMkQL_letas _ _ _ sV.2.2.1 rfl <|
    legMkQL_letas _ _ _ sV.2.2.2.1 rfl <| legMkQL_letas _ _ _ sV.2.2.2.2 rfl <|
    legMkQL_bind_liftPrim _ _ _ fun p? r1 hr1 =>
    legMkQL_caseOpt _ _ _ _
      (fun _ => legMkQL_ret _ _ (by change (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r1; omega))
      fun p _ => legMkQL_bind _ _ _ (evalRecvScheduleMkChalKC_leg K_on K_ro _ _ _ _ _ r1 (by omega)) fun sr r2 hr2 =>
        legMkQL_letC _ _ _ <| legMkQL_bind_liftPrim _ _ _ fun res r3 hr3 =>
          legMkQL_ret _ _ (by change (if sV.2.2.1 ≤ sV.2.1 then 1 else 0) + recvRem ≤ r3; omega)

private theorem liftM5PrimChal1_queries_wtMkPrf_zero
    {a r : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT} {Γ : List (Ty pqAtomicSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r)
    (e : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a)) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5PrimChal1
      tlPrfMk c e).queries wtMkPrf (fun _ => 0) = 0 := by
  have hL : ∀ {Γ' : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
      {t' : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
      (d : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ' t'),
      (mapComp tlPrfMk (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
        (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) d)).queries wtMkPrf (fun _ => 0) = 0 := by
    intro Γ' t' d
    induction d with
    | ret _ => rfl
    | sample s _ => cases s <;> rfl
    | query g _ => cases g <;> rfl
    | bind _ _ ih1 ih2 =>
        simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp,
          Comp.queries, ih1, ih2]
    | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp,
          Comp.queries, ih1, ih2]; exact Nat.max_self 0
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
        simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, mapComp,
          Comp.queries, ih, Nat.mul_zero]
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5PrimChal1
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1
  simp only [Comp.queries, Nat.zero_add]
  erw [Computational.Proofs.SignalPqxdh.AtomicLift.compRename_queries]
  exact hL c

section MkSendHandleQL

private theorem ql_pure {ι : Type} {T : OracleSpec ι} {α : Type}
    {P : T.Domain → Bool} {Post : α → ℕ → Prop} {a : α} {n : ℕ} (h : Post a n) :
    QueriesLeave P Post (pure a : OracleComp T α) n := h

attribute [local irreducible] QueriesLeave

private theorem mkSendBaseArm_ql_step (S : Setup)
    {arg : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₁ Δ]
      [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext Γ₂ Δ],
      Var Γ₁ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.authM5StateTy →
      Var Γ₂ arg →
      Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Δ
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.RSM5)
    (f : SampFn pqPrfMkIface) (st : mkSendShadowStHTy.denote) (recvRem r : ℕ)
    (hr : mkSendPot st + recvRem ≤ r)
    (a : (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy arg).denote)
    (qV : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy.denote) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' => mkSendPot p.2 + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths
        (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA)
          (mkSendBaseArmC S step))))
        (.cons a (.cons st (.cons qV .nil)))) r := by
  rw [wireEval_reSamp_canonPrfMk_shadowArmC]
  have hqb := wireEval_mk_qb f (mkSendBaseArmC S step) (.cons a (.cons st.1 (.cons qV .nil)))
  have hq0 : (mkSendBaseArmC S step).queries wtMkPrf (fun _ => 0) = 0 := by
    unfold mkSendBaseArmC
    simp only [Comp.queries, Nat.add_zero]
    exact liftM5PrimChal1_queries_wtMkPrf_zero _ _
  rw [hq0] at hqb
  refine ql_bind (ql_of_zero hqb) fun r0 r' ⟨hr0, hr'⟩ => ?_
  unfold mkSendBaseArmC at hr0
  obtain ⟨w0, _, hp⟩ := support_wireEval_mapQ_bind_loc f hr0
  have hpEq := support_wireEval_mapQ_ret_loc f hp; subst hpEq
  refine ql_pure ?_
  change mkSendPot (((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkAtomSetMstE
    (.fst .v2) (.snd .v0)).eval (.cons w0 (.cons a (.cons st.1 (.cons qV .nil)))), st.1.2), st.2) + recvRem ≤ r'
  simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
  have hEq : mkSendPot (((st.1.1.1, (st.1.1.2.1, (st.1.1.2.2.1, (st.1.1.2.2.2.1, w0.2)))), st.1.2), st.2) =
      mkSendPot st := rfl
  rw [hEq]; omega

private theorem mkSendRoArm_ql (S : Setup) (F : AuthKindFuels) (f : SampFn pqPrfMkIface)
    (st : mkSendShadowStHTy.denote) (recvRem r : ℕ) (hr : mkSendPot st + recvRem ≤ r)
    (a : (ReductionDsl.PB 192).denote)
    (qV : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy.denote) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' => mkSendPot p.2 + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (shadowArmC (mkSendArm_roQuery S F))))
        (.cons a (.cons st (.cons qV .nil)))) r := by
  rw [wireEval_reSamp_canonPrfMk_shadowArmC]
  have hq0 : (mkSendArm_roQuery S F).queries wtMkPrf (fun _ => 0) = 0 :=
    compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)
  have hqb := wireEval_mk_qb f (mkSendArm_roQuery S F) (.cons a (.cons st.1 (.cons qV .nil)))
  rw [hq0] at hqb
  refine ql_bind (ql_of_zero hqb) fun r0 r' ⟨hr0, hr'⟩ => ?_
  unfold mkSendArm_roQuery at hr0
  obtain ⟨w0, _, hp⟩ := support_wireEval_mapQ_bind_loc f hr0
  have hpEq := support_wireEval_mapQ_ret_loc f hp; subst hpEq
  refine ql_pure ?_
  change mkSendPot (((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkAtomSetMstE
    (.fst .v2) (.fst (.snd .v0))).eval (.cons w0 (.cons a (.cons st.1 (.cons qV .nil)))), w0.2.2), st.2) + recvRem ≤ r'
  simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
  have hEq : mkSendPot (((st.1.1.1, (st.1.1.2.1, (st.1.1.2.2.1, (st.1.1.2.2.2.1, w0.2.1)))), w0.2.2), st.2) =
      mkSendPot st := rfl
  rw [hEq]; omega

private theorem mkSendRoRootArm_ql (S : Setup) (F : AuthKindFuels) (f : SampFn pqPrfMkIface)
    (st : mkSendShadowStHTy.denote) (recvRem r : ℕ) (hr : mkSendPot st + recvRem ≤ r)
    (a : (Ty.prod (ReductionDsl.PB 32) (ReductionDsl.PB 32)).denote)
    (qV : Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authQueryAtomicTy.denote) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' => mkSendPot p.2 + recvRem ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (shadowArmC (mkSendArm_roRootQuery S F))))
        (.cons a (.cons st (.cons qV .nil)))) r := by
  rw [wireEval_reSamp_canonPrfMk_shadowArmC]
  have hq0 : (mkSendArm_roRootQuery S F).queries wtMkPrf (fun _ => 0) = 0 :=
    compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)
  have hqb := wireEval_mk_qb f (mkSendArm_roRootQuery S F) (.cons a (.cons st.1 (.cons qV .nil)))
  rw [hq0] at hqb
  refine ql_bind (ql_of_zero hqb) fun r0 r' ⟨hr0, hr'⟩ => ?_
  unfold mkSendArm_roRootQuery at hr0
  obtain ⟨w0, _, hp⟩ := support_wireEval_mapQ_bind_loc f hr0
  have hpEq := support_wireEval_mapQ_ret_loc f hp; subst hpEq
  refine ql_pure ?_
  change mkSendPot (((Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkAtomSetMstE
    (.fst .v2) (.fst (.snd .v0))).eval (.cons w0 (.cons a (.cons st.1 (.cons qV .nil)))), w0.2.2), st.2) + recvRem ≤ r'
  simp only [Expr.eval, Expr.v0, Expr.v2, Env.get]
  have hEq : mkSendPot (((st.1.1.1, (st.1.1.2.1, (st.1.1.2.2.1, (st.1.1.2.2.2.1, w0.2.1)))), w0.2.2), st.2) =
      mkSendPot st := rfl
  rw [hEq]; omega

private theorem mkSend_handle_ql (S : Setup) (F : AuthKindFuels) (f : SampFn pqPrfMkIface)
    (st : mkSendShadowStHTy.denote) (t : AuthQuery S) (recvRem r : ℕ)
    (hr : mkSendPot st + recvRem ≤ r) (hRecv : isAuthRecvQuery (.inr t) → 1 ≤ recvRem) :
    QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' =>
        mkSendPot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
      (wireEval (reSampC f (canonPrfMkC tightWidths (mkSendKindHandleCH S F)))
        (.cons st (.cons ((authCodec S).qenc t) .nil))) r := by
  unfold mkSendKindHandleCH
  refine dispMk_elim S f st ((authCodec S).qenc t) _ _ _ _ _ _ _ _ _ _ _ _
    (P := fun oa => QueriesLeave (mkP0 f)
      (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' =>
        mkSendPot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r') oa r) ?_
  cases t with
  | initPrin u =>
      rw [show (authCodec S).qenc (.initPrin u) = .inl u.val from rfl]
      dsimp only [dispMkEval, isAuthRecvQuery]; simp only [↓reduceIte]
      exact mkSendBaseArm_ql_step S (arg := .nat)
        (fun mst u => Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5InitPrin1KeyB true F.K_on mst u)
        f st recvRem r hr u.val _
  | corruptIK u =>
      rw [show (authCodec S).qenc (.corruptIK u) = .inr (.inl u.val) from rfl]
      dsimp only [dispMkEval, isAuthRecvQuery]; simp only [↓reduceIte]
      exact mkSendBaseArm_ql_step S (arg := .nat)
        (fun mst u => Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5CorruptB true F.K_on mst u)
        f st recvRem r hr u.val _
  | genSPK u j =>
      rw [show (authCodec S).qenc (.genSPK u j) = .inr (.inr (.inl (u.val, j.val))) from rfl]
      dsimp only [dispMkEval, isAuthRecvQuery]; simp only [↓reduceIte]
      exact mkSendBaseArm_ql_step S (arg := .prod .nat .nat)
        (fun mst x => Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5GenSpkB true F.K_on mst x)
        f st recvRem r hr (u.val, j.val) _
  | genOPK u j o =>
      rw [show (authCodec S).qenc (.genOPK u j o) = .inr (.inr (.inr (.inl (u.val, (j.val, o.val))))) from rfl]
      dsimp only [dispMkEval, isAuthRecvQuery]; simp only [↓reduceIte]
      exact mkSendBaseArm_ql_step S (arg := .prod .nat (.prod .nat .nat))
        (fun mst x => Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5GenOpkB true F.K_on mst x)
        f st recvRem r hr (u.val, (j.val, o.val)) _
  | registerKey u =>
      rw [show (authCodec S).qenc (.registerKey u) =
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr u)))))))))) from rfl]
      dsimp only [dispMkEval, isAuthRecvQuery]; simp only [↓reduceIte]
      exact mkSendBaseArm_ql_step S (arg := _root_.SignalPqxdh.LegacyCosted.B 32)
        (fun mst sk => Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.m5RegisterB true mst sk)
        f st recvRem r hr u _
  | roQuery sec =>
      rw [show (authCodec S).qenc (.roQuery sec) =
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl sec)))))))) from rfl]
      dsimp only [dispMkEval, isAuthRecvQuery]; simp only [↓reduceIte]
      exact mkSendRoArm_ql S F f st recvRem r hr sec _
  | roRootQuery rk dh =>
      rw [show (authCodec S).qenc (.roRootQuery rk dh) =
        .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (rk, dh)))))))))) from rfl]
      dsimp only [dispMkEval, isAuthRecvQuery]; simp only [↓reduceIte]
      exact mkSendRoRootArm_ql S F f st recvRem r hr (rk, dh) _
  | revealDhSecrets =>
      dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
      simp only [↓reduceIte]
      rw [wireEval_reSamp_canonPrfMk_shadowArmC]
      refine ql_bind (ql_of_zero (wireEval_mk_qb f (.ret (.pair (.inl .unit) .v1)) _)) fun r0 r' ⟨hr0, hr'⟩ => ?_
      have hpEq := support_wireEval_mapQ_ret_loc f hr0; subst hpEq
      refine ql_pure ?_
      change mkSendPot (st.1, st.2) + recvRem ≤ r'
      rw [Prod.mk.eta]; omega
  | sendOPK _ _ _ _ _ | sendNoOPK _ _ _ _ _ =>
      dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
      simp only [↓reduceIte]
      unfold mkSendArm_sendH
      refine (wireEval_reSamp_canonPrfMk_shadowBindC f _ _ _ _ _).symm ▸ ?_
      refine ql_bind (Mid := fun p r1 =>
        (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + recvRem ≤ r1) ?_ ?_
      · refine (wireEval_reSamp_canonPrfMk_liftM5Comp1 f _ _ _).symm ▸ ?_
        exact mkSend_legSend_ql S F.K_on F.K_ro _ f st.1.1 _ st.2 recvRem r hr
      · intro p r1 hr1
        refine ql_bind (mkSend_sync_ql f F.K_cap .v0 (.snd .v2) _ r1) ?_
        intro q0 r2 ⟨hidx, hsc, hr2⟩
        refine ql_pure ?_
        change mkSendPot (q0.2, p.2) + recvRem ≤ r2
        simp only [mkSendPot, mkSendIdx, mkSendSc, hidx, hsc]
        exact le_trans hr1 hr2
  | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ =>
      dsimp only [dispMkEval, authCodec, _root_.SignalPqxdh.Costed.authQenc, isAuthRecvQuery]
      simp only [↓reduceIte]
      have hge1 : 1 ≤ recvRem := hRecv trivial
      unfold mkSendArm_recvH
      refine (wireEval_reSamp_canonPrfMk_shadowBindC f _ _ _ _ _).symm ▸ ?_
      refine ql_bind (Mid := fun p r1 =>
        (if p.1.2.2.2.1 ≤ p.1.2.2.1 then 1 else 0) + (recvRem - 1) ≤ r1) ?_ ?_
      · refine (wireEval_reSamp_canonPrfMk_liftM5Comp1 f _ _ _).symm ▸ ?_
        exact mkSend_legRecv_ql S F.K_on F.K_ro _ f st.1.1 _ st.2 (recvRem - 1) r
          (by change (if st.1.1.2.2.1 ≤ st.1.1.2.1 then 1 else 0) + (recvRem - 1 + 1) ≤ r
              rw [Nat.sub_add_cancel hge1]; exact hr)
      · intro p r1 hr1
        refine ql_bind (mkSend_sync_ql f F.K_cap .v0 (.snd .v2) _ r1) ?_
        intro q0 r2 ⟨hidx, hsc, hr2⟩
        refine ql_pure ?_
        change mkSendPot (q0.2, p.2) + (recvRem - 1) ≤ r2
        simp only [mkSendPot, mkSendIdx, mkSendSc, hidx, hsc]
        exact le_trans hr1 hr2

end MkSendHandleQL

private theorem mkSend_loop_ql (S : Setup) (f : SampFn pqPrfMkIface)
    (cHdl : Comp pqAtomicOps (reSampI pqPrfMkIface f)
      [mkSendShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R mkSendShadowStHTy))
    (hStep : ∀ st t recvRem r, mkSendPot st + recvRem ≤ r → (isAuthRecvQuery (.inr t) → 1 ≤ recvRem) →
      QueriesLeave (mkP0 f)
        (fun (p : ((authCodec S).R.prod mkSendShadowStHTy).denote) r' =>
          mkSendPot p.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
        (wireEval cHdl (.cons st (.cons ((authCodec S).qenc t) .nil))) r)
    (m : OracleComp (unifSpec + authSpec S) Bool) :
    ∀ (recvRem r : ℕ) (st : mkSendShadowStHTy.denote),
      IsQueryBoundP m isAuthRecvQuery recvRem → mkSendPot st + recvRem ≤ r →
      QueriesLeave (mkP0 f) (fun _ _ => True)
        ((simulateQ (wireHandlerImpl (C := authCodec S) cHdl) m).run st) r := by
  induction m using OracleComp.inductionOn with
  | pure a => intro _ _ _ _ _; trivial
  | query_bind q k ih =>
      intro recvRem r st hRecv hle
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hRecv
      rcases q with u | t
      · have hrun : (simulateQ (wireHandlerImpl (C := authCodec S) cHdl)
            (liftM ((unifSpec + authSpec S).query (.inl u)) >>= k)).run st =
            ((liftM ((unifSpec + wireSpec (reSampI pqPrfMkIface f)).query (.inl u)) : OracleComp _ _) >>=
              fun a => (simulateQ (wireHandlerImpl (C := authCodec S) cHdl) (k a)).run st) := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_lift]
        rw [hrun]
        have hnot : ¬isAuthRecvQuery (S := S) (.inl u) := fun h => by simp [isAuthRecvQuery] at h
        simp only [hnot, not_false_eq_true, true_or, true_and] at hRecv
        refine ql_bind (ql_of_zero ?_) (fun a r' ⟨_, hr'⟩ => ih a recvRem r' st (hRecv a) (le_trans hle hr'))
        rw [OracleComp.isQueryBoundP_query_iff]; intro hP; exact absurd hP (mkP0_inl f u)
      · have hrun : (simulateQ (wireHandlerImpl (C := authCodec S) cHdl)
            (liftM ((unifSpec + authSpec S).query (.inr t)) >>= k)).run st =
            (((fun p => ((authCodec S).rdec t p.1, p.2)) <$>
              wireEval cHdl (.cons st (.cons ((authCodec S).qenc t) .nil))) >>=
              fun v => (simulateQ (wireHandlerImpl (C := authCodec S) cHdl) (k v.1)).run v.2) := by
          simp [wireHandlerImpl, StateT.run_bind, StateT.run_mk]
        rw [hrun]
        by_cases hr : isAuthRecvQuery (.inr t)
        · simp only [hr, not_true_eq_false, false_or] at hRecv
          refine ql_bind (ql_map
            (Post := fun v r' => mkSendPot v.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
            (fun p : ((authCodec S).R.prod mkSendShadowStHTy).denote => ((authCodec S).rdec t p.1, p.2))
            (hStep st t recvRem r hle (fun _ => hRecv.1))) ?_
          intro v r' hr'
          simp only [hr, ↓reduceIte] at hr'
          exact ih v.1 (recvRem - 1) r' v.2 (hRecv.2 v.1) hr'
        · simp only [hr, not_false_eq_true, true_or, true_and] at hRecv
          refine ql_bind (ql_map
            (Post := fun v r' => mkSendPot v.2 + (if isAuthRecvQuery (.inr t) then recvRem - 1 else recvRem) ≤ r')
            (fun p : ((authCodec S).R.prod mkSendShadowStHTy).denote => ((authCodec S).rdec t p.1, p.2))
            (hStep st t recvRem r hle (fun h => absurd h hr))) ?_
          intro v r' hr'
          simp only [hr, ↓reduceIte] at hr'
          exact ih v.1 recvRem r' v.2 (hRecv v.1) hr'

private theorem mkSend_init_q0 (S : Setup) (b : QueryBudget) :
    (mkSendKindInitCH S b).queries wtMkPrf (fun _ => 0) = 0 := by
  dsimp only [mkSendKindInitCH,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowInitC,
    Comp.queries]
  exact compQueries_wtMkPrf_zero_of_B _ (by as_aux_lemma => kernel_rfl)

private theorem mkSend_fin_q0 (S : Setup) (F : AuthKindFuels) :
    (mkSendKindFinishCH S F).queries wtMkPrf (fun _ => 0) = 0 := by
  dsimp only [mkSendKindFinishCH,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowFstC,
    Comp.queries]
  exact (Nat.zero_add _).trans ((compRename_queries _ _ _ _).trans (liftM5PrimChal1_queries_zero _ _))

theorem m5MkSend_wireRedR_queryCaps {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (authGame S) b.q_total (authKindCounts b) n oa)
    (hOK : AuthAdvOK S b oa) :
    ∀ j : Fin 2,
      IsQueryBoundP
        (wireRedR (reSampR (pqBaseSampFn w (pos64 hs.1.1))
          (canonPrfMkR tightWidths (prfMkSend1KeyKindProgH S b))) (fun _ => oa) ())
        (fun q => wirePred ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (pos64 hs.1.1)))
          (mkChalPreds j) q = true)
        (![S.N_recv_tot + 1, primQueryBudget S b] j) := by
  refine fin2_cases_loc ?_ ?_
  · set f := pqBaseSampFn w (pos64 hs.1.1)
    rw [wireRedR_reSamp_canonPrfMk_eq]
    dsimp only [prfMkSend1KeyKindProgH, Matrix.cons_val_zero]
    refine ql_to_qb (P := mkP0 f) (Post := fun _ _ => True) ?_
    unfold wireRed
    have hInitQb := wireEval_mk_qb f (mkSendKindInitCH S b) (.cons () .nil)
    rw [mkSend_init_q0 S b] at hInitQb
    refine ql_bind (ql_of_zero hInitQb) ?_
    intro initRes r1 ⟨_, hr1⟩
    have hPot0 := mkSendPot_le_one initRes.2
    refine ql_bind (mkSend_loop_ql S f _
      (mkSend_handle_ql S (AuthKindFuels.ofBudget S b) f) oa S.N_recv_tot r1 initRes.2 hOK.2.2.1 (by omega)) ?_
    intro res r2 _
    have hFin0 := mkSend_fin_q0 S (AuthKindFuels.ofBudget S b)
    generalize mkSendKindFinishCH S (AuthKindFuels.ofBudget S b) = cF at hFin0 ⊢
    have hFinQb := wireEval_mk_qb f cF (.cons res.2 (.cons res.1 .nil))
    rw [hFin0] at hFinQb
    exact ql_mono (fun _ _ _ => trivial) (ql_of_zero hFinQb)
  · have hq := prfMkSend1KeyKindProgH_q_prim S b
    generalize prfMkSend1KeyKindProgH S b = kP at hq ⊢
    exact (mk_prim_queryBound_of_prog (pqBaseSampFn w (pos64 hs.1.1)) kP hq oa hAdv.1 ()).mono le_rfl

end MkQueryCaps

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCoreStatic
