/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightLink  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseRo
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn

/-!
# Canonical Word-RAM Definitions, Tight Stats, Fuels, & `RedGenOK1HT` for Audit-M5 PRF Arms (`PqMFAuthM5PrfDefs`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Compile/`, `std3` axioms only).
Provides the complete Layer-2 Word-RAM compilation foundation for all 4 Audit-M5 PRF arms
(`ckSend`, `ckRecv`, `mkSend`, `mkRecv`):
1. Per-query-kind `SplitCost1Cert` & `ArmSplit1OK` at `stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)`.
2. Canonical reductions (`canonM5{CkSend,CkRecv,MkSend,MkRecv}R`), native `RedCode`s (`m5*NatRC`),
   and total `OracleRAMTransducer`s (`m5{CkSend,CkRecv,MkSend,MkRecv}Red`).
3. `RawStats1 (2 ^ 22)` and `TightCert1 (2 ^ 30)`.
4. `RedGenOK1HT` (`pqAuthEMF w`, `Bm = 35`, `RAMMacros.none`).
5. All static fuel obligations (`tStep_le`, `total_le`, `RAMKindBudget`).
6. Per-kind `costAtS` (`35 * costAtS ≤ 10850 * cOn / cOff`) and per-phase executed-query bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs

open OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMKindBudget RAMMacros wordsFor)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr Iface PB Ty bits
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthChalIface pqAuthPrimIface pqPrfMkIface
  msgKeyPrfOracle)
open _root_.SignalPqxdh.Security (authChalIfacePrimQueryWeight authKindCounts
  authPrimIfacePrimQueryWeight authQueryKind samplerZeroQueryWeight stepCostBudgetRAM
  stepCostBudgetSplit stepCostBudgetSplitRAM le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le)
open _root_.SignalPqxdh.Security.RAM (authWireMin)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiAuthPrim aiPrfMk compRename_cost
  compRename_queries mapComp_queries_le one_le_pqAuthPrimIface_qCost tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (avl_split_budget_le dispatchAuthQ_queries_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostH
  (ofBudget_M_dh_le_M_on)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH
  (shadowArmC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost
  (shadowArmC_cost shadowArmC_queries shadowBindC_queries shadowFstC_cost shadowInitC_cost
   shadowInitC_queries)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (ckSendKindFinishCH ckSendKindHandleCH ckSendKindInitCH mkSendKindFinishCH mkSendKindHandleCH
   mkSendKindInitCH prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendHCost
  (ckSendArm_roQuery_cost_le ckSendArm_roRootQuery_cost_le
   ckSendKindFinishCH_bounds ckSendKindHandleCH_bounds ckSendKindInitCH_bounds
   mkSendArm_roQuery_cost_le mkSendArm_roRootQuery_cost_le
   mkSendKindFinishCH_bounds mkSendKindHandleCH_bounds mkSendKindInitCH_bounds
   prfCkSend1KeyKindProgH_handleCost_le_RAM prfCkSend1KeyKindProgH_size_le
   prfCkSend1KeyKindProgH_totalCost_le_RAM
   prfMkSend1KeyKindProgH_handleCost_le_RAM prfMkSend1KeyKindProgH_size_le
   prfMkSend1KeyKindProgH_totalCost_le_RAM)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (prfCkRecv1KeyKindProgH prfCkRecvKindFinishCH prfCkRecvKindHandleCH prfCkRecvKindInitCH
   prfMkRecv1KeyKindProgH prfMkRecvKindFinishCH prfMkRecvKindHandleCH prfMkRecvKindInitCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotHCost
  (prfCkRecv1KeyKindProgH_handleCost_le_RAM prfCkRecv1KeyKindProgH_size_le
   prfCkRecv1KeyKindProgH_totalCost_le_RAM prfCkRecvKindFinishCH_cost_le
   prfCkRecvKindHandleCH_bounds prfCkRecvKindInitCH_cost_le prfCkRecvKindInitCH_queries_prim_eq
   prfMkRecv1KeyKindProgH_handleCost_le_RAM prfMkRecv1KeyKindProgH_size_le
   prfMkRecv1KeyKindProgH_totalCost_le_RAM prfMkRecvKindFinishCH_cost_le
   prfMkRecvKindHandleCH_bounds prfMkRecvKindInitCH_cost_le prfMkRecvKindInitCH_queries_prim_eq
   slotRoArmC_cost_le slotRoRootArmC_cost_le)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend
  (ckSendH_finish_nb ckSendH_finish_pb ckSendH_handle_nb ckSendH_handle_pb
   ckSendH_inRange ckSendH_init_nb ckSendH_init_pb ckSendH_pqAuthMFOpB
   mkSendH_finish_nb mkSendH_finish_pb mkSendH_handle_nb mkSendH_handle_pb
   mkSendH_inRange mkSendH_init_nb mkSendH_init_pb mkSendH_max32768 mkSendH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot
  (ckRecvH_finish_nb ckRecvH_finish_pb ckRecvH_handle_nb ckRecvH_handle_pb
   ckRecvH_inRange ckRecvH_init_nb ckRecvH_init_pb ckRecvH_pqAuthMFOpB
   mkRecvH_finish_nb mkRecvH_finish_pb mkRecvH_handle_nb mkRecvH_handle_pb
   mkRecvH_inRange mkRecvH_init_nb mkRecvH_init_pb mkRecvH_max32768 mkRecvH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth
  (authPhaseB_clampPhase1 canonAuthPrimC_stats canonPrfMkC_stats compNB_clampPhase1)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
  (auth_handlePC_small22 natFinishPC_small22 natInitPC_small22 wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
  (noQHM_authRSer noQHM_boolSer noQHM_natFinishPC noQHM_natHandlePC noQHM_natInitPC
   noQHM_pqAuthPrimQuerySer noQHM_pqPrfMkQuerySer noQHM_unitSer)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (generic_auth_raw1)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC queries_reSampC reSampC
  reSampI reSampR)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_le_cost
  costAtS_le_arm_cost_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthC3aRes (queries_unit_le_cost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (pureEval?_canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange PrfMkTagInRange
  ansBridgeReSamp canonAuthPTagQuery canonAuthPrimC canonAuthPrimC_queries canonAuthPrimR
  canonPrfMkC canonPrfMkC_queries canonPrfMkQuery canonPrfMkR canonSaltE fit32VarE mapQueryComp
  mapQueryRed pqAuthPrimWireSecW pqPrfMkWireSecW tightWidths zero32E)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (PrfMkTagMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampExprSize clampIn1 clampPhase1
  cost_clampPhase1_le queries_clampPhase1 redOpsB_pqAuthMFOpB_clampIn1 redQueriesIn_clampIn1
  size_clampIn1_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplit1OK ArmSplitNums
  authNIO_ge_n canonAuPrimC_cost_le costAtS_reSampC
  cost_widenPBE_le_succ mapQueryComp_costAtS_le_mul mapQueryComp_cost_le_mul natRC_all_fuels_ok
  pqCanonKindList stepCostBudgetRAM_floor)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (authKindCounts_le_q_total pqCanonQFix
  pqCanonQKind pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap fits_of_le_two_pow_24)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (SplitCost1Cert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT
  canonAuthPrim_pqAuthEMFG_redGenOK1HT canonPrfMk_pqAuthEMFG_redGenOK1HT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_le
  auPrfMkCapG auPrfMkCapG_le pqECNatAuthPrimG pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen boolSer_len layW_authQ
  layW_bool layW_pbPair layW_unit natRC pbPairLay_phaseDesLen sp_boolSer sp_unitSer
  unitLay_phaseDesLen unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authRSer boolLay boolSer
  pbPairLay unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer pqPrfMkQuerySer)

/-! ## §1. Dispatch `costAtS` Helpers & Canonicalizer `cost`/`costAtS` Multipliers -/

private theorem one_le_pqPrfMkIface_qCost (g : pqPrfMkIface.Tag) : 1 ≤ pqPrfMkIface.qCost g := by
  rcases g with t | _
  · exact one_le_pqAuthPrimIface_qCost t
  · dsimp only [pqPrfMkIface, pqAuthChalIface, msgKeyPrfOracle]; omega

private theorem bits_min_send_le_log_sess (S : Setup) (b : QueryBudget) :
    bits (min b.q_total S.N_send_tot) ≤ Nat.log 2 S.N_sess_tot + 1 := by
  have hle : min b.q_total S.N_send_tot ≤ S.N_sess_tot :=
    le_trans (Nat.min_le_right _ _) (by dsimp [_root_.SignalPqxdh.Setup.N_sess_tot]; omega)
  have h1 : bits (min b.q_total S.N_send_tot) ≤ bits S.N_sess_tot := _root_.ReductionDsl.bits_mono hle
  unfold bits at h1 ⊢; omega

private theorem queriesIn_and {S_sig : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S_sig}
    {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T} {P Q : I.Tag → Prop}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (c : Comp O I Γ t) :
    QueriesIn P c → QueriesIn Q c → QueriesIn (fun g => P g ∧ Q g) c := by
  induction c with
  | ret _ | sample _ _ => intro _ _; trivial
  | query _ _ => intro hp hq; exact ⟨hp, hq⟩
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      intro hp hq; exact ⟨ih1 hp.1 hq.1, ih2 hp.2 hq.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      intro hp hq; exact ih hp hq

private theorem totalCost1_sum_le {Sg : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops Sg}
    {ι : Type} {T : OracleSpec ι} {I : Iface Sg T} {κ : Type} {G : OracleSpec κ}
    {Cd : _root_.ReductionDsl.GameCodec Sg G} {rIn aIn aOut out : Ty Sg}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    R.init.cost + q * R.handle.cost + R.finish.cost ≤ R.totalCost q := by
  dsimp [CostedReduction.totalCost]
  have h1 : R.handle.cost ≤ max I.uCost (R.handle.cost + Cd.codecCost) :=
    le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  have h2 := Nat.mul_le_mul_left q h1
  omega

private theorem arm1_cost_triples {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : _root_.ReductionDsl.GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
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
  refine ⟨h1.trans (Nat.mul_le_mul_right _ hKM), ?_, h3.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hK) hC)⟩
  have h4 := Nat.mul_le_mul_right (stepCostBudgetRAM S b) hK35
  nlinarith

private theorem dispatchAuthQ_v1_costAtS_kind1_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    (a1 : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (a2 : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (a5 : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a6 : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (a11 : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (st : sTy.denote) (q : AuthQuery S) {B₁ : ℕ}
    (hk : authQueryKind q = 1) (hRo : a9.cost ≤ B₁) (hRt : a10.cost ≤ B₁) :
    costAtS (dispatchAuthQ (Γ := [sTy, authQueryAtomicTy]) (.var (.succ .zero))
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      B₁ + 20 := by
  let prog := dispatchAuthQ (Γ := [sTy, authQueryAtomicTy]) (.var (.succ .zero))
    a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  cases q with
  | roQuery sec =>
      have hD : DispatchesToS prog (.cons st (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) 18 _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hL := costAtS_le_arm_cost_of_dispatchesToS hD (by omega : 18 ≤ 20)
      simp only [compRename_cost] at hL
      exact hL.trans (Nat.add_le_add_right hRo 20)
  | roRootQuery rk dh =>
      have hD : DispatchesToS prog
          (.cons st (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) 20 _ _ :=
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
        DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
      have hL := costAtS_le_arm_cost_of_dispatchesToS hD (Nat.le_refl 20)
      simp only [compRename_cost] at hL
      exact hL.trans (Nat.add_le_add_right hRt 20)
  | initPrin _ | corruptIK _ | genSPK _ _ | genOPK _ _ _ | sendOPK _ _ _ _ _
  | sendNoOPK _ _ _ _ _ | recvOPK _ _ _ _ | recvNoOPK _ _ _ _ | revealDhSecrets
  | registerKey _ => simp [authQueryKind] at hk

private theorem cost_canonAuthPTagQuery_inj {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht : AuthPTagInRange tightWidths t) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 310 * (e.cost + t.qCost) := by
  have hP := canonAuPrimC_cost_le (Comp.query (I := pqAuthPrimIface) t e) ht
  have hEq : (canonAuthPTagQuery tightWidths inj t e).cost =
      (canonAuthPrimC tightWidths (Comp.query (I := pqAuthPrimIface) t e)).cost := by
    rcases t with t0 | t0 <;> cases t0 <;>
      simp only [canonAuthPTagQuery, canonAuthPrimC, mapQueryComp, Comp.cost, hinj]
    all_goals split_ifs with h
    all_goals first
      | (rcases h with ⟨rfl, rfl⟩; simp only [Comp.cost, hinj])
      | simp only [Comp.cost, hinj]
  rw [hEq]; exact hP

theorem canonM5PrimC_costAtS_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (hc : QueriesIn (AuthPTagInRange tightWidths) c) (ρ : Env Γ) :
    costAtS (canonAuthPrimC tightWidths c) ρ ≤ 310 * costAtS c ρ := by
  have h := mapQueryComp_costAtS_le_mul (K := 310) (by decide)
    (fun g e => canonAuthPTagQuery tightWidths
      (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
    (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths _ (fun _ _ _ => rfl) g e ρ')
    (fun g hg e => cost_canonAuthPTagQuery_inj _ (fun _ _ => rfl) g hg e) c hc ρ
  simpa [canonAuthPrimC] using h

private theorem cost_canonM5MkQuery {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfMkIface.Tag) (hg : PrfMkTagInRange tightWidths g ∧ PrfMkTagMax 32768 g)
    (e : Expr pqAtomicOps Γ (pqPrfMkIface.dom g)) :
    (canonPrfMkQuery tightWidths g e).cost ≤ 310 * (Comp.query g e).cost := by
  rcases g with t0 | s
  · exact cost_canonAuthPTagQuery_inj
      (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
      (fun _ _ => rfl) t0 hg.1 e
  · let s' : ℕ+ := s
    have hs : s'.val ≤ 32768 := hg.2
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

theorem canonM5MkC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (h1 : QueriesIn (PrfMkTagInRange tightWidths) c) (h2 : QueriesIn (PrfMkTagMax 32768) c) :
    (canonPrfMkC tightWidths c).cost ≤ 310 * c.cost := by
  have h12 : QueriesIn (fun g => PrfMkTagInRange tightWidths g ∧ PrfMkTagMax 32768 g) c :=
    queriesIn_and c h1 h2
  have h := mapQueryComp_cost_le_mul (K := 310) (by decide)
    (fun g e => canonPrfMkQuery tightWidths g e) cost_canonM5MkQuery c h12
  simpa [canonPrfMkC] using h

theorem canonM5MkC_costAtS_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (h1 : QueriesIn (PrfMkTagInRange tightWidths) c) (h2 : QueriesIn (PrfMkTagMax 32768) c)
    (ρ : Env Γ) :
    costAtS (canonPrfMkC tightWidths c) ρ ≤ 310 * costAtS c ρ := by
  have h12 : QueriesIn (fun g => PrfMkTagInRange tightWidths g ∧ PrfMkTagMax 32768 g) c :=
    queriesIn_and c h1 h2
  have h := mapQueryComp_costAtS_le_mul (K := 310) (by decide)
    (fun g e => canonPrfMkQuery tightWidths g e)
    (fun g e ρ' => by
      rcases g with t0 | s
      · exact pureEval?_canonAuthPTagQuery tightWidths
          (fun t' e' => Comp.query (I := pqPrfMkIface) (Sum.inl t') e')
          (fun _ _ _ => rfl) t0 e ρ'
      · dsimp only [canonPrfMkQuery]; rfl)
    cost_canonM5MkQuery c h12 ρ
  simpa [canonPrfMkC] using h

/-! ## §2. Per-Query-Kind `SplitCost1Cert` & `ArmSplit1OK` for All 4 M5 PRF Arms -/

private theorem stepCostBudgetSplit_eq_RAM (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    stepCostBudgetSplit S b q_off = stepCostBudgetSplitRAM S b q_off := rfl

private theorem shArm_cost_le' {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {a σR r : Ty pqAtomicSig}
    {Γ : List (Ty pqAtomicSig)} {m : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)}
    {B : ℕ} (hm : m.cost ≤ B) :
    (shadowArmC (sh := Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH.shA) m).cost ≤
      B + 14 := by
  rw [shadowArmC_cost]; omega

/-- Split-cost certificate for `prfCkSend1KeyKindProgH` (`Auth.ckSend`). -/
def prfCkSend1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfCkSend1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (822 + 2 * Nat.log 2 S.N_sess_tot) +
      (320 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 180000 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := (ckSendKindInitCH_bounds S b).1
      have hLog := bits_min_send_le_log_sess S b
      have hF := (ckSendKindFinishCH_bounds S F).1
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      rw [hMdh, hKon] at hF
      dsimp only [prfCkSend1KeyKindProgH, F] at hF ⊢; omega
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (ckSendKindHandleCH_bounds S F).1
    off_le := fun st t ht => by
      dsimp only [prfCkSend1KeyKindProgH]; unfold ckSendKindHandleCH
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t
        (B₁ := 4420 * bits F.K_cap + 1660) ht ?_ ?_).trans (by omega)
      · exact (shArm_cost_le' (ckSendArm_roQuery_cost_le S F)).trans (by omega)
      · exact (shArm_cost_le' (ckSendArm_roRootQuery_cost_le S F)).trans (by omega)
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1, hKdh, hKon]
      have hOn : F.M_on * (180000 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro + 8500 * bits F.K_cap) ≤
          F.M_on * (180000 + 15825 * F.M_on + 32768 * F.M_dh + 825 * F.M_off + (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b (b.q_ro + b.q_roRoot))
      change ((822 + 2 * Nat.log 2 S.N_sess_tot) +
          (320 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)) +
        F.M_on * (180000 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro + 8500 * bits F.K_cap) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      nlinarith }

/-- Split-cost certificate for `prfMkSend1KeyKindProgH` (`Auth.mkSend`). -/
def prfMkSend1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfMkSend1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (822 + 2 * Nat.log 2 S.N_sess_tot) +
      (320 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 181500 + 15000 * F.K_on + 32768 * min F.K_on S.N_dh + 825 * F.K_ro + 8500 * bits F.K_cap
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := (mkSendKindInitCH_bounds S b).1
      have hLog := bits_min_send_le_log_sess S b
      have hF := (mkSendKindFinishCH_bounds S F).1
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      rw [hMdh, hKon] at hF
      dsimp only [prfMkSend1KeyKindProgH, F] at hF ⊢; omega
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (mkSendKindHandleCH_bounds S F).1
    off_le := fun st t ht => by
      dsimp only [prfMkSend1KeyKindProgH]; unfold mkSendKindHandleCH
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t
        (B₁ := 4420 * bits F.K_cap + 1660) ht ?_ ?_).trans (by omega)
      · exact (shArm_cost_le' (mkSendArm_roQuery_cost_le S F)).trans (by omega)
      · exact (shArm_cost_le' (mkSendArm_roRootQuery_cost_le S F)).trans (by omega)
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1, hKdh, hKon]
      have hOn : F.M_on * (181500 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro + 8500 * bits F.K_cap) ≤
          F.M_on * (181500 + 15825 * F.M_on + 32768 * F.M_dh + 825 * F.M_off + (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b (b.q_ro + b.q_roRoot))
      change ((822 + 2 * Nat.log 2 S.N_sess_tot) +
          (320 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)) +
        F.M_on * (181500 + 15000 * F.M_on + 32768 * F.M_dh + 825 * F.K_ro + 8500 * bits F.K_cap) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      nlinarith }

/-- Split-cost certificate for `prfCkRecv1KeyKindProgH` (`Auth.ckRecv`). -/
def prfCkRecv1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfCkRecv1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := 1070 + 2 * Nat.log 2 S.N_sess_tot
    cOn := 249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := prfCkRecvKindInitCH_cost_le S b
      have hF := prfCkRecvKindFinishCH_cost_le
      dsimp only [prfCkRecv1KeyKindProgH]; omega
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfCkRecvKindHandleCH_bounds S F).1
    off_le := fun st t ht => by
      dsimp only [prfCkRecv1KeyKindProgH]; unfold prfCkRecvKindHandleCH
      simp only [costAtS]
      have hC : (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotHaltedAtomE
          (Γ := [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotShadowStHTy,
            (authCodec S).Q]) (.fst .v0)).cost ≤ 10 := by
        simp [Expr.cost, Expr.v0]
      split_ifs
      · simp only [Expr.cost, aNoneAtomicE, Expr.v0]; omega
      · refine le_trans (Nat.add_le_add_right (Nat.add_le_add hC (dispatchAuthQ_v1_costAtS_kind1_le
          _ _ _ _ _ _ _ _ _ _ _ _ st t (B₁ := 4420 * bits F.K_cap + 1644) ht
          ((shArm_cost_le' (slotRoArmC_cost_le aiAuthPrim F.K_cap)).trans (by omega))
          ((shArm_cost_le' (slotRoRootArmC_cost_le aiAuthPrim F.K_cap)).trans (by omega)))) 1) ?_
        omega
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1, hKdh, hKon]
      have hOn : F.M_on * (249000 + 5400 * F.M_on + 42300 * F.M_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)) ≤
          F.M_on * (249000 + 15907 * F.M_on + 32768 * F.M_dh + 975 * F.M_off + (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b (b.q_ro + b.q_roRoot))
      change (1070 + 2 * Nat.log 2 S.N_sess_tot) +
        F.M_on * (249000 + 5400 * F.M_on + 42300 * F.M_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      nlinarith }

/-- Split-cost certificate for `prfMkRecv1KeyKindProgH` (`Auth.mkRecv`). -/
def prfMkRecv1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfMkRecv1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := 1070 + 2 * Nat.log 2 S.N_sess_tot
    cOn := 249000 + 5400 * F.K_on + 42300 * min F.K_on S.N_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)
    cOff := 4420 * bits F.K_cap + 1750
    fix_le := by
      have hI := prfMkRecvKindInitCH_cost_le S b
      have hF := prfMkRecvKindFinishCH_cost_le
      dsimp only [prfMkRecv1KeyKindProgH]; omega
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfMkRecvKindHandleCH_bounds S F).1
    off_le := fun st t ht => by
      dsimp only [prfMkRecv1KeyKindProgH]; unfold prfMkRecvKindHandleCH
      simp only [costAtS]
      have hC : (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotHaltedAtomE
          (Γ := [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotShadowStHTy,
            (authCodec S).Q]) (.fst .v0)).cost ≤ 10 := by
        simp [Expr.cost, Expr.v0]
      split_ifs
      · simp only [Expr.cost, aNoneAtomicE, Expr.v0]; omega
      · refine le_trans (Nat.add_le_add_right (Nat.add_le_add hC (dispatchAuthQ_v1_costAtS_kind1_le
          _ _ _ _ _ _ _ _ _ _ _ _ st t (B₁ := 4420 * bits F.K_cap + 1644) ht
          ((shArm_cost_le' (slotRoArmC_cost_le aiPrfMk F.K_cap)).trans (by omega))
          ((shArm_cost_le' (slotRoRootArmC_cost_le aiPrfMk F.K_cap)).trans (by omega)))) 1) ?_
        omega
    split_le := by
      rw [← stepCostBudgetSplit_eq_RAM]
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      rw [hK0, hK1, hKdh, hKon]
      have hOn : F.M_on * (249000 + 5400 * F.M_on + 42300 * F.M_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)) ≤
          F.M_on * (249000 + 15907 * F.M_on + 32768 * F.M_dh + 975 * F.M_off + (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b (b.q_ro + b.q_roRoot))
      change (1070 + 2 * Nat.log 2 S.N_sess_tot) +
        F.M_on * (249000 + 5400 * F.M_on + 42300 * F.M_dh + 975 * F.K_ro + (8500 * bits F.K_cap + 2100)) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      nlinarith }

@[expose] def m5CkSendSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let c := prfCkSend1KeyKindProgH_splitCert S b; ⟨c.cFix, c.cOn, c.cOff⟩

@[expose] def m5CkRecvSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let c := prfCkRecv1KeyKindProgH_splitCert S b; ⟨c.cFix, c.cOn, c.cOff⟩

@[expose] def m5MkSendSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let c := prfMkSend1KeyKindProgH_splitCert S b; ⟨c.cFix, c.cOn, c.cOff⟩

@[expose] def m5MkRecvSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let c := prfMkRecv1KeyKindProgH_splitCert S b; ⟨c.cFix, c.cOn, c.cOff⟩

theorem m5CkSendSplitNums_cOn (S : Setup) (b : QueryBudget) :
    (m5CkSendSplitNums S b).cOn =
      180000 + 15000 * (AuthKindFuels.ofBudget S b).K_on +
        32768 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        825 * (AuthKindFuels.ofBudget S b).K_ro +
        8500 * bits (AuthKindFuels.ofBudget S b).K_cap := by rfl

theorem m5CkSendSplitNums_cOff (S : Setup) (b : QueryBudget) :
    (m5CkSendSplitNums S b).cOff = 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750 := by rfl

theorem m5MkSendSplitNums_cOn (S : Setup) (b : QueryBudget) :
    (m5MkSendSplitNums S b).cOn =
      181500 + 15000 * (AuthKindFuels.ofBudget S b).K_on +
        32768 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        825 * (AuthKindFuels.ofBudget S b).K_ro +
        8500 * bits (AuthKindFuels.ofBudget S b).K_cap := by rfl

theorem m5MkSendSplitNums_cOff (S : Setup) (b : QueryBudget) :
    (m5MkSendSplitNums S b).cOff = 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750 := by rfl

theorem m5CkRecvSplitNums_cOn (S : Setup) (b : QueryBudget) :
    (m5CkRecvSplitNums S b).cOn =
      249000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
        42300 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        975 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100) := by rfl

theorem m5CkRecvSplitNums_cOff (S : Setup) (b : QueryBudget) :
    (m5CkRecvSplitNums S b).cOff = 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750 := by rfl

theorem m5MkRecvSplitNums_cOn (S : Setup) (b : QueryBudget) :
    (m5MkRecvSplitNums S b).cOn =
      249000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
        42300 * min (AuthKindFuels.ofBudget S b).K_on S.N_dh +
        975 * (AuthKindFuels.ofBudget S b).K_ro +
        (8500 * bits (AuthKindFuels.ofBudget S b).K_cap + 2100) := by rfl

theorem m5MkRecvSplitNums_cOff (S : Setup) (b : QueryBudget) :
    (m5MkRecvSplitNums S b).cOff = 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750 := by rfl

theorem m5CkSendSplitOK (S : Setup) (b : QueryBudget) :
    ArmSplit1OK (prfCkSend1KeyKindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) (m5CkSendSplitNums S b) :=
  ⟨(prfCkSend1KeyKindProgH_splitCert S b).fix_le, (prfCkSend1KeyKindProgH_splitCert S b).split_le⟩

theorem m5CkRecvSplitOK (S : Setup) (b : QueryBudget) :
    ArmSplit1OK (prfCkRecv1KeyKindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) (m5CkRecvSplitNums S b) :=
  ⟨(prfCkRecv1KeyKindProgH_splitCert S b).fix_le, (prfCkRecv1KeyKindProgH_splitCert S b).split_le⟩

theorem m5MkSendSplitOK (S : Setup) (b : QueryBudget) :
    ArmSplit1OK (prfMkSend1KeyKindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) (m5MkSendSplitNums S b) :=
  ⟨(prfMkSend1KeyKindProgH_splitCert S b).fix_le, (prfMkSend1KeyKindProgH_splitCert S b).split_le⟩

theorem m5MkRecvSplitOK (S : Setup) (b : QueryBudget) :
    ArmSplit1OK (prfMkRecv1KeyKindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) (m5MkRecvSplitNums S b) :=
  ⟨(prfMkRecv1KeyKindProgH_splitCert S b).fix_le, (prfMkRecv1KeyKindProgH_splitCert S b).split_le⟩

/-! ## §3. Canonical Reductions, Native `RedCode`s, & Total `OracleRAMTransducer`s -/

@[expose] def canonM5CkSendR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 (prfCkSend1KeyKindProgH S b)))

@[expose] def canonM5CkRecvR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 (prfCkRecv1KeyKindProgH S b)))

@[expose] def canonM5MkSendR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonPrfMkR tightWidths (prfMkSend1KeyKindProgH S b))

@[expose] def canonM5MkRecvR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonPrfMkR tightWidths (prfMkRecv1KeyKindProgH S b))

@[expose] def m5PrfKs (b : QueryBudget) (n : ℕ) (s : ArmSplitNums) : List ℕ :=
  pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000 s

@[expose] def m5CkSendNatRC (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) : RedCode :=
  let nIO := authNIO n
  let mOn := authKindCounts b 0
  let FB := wordsFor w nIO + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
    (canonM5CkSendR S b w (by omega))
    FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (1000000000 + 500000000 * (mOn * (mOn + 1)))
    (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

@[expose] def m5CkRecvNatRC (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) : RedCode :=
  let nIO := authNIO n
  let mOn := authKindCounts b 0
  let FB := wordsFor w nIO + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
    (canonM5CkRecvR S b w (by omega))
    FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (1000000000 + 500000000 * (mOn * (mOn + 1)))
    (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

@[expose] def m5MkSendNatRC (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) : RedCode :=
  let nIO := authNIO n
  let mOn := authKindCounts b 0
  let FB := wordsFor w nIO + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
    (canonM5MkSendR S b w (by omega))
    FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (1000000000 + 500000000 * (mOn * (mOn + 1)))
    (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    unitLay (layW_unit w) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

@[expose] def m5MkRecvNatRC (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) : RedCode :=
  let nIO := authNIO n
  let mOn := authKindCounts b 0
  let FB := wordsFor w nIO + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
    (canonM5MkRecvR S b w (by omega))
    FB HB 1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1))
    (1000000000 + 500000000 * (mOn * (mOn + 1)))
    (70 * (nIO + 1) + 30000) 10000 (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    unitLay (layW_unit w) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

@[expose] def m5CkSendRedOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonM5CkSendR S b w (by omega)) (m5CkSendNatRC S b hw n))
    (m5PrfKs b n (m5CkSendSplitNums S b))

@[expose] def m5CkRecvRedOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonM5CkRecvR S b w (by omega)) (m5CkRecvNatRC S b hw n))
    (m5PrfKs b n (m5CkRecvSplitNums S b))

@[expose] def m5MkSendRedOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
      (canonM5MkSendR S b w (by omega)) (m5MkSendNatRC S b hw n))
    (m5PrfKs b n (m5MkSendSplitNums S b))

@[expose] def m5MkRecvRedOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
      (canonM5MkRecvR S b w (by omega)) (m5MkRecvNatRC S b hw n))
    (m5PrfKs b n (m5MkRecvSplitNums S b))

@[expose] def m5CkSendRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if hw : 64 ≤ w then m5CkSendRedOf S b hw n else m5CkSendRedOf S b (by decide : 64 ≤ 64) n

@[expose] def m5CkRecvRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if hw : 64 ≤ w then m5CkRecvRedOf S b hw n else m5CkRecvRedOf S b (by decide : 64 ≤ 64) n

@[expose] def m5MkSendRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if hw : 64 ≤ w then m5MkSendRedOf S b hw n else m5MkSendRedOf S b (by decide : 64 ≤ 64) n

@[expose] def m5MkRecvRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if hw : 64 ≤ w then m5MkRecvRedOf S b hw n else m5MkRecvRedOf S b (by decide : 64 ≤ 64) n

theorem m5CkSendRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    m5CkSendRed S b w n = m5CkSendRedOf S b hw n := by unfold m5CkSendRed; simp [hw]

theorem m5CkRecvRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    m5CkRecvRed S b w n = m5CkRecvRedOf S b hw n := by unfold m5CkRecvRed; simp [hw]

theorem m5MkSendRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    m5MkSendRed S b w n = m5MkSendRedOf S b hw n := by unfold m5MkSendRed; simp [hw]

theorem m5MkRecvRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    m5MkRecvRed S b w n = m5MkRecvRedOf S b hw n := by unfold m5MkRecvRed; simp [hw]

/-! ## §4. `RawStats1 (2 ^ 22)` & `TightCert1 (2 ^ 30)` for All 4 Arms -/

theorem m5CkSend_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RawStats1 (2 ^ 22) 42781 3392551 49526 225000000 995 998 0
      (m5CkSendRedOf S b hs.1.1 n) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := clampIn1 (prfCkSend1KeyKindProgH S b)
  exact generic_auth_raw1 (I := pqAuthPrimIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthPrimCapG authAnsCap) (auPTagCapG_le (by decide))
    (pqAuthPrimQuerySer hw0) (noQHM_pqAuthPrimQuerySer hw0) P0 (canonAuthPrimR tightWidths P0)
    (canonAuthPrimC_stats tightWidths P0.init) (canonAuthPrimC_stats tightWidths P0.handle)
    (canonAuthPrimC_stats tightWidths P0.finish) (m5CkSendNatRC S b hs.1.1 n)
    (m5PrfKs b n (m5CkSendSplitNums S b))
    (authPhaseB_clampPhase1 (ckSendH_init_pb S b)) (ckSendH_handle_pb S b) (ckSendH_finish_pb S b)
    (compNB_clampPhase1 (ckSendH_init_nb S b)) (ckSendH_handle_nb S b) (ckSendH_finish_nb S b)
    (by dsimp only [P0]; have h0 := size_clampIn1_le (prfCkSend1KeyKindProgH S b)
        have h1 := prfCkSend1KeyKindProgH_size_le S b; dsimp only [clampExprSize] at h0; omega)
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide)
        (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl (by decide)
        (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide)
        boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

theorem m5CkRecv_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RawStats1 (2 ^ 22) 42781 3813171 14026 241000000 1020 1023 0
      (m5CkRecvRedOf S b hs.1.1 n) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := clampIn1 (prfCkRecv1KeyKindProgH S b)
  exact generic_auth_raw1 (I := pqAuthPrimIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthPrimCapG authAnsCap) (auPTagCapG_le (by decide))
    (pqAuthPrimQuerySer hw0) (noQHM_pqAuthPrimQuerySer hw0) P0 (canonAuthPrimR tightWidths P0)
    (canonAuthPrimC_stats tightWidths P0.init) (canonAuthPrimC_stats tightWidths P0.handle)
    (canonAuthPrimC_stats tightWidths P0.finish) (m5CkRecvNatRC S b hs.1.1 n)
    (m5PrfKs b n (m5CkRecvSplitNums S b))
    (authPhaseB_clampPhase1 (ckRecvH_init_pb S b)) (ckRecvH_handle_pb S b) (ckRecvH_finish_pb S b)
    (compNB_clampPhase1 (ckRecvH_init_nb S b)) (ckRecvH_handle_nb S b) (ckRecvH_finish_nb S b)
    (by dsimp only [P0]; have h0 := size_clampIn1_le (prfCkRecv1KeyKindProgH S b)
        have h1 := prfCkRecv1KeyKindProgH_size_le S b; dsimp only [clampExprSize] at h0; omega)
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide)
        (pbPairLay 32 32) (layW_pbPair (by have := hs.1.1; omega) 32 32) rfl (by decide)
        (by rw [pbPairLay_phaseDesLen]; decide) (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide)
        boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

theorem m5MkSend_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RawStats1 (2 ^ 22) 45781 3914551 52151 247000000 1075 1078 0
      (m5MkSendRedOf S b hs.1.1 n) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw6 : 6 ≤ w := by have := hs.1.1; omega
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := prfMkSend1KeyKindProgH S b
  exact generic_auth_raw1 (I := pqPrfMkIface) hs (pqBaseSampFn w hw0) rfl
    (auPrfMkCapG authAnsCap) (auPrfMkCapG_le (by decide))
    (pqPrfMkQuerySer hw6) (noQHM_pqPrfMkQuerySer hw6) P0 (canonPrfMkR tightWidths P0)
    (canonPrfMkC_stats tightWidths P0.init) (canonPrfMkC_stats tightWidths P0.handle)
    (canonPrfMkC_stats tightWidths P0.finish) (m5MkSendNatRC S b hs.1.1 n)
    (m5PrfKs b n (m5MkSendSplitNums S b))
    (mkSendH_init_pb S b) (mkSendH_handle_pb S b) (mkSendH_finish_pb S b)
    (mkSendH_init_nb S b) (mkSendH_handle_nb S b) (mkSendH_finish_nb S b)
    (le_trans (prfMkSend1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide)
        unitLay (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide)
        (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide)
        boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

theorem m5MkRecv_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RawStats1 (2 ^ 22) 45781 3988171 14026 248500000 1020 1023 0
      (m5MkRecvRedOf S b hs.1.1 n) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw6 : 6 ≤ w := by have := hs.1.1; omega
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := prfMkRecv1KeyKindProgH S b
  exact generic_auth_raw1 (I := pqPrfMkIface) hs (pqBaseSampFn w hw0) rfl
    (auPrfMkCapG authAnsCap) (auPrfMkCapG_le (by decide))
    (pqPrfMkQuerySer hw6) (noQHM_pqPrfMkQuerySer hw6) P0 (canonPrfMkR tightWidths P0)
    (canonPrfMkC_stats tightWidths P0.init) (canonPrfMkC_stats tightWidths P0.handle)
    (canonPrfMkC_stats tightWidths P0.finish) (m5MkRecvNatRC S b hs.1.1 n)
    (m5PrfKs b n (m5MkRecvSplitNums S b))
    (mkRecvH_init_pb S b) (mkRecvH_handle_pb S b) (mkRecvH_finish_pb S b)
    (mkRecvH_init_nb S b) (mkRecvH_handle_nb S b) (mkRecvH_finish_nb S b)
    (le_trans (prfMkRecv1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide)
        unitLay (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide)
        (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide)
        boolLay (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

theorem m5CkSend_tight {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    TightCert1 (2 ^ 30) (m5CkSendRed S b w n) := by
  rw [m5CkSendRed_of_ge64 S b hs.1.1 n]
  exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
    (m5CkSend_rawStats hs) natFieldBits_two_pow_22_le

theorem m5CkRecv_tight {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    TightCert1 (2 ^ 30) (m5CkRecvRed S b w n) := by
  rw [m5CkRecvRed_of_ge64 S b hs.1.1 n]
  exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
    (m5CkRecv_rawStats hs) natFieldBits_two_pow_22_le

theorem m5MkSend_tight {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    TightCert1 (2 ^ 30) (m5MkSendRed S b w n) := by
  rw [m5MkSendRed_of_ge64 S b hs.1.1 n]
  exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
    (m5MkSend_rawStats hs) natFieldBits_two_pow_22_le

theorem m5MkRecv_tight {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    TightCert1 (2 ^ 30) (m5MkRecvRed S b w n) := by
  rw [m5MkRecvRed_of_ge64 S b hs.1.1 n]
  exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
    (m5MkRecv_rawStats hs) natFieldBits_two_pow_22_le

/-! ## §5. `RedGenOK1HT` (`pqAuthEMF w`, `Bm = 35`) for All 4 Arms -/

theorem canonM5CkSend_redGenOK1HT (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by have := hs.1.1; omega)))
      35 w RAMMacros.none sEnc
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.nativeAnsAG
        (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by have := hs.1.1; omega)))
        (auAuthPrimCapG authAnsCap))
      (pqAuthEMF w) (pqECNatAuthPrimG w (by have := hs.1.1; omega) authAnsCap)
      (canonM5CkSendR S b w (by have := hs.1.1; omega)) :=
  canonAuthPrim_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hs.1.1 hs.1.2 (by decide)
    (fits_of_le_two_pow_24 hs.1.1 (by unfold authAnsCap; decide)).1
    (clampIn1 (prfCkSend1KeyKindProgH S b))
    (by rw [redOpsB_pqAuthMFOpB_clampIn1]
        exact ckSendH_pqAuthMFOpB S b)

theorem canonM5CkRecv_redGenOK1HT (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).pairCodec
    RedGenOK1HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by have := hs.1.1; omega)))
      35 w RAMMacros.none sEnc
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.nativeAnsAG
        (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by have := hs.1.1; omega)))
        (auAuthPrimCapG authAnsCap))
      (pqAuthEMF w) (pqECNatAuthPrimG w (by have := hs.1.1; omega) authAnsCap)
      (canonM5CkRecvR S b w (by have := hs.1.1; omega)) :=
  canonAuthPrim_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hs.1.1 hs.1.2 (by decide)
    (fits_of_le_two_pow_24 hs.1.1 (by unfold authAnsCap; decide)).1
    (clampIn1 (prfCkRecv1KeyKindProgH S b))
    (by rw [redOpsB_pqAuthMFOpB_clampIn1]
        exact ckRecvH_pqAuthMFOpB S b)

theorem canonM5MkSend_redGenOK1HT (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    letI := ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).domCodec
    letI := ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfMkIface (pqBaseSampFn w (by have := hs.1.1; omega)))
      35 w RAMMacros.none sEnc
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.nativeAnsAG
        (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w (by have := hs.1.1; omega)))
        (auPrfMkCapG authAnsCap))
      (pqAuthEMF w) (pqECNatPrfMkG w (by have := hs.1.1; omega) authAnsCap)
      (canonM5MkSendR S b w (by have := hs.1.1; omega)) :=
  canonPrfMk_pqAuthEMFG_redGenOK1HT tightWidths (by decide) w authAnsCap hs.1.1 hs.1.2 (by decide)
    (fits_of_le_two_pow_24 hs.1.1 (by unfold authAnsCap; decide)).1
    (prfMkSend1KeyKindProgH S b) (mkSendH_pqAuthMFOpB S b)

theorem canonM5MkRecv_redGenOK1HT (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    letI := ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).domCodec
    letI := ((pqPrfMkWireSecW tightWidths).reSamp (pqBaseSampFn w (by have := hs.1.1; omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfMkIface (pqBaseSampFn w (by have := hs.1.1; omega)))
      35 w RAMMacros.none sEnc
      (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.nativeAnsAG
        (ansBridgeReSamp pqPrfMkAnsBridge (pqBaseSampFn w (by have := hs.1.1; omega)))
        (auPrfMkCapG authAnsCap))
      (pqAuthEMF w) (pqECNatPrfMkG w (by have := hs.1.1; omega) authAnsCap)
      (canonM5MkRecvR S b w (by have := hs.1.1; omega)) :=
  canonPrfMk_pqAuthEMFG_redGenOK1HT tightWidths (by decide) w authAnsCap hs.1.1 hs.1.2 (by decide)
    (fits_of_le_two_pow_24 hs.1.1 (by unfold authAnsCap; decide)).1
    (prfMkRecv1KeyKindProgH S b) (mkRecvH_pqAuthMFOpB S b)

/-! ## §6. Static Fuel Obligations (`tStep_le`, `total_le`, `RAMKindBudget`) for All 4 Arms -/

theorem m5CkSend_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    let R := m5CkSendRedOf S b hs.1.1 n
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have hT := ckSendH_inRange S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le (prfCkSend1KeyKindProgH S b).init
  have hct : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampTypeCost
      (.prod (PB 32) (PB 32)) ≤ 10000 := by decide
  have hSp := m5CkSendSplitOK S b
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonM5CkSendR S b w (by have := hs.1.1; omega)) (K := 310) (mult := 10850)
    (cClamp := 10004) (cHdlMult := 1) le_rfl (by decide) le_rfl (by decide)
    (by dsimp only [canonM5CkSendR, reSampR]; rw [cost_reSampC]
        have hi := canonAuPrimC_cost_le _ hTc.init
        dsimp only [canonAuthPrimR, mapQueryRed, canonAuthPrimC, clampIn1] at hi ⊢; omega)
    (by dsimp only [canonM5CkSendR, reSampR]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.handle)
    (by dsimp only [canonM5CkSendR, reSampR]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using prfCkSend1KeyKindProgH_handleCost_le_RAM S b)
    (prfCkSend1KeyKindProgH_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [m5CkSendRedOf, m5CkSendNatRC, m5PrfKs]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    (m5CkSendSplitNums S b) hHdl hTot hFix hSp.split_le

theorem m5CkRecv_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    let R := m5CkRecvRedOf S b hs.1.1 n
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have hT := ckRecvH_inRange S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hi0 := cost_clampPhase1_le (prfCkRecv1KeyKindProgH S b).init
  have hct : Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampTypeCost
      (.prod (PB 32) (PB 32)) ≤ 10000 := by decide
  have hSp := m5CkRecvSplitOK S b
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonM5CkRecvR S b w (by have := hs.1.1; omega)) (K := 310) (mult := 10850)
    (cClamp := 10004) (cHdlMult := 1) le_rfl (by decide) le_rfl (by decide)
    (by dsimp only [canonM5CkRecvR, reSampR]; rw [cost_reSampC]
        have hi := canonAuPrimC_cost_le _ hTc.init
        dsimp only [canonAuthPrimR, mapQueryRed, canonAuthPrimC, clampIn1] at hi ⊢; omega)
    (by dsimp only [canonM5CkRecvR, reSampR]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.handle)
    (by dsimp only [canonM5CkRecvR, reSampR]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using prfCkRecv1KeyKindProgH_handleCost_le_RAM S b)
    (prfCkRecv1KeyKindProgH_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [m5CkRecvRedOf, m5CkRecvNatRC, m5PrfKs]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    (m5CkRecvSplitNums S b) hHdl hTot hFix hSp.split_le

theorem m5MkSend_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    let R := m5MkSendRedOf S b hs.1.1 n
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have h1 := mkSendH_inRange S b
  have h2 := mkSendH_max32768 S b
  have hSp := m5MkSendSplitOK S b
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonM5MkSendR S b w (by have := hs.1.1; omega)) (K := 310) (mult := 10850)
    (cClamp := 0) (cHdlMult := 1) le_rfl (by decide) le_rfl (by decide)
    (by dsimp only [canonM5MkSendR, reSampR]; rw [cost_reSampC, Nat.add_zero]
        exact canonM5MkC_cost_le _ h1.init h2.init)
    (by dsimp only [canonM5MkSendR, reSampR]; rw [cost_reSampC]
        exact canonM5MkC_cost_le _ h1.handle h2.handle)
    (by dsimp only [canonM5MkSendR, reSampR]; rw [cost_reSampC]
        exact canonM5MkC_cost_le _ h1.finish h2.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using prfMkSend1KeyKindProgH_handleCost_le_RAM S b)
    (prfMkSend1KeyKindProgH_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [m5MkSendRedOf, m5MkSendNatRC, m5PrfKs]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    (m5MkSendSplitNums S b) hHdl hTot hFix hSp.split_le

theorem m5MkRecv_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    let R := m5MkRecvRedOf S b hs.1.1 n
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  obtain ⟨hc0, hc1⟩ := authKindCounts_le_q_total b
  have h1 := mkRecvH_inRange S b
  have h2 := mkRecvH_max32768 S b
  have hSp := m5MkRecvSplitOK S b
  have ⟨hHdl, hTot, hFix⟩ := arm1_cost_triples (S := S) (b := b)
    (canonM5MkRecvR S b w (by have := hs.1.1; omega)) (K := 310) (mult := 10850)
    (cClamp := 0) (cHdlMult := 1) le_rfl (by decide) le_rfl (by decide)
    (by dsimp only [canonM5MkRecvR, reSampR]; rw [cost_reSampC, Nat.add_zero]
        exact canonM5MkC_cost_le _ h1.init h2.init)
    (by dsimp only [canonM5MkRecvR, reSampR]; rw [cost_reSampC]
        exact canonM5MkC_cost_le _ h1.handle h2.handle)
    (by dsimp only [canonM5MkRecvR, reSampR]; rw [cost_reSampC]
        exact canonM5MkC_cost_le _ h1.finish h2.finish)
    (totalCost1_sum_le _ b.q_total) (by simpa using prfMkRecv1KeyKindProgH_handleCost_le_RAM S b)
    (prfMkRecv1KeyKindProgH_totalCost_le_RAM S b) hSp.fix_le
  dsimp only [m5MkRecvRedOf, m5MkRecvNatRC, m5PrfKs]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    (m5MkRecvSplitNums S b) hHdl hTot hFix hSp.split_le

/-! ## §7. Per-Kind `35 * costAtS` Bounds & Executed-Query Phase Bounds -/

theorem canonM5CkSend_handle_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5CkSendR S b w hw).σ.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    35 * costAtS (canonM5CkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      10850 * (m5CkSendSplitNums S b).cOn := by
  dsimp only [canonM5CkSendR, reSampR, canonAuthPrimR, mapQueryRed, clampIn1]
  rw [costAtS_reSampC]
  have h1 := canonM5PrimC_costAtS_le (prfCkSend1KeyKindProgH S b).handle (ckSendH_inRange S b).handle
    (.cons st (.cons ((authCodec S).qenc q) .nil))
  have h2 := (prfCkSend1KeyKindProgH_splitCert S b).on_le st q hk
  dsimp only [m5CkSendSplitNums, canonAuthPrimC] at h1 ⊢; omega

theorem canonM5CkSend_handle_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5CkSendR S b w hw).σ.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    35 * costAtS (canonM5CkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      10850 * (m5CkSendSplitNums S b).cOff := by
  dsimp only [canonM5CkSendR, reSampR, canonAuthPrimR, mapQueryRed, clampIn1]
  rw [costAtS_reSampC]
  have h1 := canonM5PrimC_costAtS_le (prfCkSend1KeyKindProgH S b).handle (ckSendH_inRange S b).handle
    (.cons st (.cons ((authCodec S).qenc q) .nil))
  have h2 := (prfCkSend1KeyKindProgH_splitCert S b).off_le st q hk
  dsimp only [m5CkSendSplitNums, canonAuthPrimC] at h1 ⊢; omega

theorem canonM5CkRecv_handle_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5CkRecvR S b w hw).σ.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    35 * costAtS (canonM5CkRecvR S b w hw).handle (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      10850 * (m5CkRecvSplitNums S b).cOn := by
  dsimp only [canonM5CkRecvR, reSampR, canonAuthPrimR, mapQueryRed, clampIn1]
  rw [costAtS_reSampC]
  have h1 := canonM5PrimC_costAtS_le (prfCkRecv1KeyKindProgH S b).handle (ckRecvH_inRange S b).handle
    (.cons st (.cons ((authCodec S).qenc q) .nil))
  have h2 := (prfCkRecv1KeyKindProgH_splitCert S b).on_le st q hk
  dsimp only [m5CkRecvSplitNums, canonAuthPrimC] at h1 ⊢; omega

theorem canonM5CkRecv_handle_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5CkRecvR S b w hw).σ.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    35 * costAtS (canonM5CkRecvR S b w hw).handle (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      10850 * (m5CkRecvSplitNums S b).cOff := by
  dsimp only [canonM5CkRecvR, reSampR, canonAuthPrimR, mapQueryRed, clampIn1]
  rw [costAtS_reSampC]
  have h1 := canonM5PrimC_costAtS_le (prfCkRecv1KeyKindProgH S b).handle (ckRecvH_inRange S b).handle
    (.cons st (.cons ((authCodec S).qenc q) .nil))
  have h2 := (prfCkRecv1KeyKindProgH_splitCert S b).off_le st q hk
  dsimp only [m5CkRecvSplitNums, canonAuthPrimC] at h1 ⊢; omega

theorem canonM5MkSend_handle_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5MkSendR S b w hw).σ.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    35 * costAtS (canonM5MkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      10850 * (m5MkSendSplitNums S b).cOn := by
  dsimp only [canonM5MkSendR, reSampR, canonPrfMkR, mapQueryRed]
  rw [costAtS_reSampC]
  have h1 := canonM5MkC_costAtS_le (prfMkSend1KeyKindProgH S b).handle
    (mkSendH_inRange S b).handle (mkSendH_max32768 S b).handle
    (.cons st (.cons ((authCodec S).qenc q) .nil))
  have h2 := (prfMkSend1KeyKindProgH_splitCert S b).on_le st q hk
  dsimp only [m5MkSendSplitNums, canonPrfMkC] at h1 ⊢; omega

theorem canonM5MkSend_handle_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5MkSendR S b w hw).σ.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    35 * costAtS (canonM5MkSendR S b w hw).handle (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      10850 * (m5MkSendSplitNums S b).cOff := by
  dsimp only [canonM5MkSendR, reSampR, canonPrfMkR, mapQueryRed]
  rw [costAtS_reSampC]
  have h1 := canonM5MkC_costAtS_le (prfMkSend1KeyKindProgH S b).handle
    (mkSendH_inRange S b).handle (mkSendH_max32768 S b).handle
    (.cons st (.cons ((authCodec S).qenc q) .nil))
  have h2 := (prfMkSend1KeyKindProgH_splitCert S b).off_le st q hk
  dsimp only [m5MkSendSplitNums, canonPrfMkC] at h1 ⊢; omega

theorem canonM5MkRecv_handle_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5MkRecvR S b w hw).σ.denote) (q : AuthQuery S) (hk : authQueryKind q = 0) :
    35 * costAtS (canonM5MkRecvR S b w hw).handle (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      10850 * (m5MkRecvSplitNums S b).cOn := by
  dsimp only [canonM5MkRecvR, reSampR, canonPrfMkR, mapQueryRed]
  rw [costAtS_reSampC]
  have h1 := canonM5MkC_costAtS_le (prfMkRecv1KeyKindProgH S b).handle
    (mkRecvH_inRange S b).handle (mkRecvH_max32768 S b).handle
    (.cons st (.cons ((authCodec S).qenc q) .nil))
  have h2 := (prfMkRecv1KeyKindProgH_splitCert S b).on_le st q hk
  dsimp only [m5MkRecvSplitNums, canonPrfMkC] at h1 ⊢; omega

theorem canonM5MkRecv_handle_costAtS_off_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
    (st : (canonM5MkRecvR S b w hw).σ.denote) (q : AuthQuery S) (hk : authQueryKind q = 1) :
    35 * costAtS (canonM5MkRecvR S b w hw).handle (.cons st (.cons ((authCodec S).qenc q) .nil)) ≤
      10850 * (m5MkRecvSplitNums S b).cOff := by
  dsimp only [canonM5MkRecvR, reSampR, canonPrfMkR, mapQueryRed]
  rw [costAtS_reSampC]
  have h1 := canonM5MkC_costAtS_le (prfMkRecv1KeyKindProgH S b).handle
    (mkRecvH_inRange S b).handle (mkRecvH_max32768 S b).handle
    (.cons st (.cons ((authCodec S).qenc q) .nil))
  have h2 := (prfMkRecv1KeyKindProgH_splitCert S b).off_le st q hk
  dsimp only [m5MkRecvSplitNums, canonPrfMkC] at h1 ⊢; omega

private theorem canonPrimReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    (reSampC (pqBaseSampFn w hw : SampFn pqAuthPrimIface) (canonAuthPrimC tightWidths cm)).queries
        (fun _ => 1) (fun _ => 0) = cm.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw) (fun _ => 1) (fun _ => 0)
    (canonAuthPrimC tightWidths cm)).trans
    (canonAuthPrimC_queries tightWidths (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl) cm)

private theorem canonMkReSamp_queries_unit (w : ℕ) (hw : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps pqPrfMkIface Γ t) :
    (reSampC (pqBaseSampFn w hw : SampFn pqPrfMkIface) (canonPrfMkC tightWidths cm)).queries
        (fun _ => 1) (fun _ => 0) = cm.queries (fun _ => 1) (fun _ => 0) :=
  (queries_reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw) (fun _ => 1) (fun _ => 0)
    (canonPrfMkC tightWidths cm)).trans
    (canonPrfMkC_queries tightWidths (wt := fun _ => 1) (ws := fun _ => 0) (fun _ => rfl)
      (fun _ => rfl) cm)

private theorem queries_le_add {S_sig : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S_sig}
    {ι : Type} {T : OracleSpec ι} {I : Iface S_sig T} (w1 w2 : I.Tag → ℕ)
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (c : Comp O I Γ t) :
    c.queries (fun g => w1 g + w2 g) (fun _ => 0) ≤
      c.queries w1 (fun _ => 0) + c.queries w2 (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries]
  | query _ _ => simp [Comp.queries]
  | bind _ _ ih1 ih2 => simp only [Comp.queries]; omega
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [Comp.queries]; omega
  | iter k _ _ ih | findM k _ _ ih | anyM k _ _ ih | mapM k _ _ ih
  | consumeFirstM k _ _ _ ih | foldM k _ _ _ ih =>
      simp only [Comp.queries]
      calc k * _ ≤ k * (_ + _) := Nat.mul_le_mul_left k ih
        _ = _ := Nat.mul_add k _ _

private abbrev mkChalOnlyW : pqPrfMkIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private abbrev mkLegChalOnlyW : _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem queries_unit_le_prim_add_chal {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    c.queries (fun _ => 1) (fun _ => 0) ≤
      c.queries authChalIfacePrimQueryWeight samplerZeroQueryWeight +
      c.queries mkChalOnlyW (fun _ => 0) := by
  have hW : (fun _ : pqPrfMkIface.Tag => (1 : ℕ)) =
      (fun g => authChalIfacePrimQueryWeight g + mkChalOnlyW g) := by
    funext g; rcases g with _ | _ <;> rfl
  rw [hW]
  exact queries_le_add authChalIfacePrimQueryWeight mkChalOnlyW c

private theorem liftPrimComp_queries_mkChalOnly {Γ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    {t : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp
      (C := _root_.SignalPqxdh.LegacyCosted.msgKeyPrfOracle) c).queries
      mkLegChalOnlyW (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ | query _ _ =>
      simp [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, Comp.queries, mkLegChalOnlyW]
  | bind _ _ ih1 ih2 =>
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, Comp.queries]; omega
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, Comp.queries]; omega
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp, Comp.queries]; rw [ih]; omega

private theorem mapComp_tlPrfMk_queries_chalOnly {Γ : List _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    {t : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface Γ t) :
    (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp tlPrfMk c).queries mkChalOnlyW (fun _ => 0) ≤
      c.queries mkLegChalOnlyW (fun _ => 0) :=
  mapComp_queries_le tlPrfMk mkLegChalOnlyW (fun _ => 0) mkChalOnlyW
    (fun g => by
      rcases g with t0 | s
      · cases t0 <;> intro _ <;>
          simp [tlPrfMk, Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
            Comp.queries, mkChalOnlyW, mkLegChalOnlyW]
      · intro _; simp [tlPrfMk, Comp.queries, mkChalOnlyW, mkLegChalOnlyW]) c

private theorem liftM5Comp1_tlPrfMk_queries_chalOnly {a r : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r)
    (e : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a)) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1
      tlPrfMk c e).queries mkChalOnlyW (fun _ => 0) ≤ c.queries mkLegChalOnlyW (fun _ => 0) := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5Comp1
  simp only [Comp.queries, Nat.zero_add]; erw [compRename_queries]
  exact mapComp_tlPrfMk_queries_chalOnly c

private theorem liftM5PrimChal1_tlPrfMk_queries_chalOnly {a r : _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.PT}
    {Γ : List (Ty pqAtomicSig)}
    (c : Comp _root_.SignalPqxdh.LegacyCosted.pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [a] r)
    (e : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy a)) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase.liftM5PrimChal1
      tlPrfMk c e).queries mkChalOnlyW (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero ((liftM5Comp1_tlPrfMk_queries_chalOnly _ e).trans_eq (liftPrimComp_queries_mkChalOnly c))

private theorem syncMkSendShadowRespC_queries_zero (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsE : Expr pqAtomicOps Γ (.prod
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRespAtomicTy
      (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendStTy)))
    (roBothE : Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.syncMkSendShadowRespC
      cap rsE roBothE).queries mkChalOnlyW (fun _ => 0) = 0 := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.syncMkSendShadowRespC
  simp only [Comp.queries,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBaseRo.syncRoBothC_queries_zero]

private theorem slotSyncMetaC_queries_zero {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (w : I.Tag → ℕ) (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (rsmE : Expr pqAtomicOps Γ (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.m5SlotResLegTy))
    (roBothE : Expr pqAtomicOps Γ
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotSyncMetaC
      (I := I) cap rsmE roBothE).queries w (fun _ => 0) = 0 := by
  unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotSyncMetaC
  simp only [Comp.queries,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost.syncM5ShadowRespC_queries_zero]

theorem canonM5CkSend_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5CkSendR S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonPrimReSamp_queries_unit w hw (clampIn1 (prfCkSend1KeyKindProgH S b)).init).trans ?_
  rw [queries_clampPhase1]; exact (ckSendKindInitCH_bounds S b).2.1

theorem canonM5CkRecv_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5CkRecvR S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonPrimReSamp_queries_unit w hw (clampIn1 (prfCkRecv1KeyKindProgH S b)).init).trans ?_
  rw [queries_clampPhase1]; exact prfCkRecvKindInitCH_queries_prim_eq S b

theorem canonM5MkSend_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5MkSendR S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonMkReSamp_queries_unit w hw (prfMkSend1KeyKindProgH S b).init).trans ?_
  have hSp := queries_unit_le_prim_add_chal (mkSendKindInitCH S b)
  have h1 := (mkSendKindInitCH_bounds S b).2.1
  have h2 : (mkSendKindInitCH S b).queries mkChalOnlyW (fun _ => 0) = 0 := by
    unfold mkSendKindInitCH; rw [shadowInitC_queries]
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendKindInitC
    exact Nat.eq_zero_of_le_zero ((mapComp_tlPrfMk_queries_chalOnly _).trans_eq (by
      simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendInitDslK,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal, Comp.queries]))
  change (mkSendKindInitCH S b).queries (fun _ => 1) (fun _ => 0) = 0
  omega

theorem canonM5MkRecv_init_queries_zero (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5MkRecvR S b w hw).init.queries (fun _ => 1) (fun _ => 0) = 0 := by
  refine (canonMkReSamp_queries_unit w hw (prfMkRecv1KeyKindProgH S b).init).trans ?_
  have hSp := queries_unit_le_prim_add_chal (prfMkRecvKindInitCH S b)
  have h1 := prfMkRecvKindInitCH_queries_prim_eq S b
  have h2 : (prfMkRecvKindInitCH S b).queries mkChalOnlyW (fun _ => 0) = 0 := by
    unfold prfMkRecvKindInitCH; rw [shadowInitC_queries]
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.prfMkRecvKindInitC
    exact Nat.eq_zero_of_le_zero ((mapComp_tlPrfMk_queries_chalOnly _).trans_eq (by
      simp [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.prfMkRecvInitLegC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal, Comp.queries]))
  change (prfMkRecvKindInitCH S b).queries (fun _ => 1) (fun _ => 0) = 0
  omega

theorem canonM5CkSend_finish_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5CkSendR S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  refine (canonPrimReSamp_queries_unit w hw (prfCkSend1KeyKindProgH S b).finish).trans_le ?_
  have hle := queries_unit_le_cost one_le_pqAuthPrimIface_qCost (prfCkSend1KeyKindProgH S b).finish
  have hUnif : (prfCkSend1KeyKindProgH S b).finish.cost ≤ stepCostBudgetRAM S b := by
    have hTot := prfCkSend1KeyKindProgH_totalCost_le_RAM S b
    dsimp only [CostedReduction.totalCost] at hTot; omega
  have hSplit : (prfCkSend1KeyKindProgH S b).finish.cost ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    have hf := (prfCkSend1KeyKindProgH_splitCert S b).fix_le
    have hs := (prfCkSend1KeyKindProgH_splitCert S b).split_le; omega
  exact le_min (hle.trans hUnif) (hle.trans hSplit)

theorem canonM5CkRecv_finish_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5CkRecvR S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  refine (canonPrimReSamp_queries_unit w hw (prfCkRecv1KeyKindProgH S b).finish).trans_le ?_
  have hle := queries_unit_le_cost one_le_pqAuthPrimIface_qCost (prfCkRecv1KeyKindProgH S b).finish
  have hUnif : (prfCkRecv1KeyKindProgH S b).finish.cost ≤ stepCostBudgetRAM S b := by
    have hTot := prfCkRecv1KeyKindProgH_totalCost_le_RAM S b
    dsimp only [CostedReduction.totalCost] at hTot; omega
  have hSplit : (prfCkRecv1KeyKindProgH S b).finish.cost ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    have hf := (prfCkRecv1KeyKindProgH_splitCert S b).fix_le
    have hs := (prfCkRecv1KeyKindProgH_splitCert S b).split_le; omega
  exact le_min (hle.trans hUnif) (hle.trans hSplit)

theorem canonM5MkSend_finish_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5MkSendR S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  refine (canonMkReSamp_queries_unit w hw (prfMkSend1KeyKindProgH S b).finish).trans_le ?_
  have hle := queries_unit_le_cost one_le_pqPrfMkIface_qCost (prfMkSend1KeyKindProgH S b).finish
  have hUnif : (prfMkSend1KeyKindProgH S b).finish.cost ≤ stepCostBudgetRAM S b := by
    have hTot := prfMkSend1KeyKindProgH_totalCost_le_RAM S b
    dsimp only [CostedReduction.totalCost] at hTot; omega
  have hSplit : (prfMkSend1KeyKindProgH S b).finish.cost ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    have hf := (prfMkSend1KeyKindProgH_splitCert S b).fix_le
    have hs := (prfMkSend1KeyKindProgH_splitCert S b).split_le; omega
  exact le_min (hle.trans hUnif) (hle.trans hSplit)

theorem canonM5MkRecv_finish_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5MkRecvR S b w hw).finish.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQFix S b (b.q_ro + b.q_roRoot) := by
  refine (canonMkReSamp_queries_unit w hw (prfMkRecv1KeyKindProgH S b).finish).trans_le ?_
  have hle := queries_unit_le_cost one_le_pqPrfMkIface_qCost (prfMkRecv1KeyKindProgH S b).finish
  have hUnif : (prfMkRecv1KeyKindProgH S b).finish.cost ≤ stepCostBudgetRAM S b := by
    have hTot := prfMkRecv1KeyKindProgH_totalCost_le_RAM S b
    dsimp only [CostedReduction.totalCost] at hTot; omega
  have hSplit : (prfMkRecv1KeyKindProgH S b).finish.cost ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    have hf := (prfMkRecv1KeyKindProgH_splitCert S b).fix_le
    have hs := (prfMkRecv1KeyKindProgH_splitCert S b).split_le; omega
  exact le_min (hle.trans hUnif) (hle.trans hSplit)

private theorem shadowBindC_queries_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : I.Tag → ℕ} {a σR sh t r : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)} {q : ℕ}
    (h1 : pre.queries w (fun _ => 0) ≤ q)
    (h2 : post.queries w (fun _ => 0) = 0) :
    (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH.shadowBindC
      pre post).queries w (fun _ => 0) ≤ q := by
  rw [shadowBindC_queries]; omega

private theorem mkSendKindHandleCH_queries_chalOnly (S : Setup) (F : AuthKindFuels) :
    (mkSendKindHandleCH S F).queries mkChalOnlyW (fun _ => 0) ≤ 1 := by
  unfold mkSendKindHandleCH
  refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ mkChalOnlyW (fun _ => 0) (Q := 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendBaseArmC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendBaseArmC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendBaseArmC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendBaseArmC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega
  · unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.mkSendArm_sendH
    refine shadowBindC_queries_le ?_ (syncMkSendShadowRespC_queries_zero F.K_cap _ _)
    refine (liftM5Comp1_tlPrfMk_queries_chalOnly _ _).trans ?_
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.mkSendLegSendHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.finishPreparedSendMkChalHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.sampleMkSendChalKC
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryDeriveMk,
      Comp.queries, liftPrimComp_queries_mkChalOnly, mkLegChalOnlyW]; omega
  · unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.mkSendArm_sendH
    refine shadowBindC_queries_le ?_ (syncMkSendShadowRespC_queries_zero F.K_cap _ _)
    refine (liftM5Comp1_tlPrfMk_queries_chalOnly _ _).trans ?_
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.mkSendLegSendHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.finishPreparedSendMkChalHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.sampleMkSendChalKC
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryDeriveMk,
      Comp.queries, liftPrimComp_queries_mkChalOnly, mkLegChalOnlyW]; omega
  · unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.mkSendArm_recvH
    refine shadowBindC_queries_le ?_ (syncMkSendShadowRespC_queries_zero F.K_cap _ _)
    refine (liftM5Comp1_tlPrfMk_queries_chalOnly _ _).trans ?_
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.mkSendLegRecvHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalRecvScheduleMkChalKC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalTypeARecvMkChalKC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalTypeAMkChalKC
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryDeriveMk,
      Comp.queries, liftPrimComp_queries_mkChalOnly, mkLegChalOnlyW]; omega
  · unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.mkSendArm_recvH
    refine shadowBindC_queries_le ?_ (syncMkSendShadowRespC_queries_zero F.K_cap _ _)
    refine (liftM5Comp1_tlPrfMk_queries_chalOnly _ _).trans ?_
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH.mkSendLegRecvHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalRecvScheduleMkChalKC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalTypeARecvMkChalKC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.evalTypeAMkChalKC
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryDeriveMk,
      Comp.queries, liftPrimComp_queries_mkChalOnly, mkLegChalOnlyW]; omega
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendArm_roQuery
    simp only [Comp.queries, Nat.add_zero]
    exact (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost.roM5ShadowArmC_queries_zero
      aiPrfMk true F.K_cap _ _ (w := mkChalOnlyW)).trans_le (Nat.zero_le 1)
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendArm_roRootQuery
    simp only [Comp.queries, Nat.add_zero]
    exact (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost.roRootM5ShadowArmC_queries_zero
      aiPrfMk true F.K_cap _ _ (w := mkChalOnlyW)).trans_le (Nat.zero_le 1)
  · erw [shadowArmC_queries]; simp [Comp.queries]
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend.mkSendBaseArmC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega

private theorem prfMkRecvKindHandleCH_queries_chalOnly (S : Setup) (F : AuthKindFuels) :
    (prfMkRecvKindHandleCH S F).queries mkChalOnlyW (fun _ => 0) ≤ 1 := by
  unfold prfMkRecvKindHandleCH
  simp only [Comp.queries, Nat.zero_max]
  refine dispatchAuthQ_queries_le _ _ _ _ _ _ _ _ _ _ _ _ _ mkChalOnlyW (fun _ => 0) (Q := 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotBaseArmChalC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotBaseArmChalC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotBaseArmChalC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotBaseArmChalC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega
  · unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.mkRecvArm_sendH
    refine shadowBindC_queries_le ?_ (slotSyncMetaC_queries_zero mkChalOnlyW F.K_cap _ _)
    exact (liftM5PrimChal1_tlPrfMk_queries_chalOnly _ _).trans_le (Nat.zero_le 1)
  · unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.mkRecvArm_sendH
    refine shadowBindC_queries_le ?_ (slotSyncMetaC_queries_zero mkChalOnlyW F.K_cap _ _)
    exact (liftM5PrimChal1_tlPrfMk_queries_chalOnly _ _).trans_le (Nat.zero_le 1)
  · unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.mkRecvArm_recvH
    refine shadowBindC_queries_le ?_ (slotSyncMetaC_queries_zero mkChalOnlyW F.K_cap _ _)
    refine (liftM5Comp1_tlPrfMk_queries_chalOnly _ _).trans ?_
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotRecvChalClosedHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotRecvChalHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.evalSlotTargetForgedChalKC
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryDeriveMk,
      Comp.queries, liftPrimComp_queries_mkChalOnly, mkLegChalOnlyW]; omega
  · unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.mkRecvArm_recvH
    refine shadowBindC_queries_le ?_ (slotSyncMetaC_queries_zero mkChalOnlyW F.K_cap _ _)
    refine (liftM5Comp1_tlPrfMk_queries_chalOnly _ _).trans ?_
    unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotRecvChalClosedHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH.m5SlotRecvChalHC
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.evalSlotTargetForgedChalKC
    simp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryDeriveMk,
      Comp.queries, liftPrimComp_queries_mkChalOnly, mkLegChalOnlyW]; omega
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotRoArmC
    simp only [Comp.queries, Nat.add_zero]
    exact (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost.roM5ShadowArmC_queries_zero
      aiPrfMk false F.K_cap _ _ (w := mkChalOnlyW)).trans_le (Nat.zero_le 1)
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotRoRootArmC
    simp only [Comp.queries, Nat.add_zero]
    exact (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost.roRootM5ShadowArmC_queries_zero
      aiPrfMk false F.K_cap _ _ (w := mkChalOnlyW)).trans_le (Nat.zero_le 1)
  · erw [shadowArmC_queries]; simp [Comp.queries]
  · erw [shadowArmC_queries]; unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot.slotBaseArmChalC
    simp only [Comp.queries, Nat.add_zero]; erw [liftM5PrimChal1_tlPrfMk_queries_chalOnly]; omega

theorem canonM5CkSend_handle_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5CkSendR S b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
  refine (canonPrimReSamp_queries_unit w hw (prfCkSend1KeyKindProgH S b).handle).trans_le ?_
  have hQ := (ckSendKindHandleCH_bounds S (AuthKindFuels.ofBudget S b)).2.1
  have hKon : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  change (ckSendKindHandleCH S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
  rw [hKon] at hQ; omega

theorem canonM5CkRecv_handle_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5CkRecvR S b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
  refine (canonPrimReSamp_queries_unit w hw (prfCkRecv1KeyKindProgH S b).handle).trans_le ?_
  have hQ := (prfCkRecvKindHandleCH_bounds S (AuthKindFuels.ofBudget S b)).2.1
  have hKon : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  change (prfCkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)).queries
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight ≤ _
  rw [hKon] at hQ; omega

theorem canonM5MkSend_handle_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5MkSendR S b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
  refine (canonMkReSamp_queries_unit w hw (prfMkSend1KeyKindProgH S b).handle).trans_le ?_
  have hSplit := queries_unit_le_prim_add_chal (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b))
  have hQ1 := (mkSendKindHandleCH_bounds S (AuthKindFuels.ofBudget S b)).2.1
  have hQ2 := mkSendKindHandleCH_queries_chalOnly S (AuthKindFuels.ofBudget S b)
  have hKon : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  change (mkSendKindHandleCH S (AuthKindFuels.ofBudget S b)).queries (fun _ => 1) (fun _ => 0) ≤ _
  rw [hKon] at hQ1; omega

theorem canonM5MkRecv_handle_queries_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :
    (canonM5MkRecvR S b w hw).handle.queries (fun _ => 1) (fun _ => 0) ≤
      pqCanonQKind S b (b.q_ro + b.q_roRoot) 0 := by
  refine (canonMkReSamp_queries_unit w hw (prfMkRecv1KeyKindProgH S b).handle).trans_le ?_
  have hSplit := queries_unit_le_prim_add_chal (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b))
  have hQ1 := (prfMkRecvKindHandleCH_bounds S (AuthKindFuels.ofBudget S b)).2.1
  have hQ2 := prfMkRecvKindHandleCH_queries_chalOnly S (AuthKindFuels.ofBudget S b)
  have hKon : (AuthKindFuels.ofBudget S b).K_on = min b.q_on b.q_total := AuthKindFuels.K_on_eq_M_on S b
  dsimp only [pqCanonQKind, Matrix.cons_val_zero]
  change (prfMkRecvKindHandleCH S (AuthKindFuels.ofBudget S b)).queries (fun _ => 1) (fun _ => 0) ≤ _
  rw [hKon] at hQ1; omega

end Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs
