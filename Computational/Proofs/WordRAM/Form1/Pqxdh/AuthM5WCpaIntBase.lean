/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightLink -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFTightReloc -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats
import Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats
import Computational.Proofs.WordRAM.Compile.PqMFTightAuth
import Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec
import Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM
import Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline

/-!
# Canonical Audit-M5 Word-RAM Transducers, Split Costs, RawStats, `TightCert`, `RedGenOKHT`, & Fuels for `Auth.cpa` & `Auth.int` (`AuthM5WCpaIntBase`)

Untrusted, proofs only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides the complete static Word-RAM compiler infrastructure for both Audit-M5 AEAD arms:
1. Canonicalized resampled reductions `canonAuIntM5R` and `canonAuCpaM5R2`;
2. `SplitCost1Cert` / `SplitCost2Cert` and `ArmSplitNums` (`authM5IntSplitNums`, `authM5CpaSplitNums`);
3. Concrete `natRC` / `natRC2` codecs and Word-RAM transducers `authM5IntTrans` / `authM5CpaTrans`
   (and unguarded wrappers `authM5IntRed` / `authM5CpaRed`);
4. Exact `RawStats1` / `RawStats2` at `N₀ = 2 ^ 22` and `TightCert1 (2 ^ 30)` / `TightCert2 (2 ^ 30)`;
5. `compLen` / `compReq ≤ 2,000,000` (`intM5H_phases_le`, `cpaM5H_phases_le`),
   `RedGenOK1HT` / `RedGenOK2HT`, and `hp ≤ pqCanonHm`;
6. Static fuel bounds `au_intM5_fuels_ok` and `au_cpaM5_fuels_ok`;
7. Tight `55×` (`int`) and `45×` (`cpa`) online `costAtS` bounds plus `1×` offline `costAtS` bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase

open OracleSpec
open _root_.MainSecurity (BitCodec Fits OracleRAMTransducer RAMKindBudget RAMKindBudget2
  RAMMacros RAMTwoStageTotalTime TwoStageRAMTransducer wordsFor)
open _root_.ReductionDsl (Comp CostedReduction Expr GameCodec Iface PB TwoStageCostedReduction Ty
  Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup authMaxAdLen authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.Costed (AuthPTag FirstMsgPTag PTag authCodec pqAuthPrimIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts authQueryKind stepCostBudget stepCostBudgetRAM
  stepCostBudgetSplit stepCostBudgetSplitRAM le_stepCostBudgetSplit_of_lead_le
  stepCostLead_floor_le)
open _root_.SignalPqxdh.Security.RAM (authWireMin)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename_cost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCost
  (ofBudget_M_dh_le_M_on ofBudget_bits_K_cap_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKCostBase
  (avl_split_budget_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH
  (aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindHandlePostHC
   cpaM5KindHandlePreHC cpaM5KindInitHC cpaM5KindResumeHC cpaM5WrapInlH m5CpaShadowStHTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaHCost
  (aeadCpaM5_1KeyKindProgH_size_le aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget
   cpaM5KindChDoneHC_cost_le cpaM5KindFinishHC_cost_le cpaM5KindHandlePostHC_cost_le
   cpaM5KindHandlePreHC_cost_le cpaM5KindInitHC_cost_le cpaM5KindResumeHC_cost_le
   cpaM5RoArmHC_cost_le cpaM5RoRootArmHC_cost_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH
  (m5IntRecvArmHC m5IntSendArmHC prfHmacM5FinishHC prfHmacM5HandleHC prfHmacM5InitHC
   prfHmacM5_1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntHCost
  (m5IntRoArmHC_cost_le m5IntRoRootArmHC_cost_le prfHmacM5FinishHC_cost_le
   prfHmacM5HandleHC_cost_le prfHmacM5InitHC_cost_le prfHmacM5_1KeyKindProgH_size_le
   prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5CpaStats (auPTagCpa45B cpaM5H_chDone_nb
  cpaM5H_chDone_pb cpaM5H_cpa45 cpaM5H_exact cpaM5H_finish_nb cpaM5H_finish_pb
  cpaM5H_handlePost_nb cpaM5H_handlePost_pb cpaM5H_handlePre_nb cpaM5H_handlePre_pb
  cpaM5H_inRange cpaM5H_init_nb cpaM5H_init_pb cpaM5H_pqAuthMFOpB cpaM5H_resume_nb
  cpaM5H_resume_pb)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5IntStats (intM5H_exact intM5H_finish_nb
  intM5H_finish_pb intM5H_handle_nb intM5H_handle_pb intM5H_inRange intM5H_init_nb
  intM5H_init_pb intM5H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (authPhaseB canonAuthPrimC_stats
  canonPrfHmacC_stats compNodes_reSampC compQueries_reSampC of_authPhaseB pqAuthTightCompLen
  pqAuthTightCompLen_reSampC)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuthCodec (auth_cpa_prePC_small22
  auth_handlePC_small22 compLen_asmExtCodeC_le compReq_asmExtCodeC_le_7_nodes natCdPC_small22
  natFin2PC_small22 natFinishPC_small22 natInitPC_small22 natResPC_small22
  wordsFor_fb_hb2M_le_two_pow_192)
open Computational.Proofs.WordRAM.Compile.PqMFTightLink (TightCert1 TightCert2)
open Computational.Proofs.WordRAM.Compile.PqMFTightNoQHM (noQHM_authRSer noQHM_boolSer
  noQHM_natCdPC noQHM_natFin2PC noQHM_natFinishPC noQHM_natHandlePC noQHM_natInitPC
  noQHM_natPrePC noQHM_natResPC noQHM_pbTripleSer noQHM_pqAuthPrimQuerySer
  noQHM_pqPrfHmacQuerySer noQHM_unitSer)
open Computational.Proofs.WordRAM.Compile.PqMFTightRawAuth (generic_auth_raw1 generic_auth_raw2)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats1 RawStats2)
open Computational.Proofs.WordRAM.Compile.PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2
  cost_reSampC)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS
  costAtS_le_arm_cost_of_dispatchesToS costAtS_le_cost)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange CanonWidths
  ansBridgeReSamp canonAuthPTag canonAuthPTagQuery canonAuthPrimC canonAuthPrimR2
  canonPrfHmacC canonPrfHmacQuery canonPrfHmacR mapQueryComp pqAuthPrimWireSecW
  pqPrfHmacWireSecW querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (pureEval?_canonAuthPTagQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries natFieldBits_two_pow_22_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim pqECNatPrfHmac)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums TightPrfHmacExactTag
  auPTagHmExactB authNIO_ge_n canonAuHmC_cost_le canonAuPrimC_cost_le costAtS_reSampC
  mapQueryComp_costAtS_le_mul natRC2_all_fuels_ok natRC_all_fuels_ok pqCanonKindList
  stepCostBudgetRAM_floor tightPrfHmacExactB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (armSplitNumsOf1 armSplitNumsOf2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap
  compLen_pqECNatAuthPrimG_eq compLen_pqECNatPrfHmacG_eq compReq_pqECNatAuthPrimG_eq
  compReq_pqECNatPrfHmacG_eq fits_of_le_two_pow_24)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (SplitCost1Cert SplitCost2Cert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT RedGenOK2HT
  canon1_hp_le_hm canon2_hp_le_hm canonAuthPrim_pqAuthEMFG_redGenOK2HT
  canonPrfHmac_pqAuthEMFG_redGenOK1HT pqCanon1Hp pqCanon2Hp pqCanonHm)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auPTagCapG_le
  auPrfHmacCapG auPrfHmacCapG_le nativeAnsAG pqECNatAuthPrimG pqECNatPrfHmacG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqPrfHmacAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (boolLay_phaseDesLen boolSer_len
  fin2Pair_optPb_phaseDesLen layW_authQ layW_bool layW_fin2Pair layW_optPb layW_unit natRC natRC2
  optPbLay_phaseDesLen pbTripleSer_root_len sp_boolSer sp_pbTripleSer sp_unitSer
  unitLay_phaseDesLen unitSer_len)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authRSer boolLay boolSer
  fin2PairLay optPbLay pbTripleSer unitLay unitSer)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer pqPrfHmacQuerySer)

/-! ## §1. Canonical Resampled Reductions `canonAuIntM5R` & `canonAuCpaM5R2` -/

/-- Canonicalized resampled Audit-M5 `Auth.int` reduction (`prfHmacM5_1KeyKindProgH`). -/
@[expose] def canonAuIntM5R (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    CostedReduction pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw0))
      (_root_.SignalPqxdh.authSpec S) (authCodec S) .unit .unit .bool .bool :=
  reSampR (pqBaseSampFn w hw0) (canonPrfHmacR tightWidths (prfHmacM5_1KeyKindProgH S b))

/-- Canonicalized resampled Audit-M5 `Auth.cpa` 2-stage reduction (`aeadCpaM5_1KeyKindProgH`). -/
@[expose] def canonAuCpaM5R2 (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    TwoStageCostedReduction pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
      (_root_.SignalPqxdh.authSpec S) (authCodec S) .unit .unit .bool
      (.prod (PB authMaxAdLen) (.prod (PB authMaxMsgLen) (PB authMaxMsgLen)))
      (.opt (PB authMaxWireLen)) .bool :=
  reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (aeadCpaM5_1KeyKindProgH S b))

/-! ## §2. `costAtS` Dispatch Helpers & Split-Cost Certificates (`SplitCost{1,2}Cert`) -/

private theorem dispatchAuthQ_v1_costAtS_kind1_le {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {sTy out : Ty pqAtomicSig} {S : Setup}
    (armInitPrin  : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armCorrupt   : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (armGenSpk    : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (armGenOpk    : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (armSendOpk   : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armSendNoOpk : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvOpk   : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRecvNoOpk : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (armRo        : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (armRoRoot    : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (armRevealDh  : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (armRegister  : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (s : sTy.denote) (q : AuthQuery S) {B₁ : ℕ}
    (hk : authQueryKind q = 1) (hRo : armRo.cost ≤ B₁) (hRoRoot : armRoRoot.cost ≤ B₁) :
    costAtS (dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
      armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister)
        (.cons s (.cons ((authCodec S).qenc q) .nil)) ≤ B₁ + 20 := by
  let prog := dispatchAuthQ .v1 armInitPrin armCorrupt armGenSpk armGenOpk armSendOpk armSendNoOpk
    armRecvOpk armRecvNoOpk armRo armRoRoot armRevealDh armRegister
  cases q with
  | roQuery sec =>
    have hD : DispatchesToS prog (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)) 18 _ _ :=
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
        (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)) 20 _ _ :=
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inr rfl <|
      DispatchesToS.caseSum_inr rfl <| DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
    have hL := costAtS_le_arm_cost_of_dispatchesToS hD (Nat.le_refl 20)
    simp only [compRename_cost] at hL
    exact hL.trans (Nat.add_le_add_right hRoRoot 20)
  | _ => simp [authQueryKind] at hk

private theorem cpaM5WrapInlH_cost_le {arg : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqAtomicOps pqAuthPrimIface (arg :: m5CpaShadowStHTy :: Γ)
      (.prod authRespAtomicTy m5CpaShadowStHTy)} {M : ℕ} (h : c.cost ≤ M) :
    (cpaM5WrapInlH c).cost ≤ M + 4 := by
  simp only [cpaM5WrapInlH, Comp.cost, Expr.cost, Expr.v0]; omega

/-- Nominal `(cFix, cOn, cOff)` triple for Audit-M5 `Auth.int`. -/
@[expose] def authM5IntSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (815 + 9 * Nat.log 2 S.N_sess_tot) +
      (210 + 37500 * F.M_on + 149243 * F.M_on ^ 2)
    cOn := 625500 + 155100 * F.K_on + 42450 * min F.K_on S.N_dh + 945 * F.K_ro +
      (8500 * bits F.K_cap + 2100)
    cOff := 4420 * bits F.K_cap + 1750 }

/-- Nominal `(cFix, cOn, cOff)` triple for Audit-M5 `Auth.cpa`. -/
@[expose] def authM5CpaSplitNums (S : Setup) (b : QueryBudget) : ArmSplitNums :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (820 + 2 * Nat.log 2 S.N_sess_tot) + 25010 + 43000 +
      (310 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)
    cOn := 178050 + 5400 * F.K_on + 42500 * min F.K_on S.N_dh + 825 * F.K_ro +
      (8500 * bits F.K_cap + 2100)
    cOff := 4420 * bits F.K_cap + 1750 }

/-- Concrete `SplitCost1Cert` for `prfHmacM5_1KeyKindProgH` (`Auth.int`, Audit M5). -/
def prfHmacM5_1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost1Cert (prfHmacM5_1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (authM5IntSplitNums S b).cFix
    cOn := (authM5IntSplitNums S b).cOn
    cOff := (authM5IntSplitNums S b).cOff
    fix_le := by
      have hI := prfHmacM5InitHC_cost_le S b
      have hF := prfHmacM5FinishHC_cost_le F
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      rw [hKon] at hF
      dsimp only [prfHmacM5_1KeyKindProgH, authM5IntSplitNums, F] at hI hF ⊢; omega
    on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (prfHmacM5HandleHC_cost_le S F)
    off_le := fun st t ht => by
      dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5HandleHC, authM5IntSplitNums, F]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t
        (B₁ := 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1590) ht
        (m5IntRoArmHC_cost_le S (AuthKindFuels.ofBudget S b))
        (m5IntRoRootArmHC_cost_le S (AuthKindFuels.ofBudget S b))).trans (by omega)
    split_le := by
      change _ ≤ stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      dsimp only [authM5IntSplitNums]
      rw [hK0, hK1, hKdh, hKon]
      have hOn : F.M_on * (625500 + 155100 * F.M_on + 42450 * F.M_dh + 945 * F.K_ro +
            (8500 * bits F.K_cap + 2100)) ≤
          F.M_on * (625500 + 165727 * F.M_on + 32768 * F.M_dh + 945 * F.M_off +
            (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b
        (b.q_ro + b.q_roRoot))
      change ((815 + 9 * Nat.log 2 S.N_sess_tot) +
          (210 + 37500 * F.M_on + 149243 * F.M_on ^ 2)) +
        F.M_on * (625500 + 155100 * F.M_on + 42450 * F.M_dh + 945 * F.K_ro +
          (8500 * bits F.K_cap + 2100)) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      have hLog : 9 * Nat.log 2 S.N_sess_tot ≤
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by nlinarith
      have hSessNonneg : 0 ≤ 2 ^ 8 * F.M_dh * F.M_sess := Nat.zero_le _
      nlinarith }

/-- Concrete `SplitCost2Cert` for `aeadCpaM5_1KeyKindProgH` (`Auth.cpa`, Audit M5). -/
def aeadCpaM5_1KeyKindProgH_splitCert (S : Setup) (b : QueryBudget) :
    SplitCost2Cert (aeadCpaM5_1KeyKindProgH S b) authQueryKind (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) :=
  let F := AuthKindFuels.ofBudget S b
  { cFix := (authM5CpaSplitNums S b).cFix
    cOn := (authM5CpaSplitNums S b).cOn
    cOff := (authM5CpaSplitNums S b).cOff
    fix_le := by
      have hI := cpaM5KindInitHC_cost_le S b
      have hD := cpaM5KindChDoneHC_cost_le
      have hR := cpaM5KindResumeHC_cost_le S
      have hF := cpaM5KindFinishHC_cost_le S F
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      rw [hMdh, hKon] at hF
      dsimp only [aeadCpaM5_1KeyKindProgH, authM5CpaSplitNums, F] at hI hD hR hF ⊢; omega
    pre_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (cpaM5KindHandlePreHC_cost_le S F)
    post_on_le := fun _ _ _ => (costAtS_le_cost _ _).trans (cpaM5KindHandlePostHC_cost_le S F)
    pre_off_le := fun st t ht => by
      dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePreHC, authM5CpaSplitNums, F]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t
        (B₁ := 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1620) ht
        ((cpaM5WrapInlH_cost_le (cpaM5RoArmHC_cost_le (AuthKindFuels.ofBudget S b).K_cap)).trans (by omega))
        ((cpaM5WrapInlH_cost_le (cpaM5RoRootArmHC_cost_le (AuthKindFuels.ofBudget S b).K_cap)).trans (by omega))).trans
        (by omega)
    post_off_le := fun st t ht => by
      dsimp only [aeadCpaM5_1KeyKindProgH, cpaM5KindHandlePostHC, authM5CpaSplitNums, F]
      refine (dispatchAuthQ_v1_costAtS_kind1_le _ _ _ _ _ _ _ _ _ _ _ _ st t
        (B₁ := 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1620) ht
        ((cpaM5RoArmHC_cost_le (AuthKindFuels.ofBudget S b).K_cap).trans (by omega))
        ((cpaM5RoRootArmHC_cost_le (AuthKindFuels.ofBudget S b).K_cap).trans (by omega))).trans (by omega)
    split_le := by
      change _ ≤ stepCostBudgetSplit S b (b.q_ro + b.q_roRoot)
      have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
      have hKro : F.K_ro ≤ F.M_off + F.M_on := AuthKindFuels.K_ro_le_sum S b
      have hMdh : min F.K_on S.N_dh = F.M_dh := AuthKindFuels.min_K_on_N_dh S b
      have hMdhOn : F.M_dh ≤ F.M_on := ofBudget_M_dh_le_M_on S b
      have hAvl : F.M_off * (4420 * bits F.K_cap + 1750) +
          F.M_on * (8500 * bits F.K_cap + 2100) ≤
        2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) + 924 * F.M_on ^ 2 + 308 * F.M_on :=
        avl_split_budget_le F.M_on F.M_off
      have hK0 : authKindCounts b 0 = F.M_on := rfl
      have hK1 : authKindCounts b 1 = F.M_off := rfl
      dsimp only [authM5CpaSplitNums]
      rw [hK0, hK1, hMdh, hKon]
      have hOn : F.M_on * (178050 + 5400 * F.M_on + 42500 * F.M_dh + 825 * F.K_ro +
            (8500 * bits F.K_cap + 2100)) ≤
          F.M_on * (178050 + 15957 * F.M_on + 32768 * F.M_dh + 825 * F.M_off +
            (8500 * bits F.K_cap + 2100)) :=
        Nat.mul_le_mul_left F.M_on (by omega)
      refine le_trans ?_ (le_stepCostBudgetSplit_of_lead_le stepCostLead_floor_le S b
        (b.q_ro + b.q_roRoot))
      change ((820 + 2 * Nat.log 2 S.N_sess_tot) + 25010 + 43000 +
          (310 + 630 * F.M_dh + 1632 * F.M_dh ^ 2 + 150 * F.M_on + 14267 * F.M_on ^ 2)) +
        F.M_on * (178050 + 5400 * F.M_on + 42500 * F.M_dh + 825 * F.K_ro +
          (8500 * bits F.K_cap + 2100)) +
        F.M_off * (4420 * bits F.K_cap + 1750) ≤
        498016 * (F.M_on + 1) * (F.M_on + 1) +
          2 ^ 15 * (F.M_on + 1) * (F.M_dh + F.M_sess) +
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) +
          2 ^ 13 * (F.M_off + F.M_on) * (bits F.K_cap + 4) +
          2 ^ 13 * F.M_off * F.M_on +
          2 ^ 11 * F.M_dh ^ 2 + 2 ^ 8 * F.M_dh * F.M_sess
      have hLog : 2 * Nat.log 2 S.N_sess_tot ≤
          2 ^ 10 * (F.M_on + F.M_off + 1) * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) := by nlinarith
      have hSessNonneg : 0 ≤ 2 ^ 8 * F.M_dh * F.M_sess := Nat.zero_le _
      nlinarith }

theorem authM5IntSplitNums_eq (S : Setup) (b : QueryBudget) :
    armSplitNumsOf1 (prfHmacM5_1KeyKindProgH_splitCert S b) = authM5IntSplitNums S b := by rfl

theorem authM5CpaSplitNums_eq (S : Setup) (b : QueryBudget) :
    armSplitNumsOf2 (aeadCpaM5_1KeyKindProgH_splitCert S b) = authM5CpaSplitNums S b := by rfl

private theorem authM5IntSplit_cFix (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH_splitCert S b).cFix = (authM5IntSplitNums S b).cFix := by rfl

private theorem authM5IntSplit_cOn (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH_splitCert S b).cOn = (authM5IntSplitNums S b).cOn := by rfl

private theorem authM5IntSplit_cOff (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH_splitCert S b).cOff = (authM5IntSplitNums S b).cOff := by rfl

private theorem authM5CpaSplit_cFix (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH_splitCert S b).cFix = (authM5CpaSplitNums S b).cFix := by rfl

private theorem authM5CpaSplit_cOn (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH_splitCert S b).cOn = (authM5CpaSplitNums S b).cOn := by rfl

private theorem authM5CpaSplit_cOff (S : Setup) (b : QueryBudget) :
    (aeadCpaM5_1KeyKindProgH_splitCert S b).cOff = (authM5CpaSplitNums S b).cOff := by rfl

/-! ## §3. Canonical Native Codecs & Word-RAM Transducers (`authM5IntTrans` & `authM5CpaTrans`) -/

@[expose] def authM5IntXF (b : QueryBudget) : ℕ :=
  1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1))

@[expose] def authM5IntKs (S : Setup) (b : QueryBudget) (n : ℕ) : List ℕ :=
  pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000 (authM5IntSplitNums S b)

/-- Native `RedCode` for `canonAuIntM5R` over `(pqAuthEMF w, pqECNatPrfHmacG w hw authAnsCap)`. -/
@[expose] def canonAuIntM5NatRC (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) : RedCode :=
  let nIO := authNIO n
  let FB := wordsFor w nIO + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
    (canonAuIntM5R S b w (by omega))
    FB HB
    1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (authM5IntXF b)
    (70 * (nIO + 1) + 30000) 10000
    (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (nIO + 1) + 30000) (100 * (nIO + 1) + 40000000)
    unitLay (layW_unit w) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (boolSer w []) 3

/-- Canonical Audit-M5 `Auth.int` Word-RAM transducer at `64 ≤ w`. -/
@[expose] def authM5IntTrans (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) : OracleRAMTransducer :=
  withKindFuels
    (compileRedB 35 w (pqAuthEMF w) (pqECNatPrfHmacG w (by omega) authAnsCap)
      (canonAuIntM5R S b w (by omega)) (canonAuIntM5NatRC S b hw n))
    (authM5IntKs S b n)

/-- Totalized Audit-M5 `Auth.int` transducer function for `AuthM5IntCert.red`. -/
@[expose] def authM5IntRed (S : Setup) (b : QueryBudget) (w n : ℕ) : OracleRAMTransducer :=
  if h : 64 ≤ w then authM5IntTrans S b h n else authM5IntTrans S b (by decide : 64 ≤ 64) n

theorem authM5IntRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    authM5IntRed S b w n = authM5IntTrans S b hw n := by
  simp [authM5IntRed, hw]

@[expose] def authM5CpaXR (n : ℕ) : ℕ :=
  55 * (authNIO n + 1) + 1700000000

@[expose] def authM5CpaXF (b : QueryBudget) (n : ℕ) : ℕ :=
  1000000000 + 500000000 * (authKindCounts b 0 * (authKindCounts b 0 + 1)) +
    60 * ((authKindCounts b 0 + 1) * (n + 1))

@[expose] def authM5CpaKs (S : Setup) (b : QueryBudget) (n : ℕ) : List ℕ :=
  pqCanonKindList 10850 (authKindCounts b 0) n 280 100 6800050000 (authM5CpaSplitNums S b)

/-- Native `RedCode2` for `canonAuCpaM5R2` over `(pqAuthEMF w, pqECNatAuthPrimG w hw authAnsCap)`. -/
@[expose] def canonAuCpaM5NatRC2 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) : RedCode2 :=
  let nIO := authNIO n
  let FB := wordsFor w nIO + 2
  let HB := FB + 3 + 2000000
  natRC2 (by omega) (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
    (canonAuCpaM5R2 S b w (by omega))
    FB HB
    1000000000 (4000000000 * (b.q_total + 1) + 150 * (n + 1)) 1000000000
    (authM5CpaXR n) (4000000000 * (b.q_total + 1) + 150 * (n + 1)) (authM5CpaXF b n)
    (70 * (nIO + 1) + 30000) 10000
    (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    30000 (30 * (nIO + 1) + 40000000)
    (70 * (nIO + 1) + 30000) (26 * (nIO + 1) + 3400000000)
    (70 * (n + 1) + 30000) (26 * (n + 1) + 3400000000)
    (70 * (nIO + 1) + 30000) (30 * (nIO + 1) + 40000000)
    unitLay (layW_unit w) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [true])
    (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true])
    boolLay (layW_bool w) (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
    (optPbLay authMaxWireLen) (layW_optPb (by omega) authMaxWireLen) (authRSer w [])
    (fin2PairLay (optPbLay authMaxWireLen))
    (layW_fin2Pair (layW_optPb (by omega) authMaxWireLen)) (boolSer w []) 3

/-- Canonical Audit-M5 `Auth.cpa` 2-stage Word-RAM transducer at `64 ≤ w`. -/
@[expose] def authM5CpaTrans (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) : TwoStageRAMTransducer :=
  withKindFuels2
    (compileRed2B 35 w (pqAuthEMF w) (pqECNatAuthPrimG w (by omega) authAnsCap)
      (canonAuCpaM5R2 S b w (by omega)) (canonAuCpaM5NatRC2 S b hw n))
    (authM5CpaKs S b n) (authM5CpaKs S b n)

/-- Totalized Audit-M5 `Auth.cpa` transducer function for `AuthM5CpaCert.red`. -/
@[expose] def authM5CpaRed (S : Setup) (b : QueryBudget) (w n : ℕ) : TwoStageRAMTransducer :=
  if h : 64 ≤ w then authM5CpaTrans S b h n else authM5CpaTrans S b (by decide : 64 ≤ 64) n

theorem authM5CpaRed_of_ge64 (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    authM5CpaRed S b w n = authM5CpaTrans S b hw n := by
  simp [authM5CpaRed, hw]

/-! ## §4. Exact `RawStats` (`N₀ = 2 ^ 22`) & `TightCert (2 ^ 30)` for Both Arms -/

/-- Exact `RawStats1` for Audit-M5 `Auth.int` (`authM5IntTrans`) at `N₀ = 2 ^ 22`. -/
theorem authM5Int_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RawStats1 (2 ^ 22) 42281 2642551 37026 191900000 570 573 0
      (authM5IntTrans S b hs.1.1 n) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := prfHmacM5_1KeyKindProgH S b
  exact generic_auth_raw1 (I := pqPrfHmacIface) hs (pqBaseSampFn w hw0) rfl
    (auPrfHmacCapG authAnsCap) (auPrfHmacCapG_le (by decide))
    (pqPrfHmacQuerySer hw0) (noQHM_pqPrfHmacQuerySer hw0) P0 (canonPrfHmacR tightWidths P0)
    (canonPrfHmacC_stats tightWidths P0.init) (canonPrfHmacC_stats tightWidths P0.handle)
    (canonPrfHmacC_stats tightWidths P0.finish) (canonAuIntM5NatRC S b hs.1.1 n) (authM5IntKs S b n)
    (intM5H_init_pb S b) (intM5H_handle_pb S b) (intM5H_finish_pb S b)
    (intM5H_init_nb S b) (intM5H_handle_nb S b) (intM5H_finish_nb S b)
    (le_trans (prfHmacM5_1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (fun l1 l2 l3 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) unitLay
        (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide)
        (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natFinishPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay
        (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (boolSer w []) (by rw [boolSer_len]; decide) (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFinishPC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

/-- Closed `TightCert1 (2 ^ 30)` for Audit-M5 `Auth.int` (`authM5IntRed`). -/
theorem authM5Int_tight {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    TightCert1 (2 ^ 30) (authM5IntRed S b w n) := by
  rw [authM5IntRed_of_ge64 S b hs.1.1 n]
  exact TightCert1.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc := 23)
    (authM5Int_rawStats hs) natFieldBits_two_pow_22_le

/-- Exact `RawStats2` for Audit-M5 `Auth.cpa` (`authM5CpaTrans`) at `N₀ = 2 ^ 22`. -/
theorem authM5Cpa_rawStats {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    RawStats2 (2 ^ 22) 42281 2612551 24526 87001 2612551 34526 309500000 585 595 588 598 0
      (authM5CpaTrans S b hs.1.1 n) := by
  obtain ⟨hFB, hHB⟩ := wordsFor_fb_hb2M_le_two_pow_192 hs.1 hs.2.2.2.2
  have hw0 : 0 < w := by have := hs.1.1; omega
  let P0 := aeadCpaM5_1KeyKindProgH S b
  exact generic_auth_raw2 (I := pqAuthPrimIface) hs (pqBaseSampFn w hw0) rfl
    (auAuthPrimCapG authAnsCap) (auPTagCapG_le (by decide))
    (pqAuthPrimQuerySer hw0) (noQHM_pqAuthPrimQuerySer hw0) P0 (canonAuthPrimR2 tightWidths P0)
    (canonAuthPrimC_stats tightWidths P0.init) (canonAuthPrimC_stats tightWidths P0.handlePre)
    (canonAuthPrimC_stats tightWidths P0.chDone) (canonAuthPrimC_stats tightWidths P0.resume)
    (canonAuthPrimC_stats tightWidths P0.handlePost) (canonAuthPrimC_stats tightWidths P0.finish)
    (canonAuCpaM5NatRC2 S b hs.1.1 n) (authM5CpaKs S b n) (authM5CpaKs S b n)
    (cpaM5H_init_pb S b) (cpaM5H_handlePre_pb S b) (cpaM5H_chDone_pb S b)
    (cpaM5H_resume_pb S b) (cpaM5H_handlePost_pb S b) (cpaM5H_finish_pb S b)
    (cpaM5H_init_nb S b) (cpaM5H_handlePre_nb S b) (cpaM5H_chDone_nb S b)
    (cpaM5H_resume_nb S b) (cpaM5H_handlePost_nb S b) (cpaM5H_finish_nb S b)
    (le_trans (aeadCpaM5_1KeyKindProgH_size_le S b) (Nat.le_add_right _ _))
    (fun l1 l2 l3 l4 l5 l6 => ⟨
      natInitPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ _ 3 hFB hHB l1 (by decide) unitLay
        (layW_unit w) rfl (by decide) (by rw [unitLay_phaseDesLen]; decide)
        (unitSer w []) (by rw [unitSer_len]; decide) (sp_unitSer []),
      auth_cpa_prePC_small22 hs.1.1 hs.1.2 hw0 authMaxAdLen authMaxMsgLen authMaxMsgLen
        _ _ _ _ _ _ 3 hFB l2 (by decide) (layW_authQ hs.1.1),
      natCdPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l3 (by decide) boolLay
        (layW_bool w) rfl (by decide) (by rw [boolLay_phaseDesLen]; decide)
        (pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [])
        (by rw [pbTripleSer_root_len]; decide)
        (sp_pbTripleSer authMaxAdLen authMaxMsgLen authMaxMsgLen []),
      natResPC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l4 (by decide) (optPbLay authMaxWireLen)
        (layW_optPb (by have := hs.1.1; omega) authMaxWireLen) rfl (by decide)
        (by rw [optPbLay_phaseDesLen]; decide),
      auth_handlePC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l5 (by decide) (layW_authQ hs.1.1),
      natFin2PC_small22 hs.1.1 hs.1.2 hw0 _ _ _ _ _ _ 3 hFB l6 (by decide)
        (fin2PairLay (optPbLay authMaxWireLen))
        (layW_fin2Pair (layW_optPb (by have := hs.1.1; omega) authMaxWireLen)) rfl (by decide)
        (by rw [fin2Pair_optPb_phaseDesLen]; decide) (boolSer w []) (by rw [boolSer_len]; decide)
        (sp_boolSer [])⟩)
    (noQHM_natInitPC hw0 _ _ _ _ _ _ _ _ _ (noQHM_unitSer w []) 3)
    (noQHM_natPrePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w [true])
      (noQHM_pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen [true]) 3)
    (noQHM_natCdPC hw0 _ _ _ _ _ _ _ _
      (noQHM_pbTripleSer w authMaxAdLen authMaxMsgLen authMaxMsgLen []) 3)
    (noQHM_natResPC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natHandlePC hw0 _ _ _ _ _ _ _ _ (noQHM_authRSer w []) 3)
    (noQHM_natFin2PC hw0 _ _ _ _ _ _ _ _ (noQHM_boolSer w []) 3)

/-- Closed `TightCert2 (2 ^ 30)` for Audit-M5 `Auth.cpa` (`authM5CpaRed`). -/
theorem authM5Cpa_tight {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    TightCert2 (2 ^ 30) (authM5CpaRed S b w n) := by
  rw [authM5CpaRed_of_ge64 S b hs.1.1 n]
  exact TightCert2.of_raw (D_tight := 2 ^ 30) (nfbN₀ := 48) (K_pc1 := 23) (K_pc2 := 23)
    (authM5Cpa_rawStats hs) natFieldBits_two_pow_22_le

/-! ## §5. Per-Phase `(compLen, compReq)`, `RedGenOK{1,2}HT`, & `hp ≤ pqCanonHm` -/

private theorem generic_phase_le_G {ιT ιW : Type} {T : OracleSpec ιT}
    {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : Computational.Proofs.WordRAM.Native.PqAnsBridge.PqIfaceAnsBridge I W}
    {w L0 S0 Q0 N0 Kn Klen Lmax : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w)
    (f : SampFn I) (hI : (reSampI I f).smp = Computational.Proofs.WordRAM.Compile.PqSampR.pqSampR w hw0)
    (Sr : Computational.Proofs.WordRAM.Native.PqQuerySer.PqIfaceQuerySer B w) (capG : I.Tag → ℕ)
    {Γ0 Γ1 : List (Ty pqAtomicSig)} {t0 t1 : Ty pqAtomicSig}
    (c0 : Comp pqAtomicOps I Γ0 t0) (c1 : Comp pqAtomicOps I Γ1 t1)
    (_hQ : compQueries c1 = compQueries c0)
    (hN : Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c1 ≤
      Computational.Proofs.WordRAM.Compile.CodeSize.compNodes c0 + Kn * compQueries c0)
    (hT : pqAuthTightCompLen c1 ≤ pqAuthTightCompLen c0 + Klen * compQueries c0)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true)
    (hL : L0 + Klen * Q0 ≤ Lmax) (hR : 7 * (N0 + Kn * Q0) ≤ 2000000) :
    let EC := Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.pqECNatReSampG w hw0 f hI Sr capG
    compLen (pqAuthEMF w) EC (reSampC f c1) ≤ Lmax ∧
      compReq (pqAuthEMF w) EC (reSampC f c1) ≤ 2000000 := by
  intro EC
  obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB
  have mN := compNodes_le_of_nb hNB
  have cL := compLen_asmExtCodeC_le hw hw0 f hI _
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.queryLG (querySerReSamp Sr f) hw0 capG)
    (reSampC f c1)
  have cR := compReq_asmExtCodeC_le_7_nodes hw hw0 f hI _
    (Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.queryRG (querySerReSamp Sr f) hw0 capG)
    (reSampC f c1)
  simp only [pqAuthTightCompLen_reSampC] at cL
  simp only [compNodes_reSampC] at cR
  have := Nat.mul_le_mul_left Klen pQ
  have := Nat.mul_le_mul_left Kn pQ
  dsimp only [EC, Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG.pqECNatReSampG]
  exact ⟨by omega, by omega⟩

/-- Per-phase `(compLen, compReq ≤ 2,000,000)` bounds for `canonAuIntM5R`. -/
theorem intM5H_phases_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuIntM5R S b w hw0
    let EC := pqECNatPrfHmacG w hw0 authAnsCap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.handle ≤ 2700000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.finish ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) := by
  let P0 := prfHmacM5_1KeyKindProgH S b
  let st1 := canonPrfHmacC_stats tightWidths P0.init
  let st2 := canonPrfHmacC_stats tightWidths P0.handle
  let st3 := canonPrfHmacC_stats tightWidths P0.finish
  exact ⟨
    generic_phase_le_G hw hw0 (pqBaseSampFn w hw0) rfl (pqPrfHmacQuerySer hw0)
      (auPrfHmacCapG authAnsCap) P0.init (canonPrfHmacC tightWidths P0.init)
      st1.2.1 st1.2.2.2.1 st1.2.2.2.2 (intM5H_init_pb S b) (intM5H_init_nb S b)
      (by decide) (by decide),
    generic_phase_le_G hw hw0 (pqBaseSampFn w hw0) rfl (pqPrfHmacQuerySer hw0)
      (auPrfHmacCapG authAnsCap) P0.handle (canonPrfHmacC tightWidths P0.handle)
      st2.2.1 st2.2.2.2.1 st2.2.2.2.2 (intM5H_handle_pb S b) (intM5H_handle_nb S b)
      (by decide) (by decide),
    generic_phase_le_G hw hw0 (pqBaseSampFn w hw0) rfl (pqPrfHmacQuerySer hw0)
      (auPrfHmacCapG authAnsCap) P0.finish (canonPrfHmacC tightWidths P0.finish)
      st3.2.1 st3.2.2.2.1 st3.2.2.2.2 (intM5H_finish_pb S b) (intM5H_finish_nb S b)
      (by decide) (by decide)⟩

section CpaPhasesLe
attribute [local irreducible] aeadCpaM5_1KeyKindProgH

private theorem cpaM5H_phase1_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuCpaM5R2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000 := by
  let P0 := aeadCpaM5_1KeyKindProgH S b
  let st := canonAuthPrimC_stats tightWidths P0.init
  exact generic_phase_le_G (Lmax := 50000) hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    (auAuthPrimCapG authAnsCap) P0.init (canonAuthPrimC tightWidths P0.init)
    st.2.1 st.2.2.2.1 st.2.2.2.2 (cpaM5H_init_pb S b) (cpaM5H_init_nb S b)
    (by decide) (by decide)

private theorem cpaM5H_phase2_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuCpaM5R2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    compLen (pqAuthEMF w) EC R.handlePre ≤ 2650000 ∧ compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000 := by
  let P0 := aeadCpaM5_1KeyKindProgH S b
  let st := canonAuthPrimC_stats tightWidths P0.handlePre
  exact generic_phase_le_G (Lmax := 2650000) hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    (auAuthPrimCapG authAnsCap) P0.handlePre (canonAuthPrimC tightWidths P0.handlePre)
    st.2.1 st.2.2.2.1 st.2.2.2.2 (cpaM5H_handlePre_pb S b) (cpaM5H_handlePre_nb S b)
    (by decide) (by decide)

private theorem cpaM5H_phase3_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuCpaM5R2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    compLen (pqAuthEMF w) EC R.chDone ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.chDone ≤ 2000000 := by
  let P0 := aeadCpaM5_1KeyKindProgH S b
  let st := canonAuthPrimC_stats tightWidths P0.chDone
  exact generic_phase_le_G (Lmax := 20000) hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    (auAuthPrimCapG authAnsCap) P0.chDone (canonAuthPrimC tightWidths P0.chDone)
    st.2.1 st.2.2.2.1 st.2.2.2.2 (cpaM5H_chDone_pb S b) (cpaM5H_chDone_nb S b)
    (by decide) (by decide)

private theorem cpaM5H_phase4_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuCpaM5R2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    compLen (pqAuthEMF w) EC R.resume ≤ 80000 ∧ compReq (pqAuthEMF w) EC R.resume ≤ 2000000 := by
  let P0 := aeadCpaM5_1KeyKindProgH S b
  let st := canonAuthPrimC_stats tightWidths P0.resume
  exact generic_phase_le_G (Lmax := 80000) hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    (auAuthPrimCapG authAnsCap) P0.resume (canonAuthPrimC tightWidths P0.resume)
    st.2.1 st.2.2.2.1 st.2.2.2.2 (cpaM5H_resume_pb S b) (cpaM5H_resume_nb S b)
    (by decide) (by decide)

private theorem cpaM5H_phase5_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuCpaM5R2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    compLen (pqAuthEMF w) EC R.handlePost ≤ 2650000 ∧ compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000 := by
  let P0 := aeadCpaM5_1KeyKindProgH S b
  let st := canonAuthPrimC_stats tightWidths P0.handlePost
  exact generic_phase_le_G (Lmax := 2650000) hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    (auAuthPrimCapG authAnsCap) P0.handlePost (canonAuthPrimC tightWidths P0.handlePost)
    st.2.1 st.2.2.2.1 st.2.2.2.2 (cpaM5H_handlePost_pb S b) (cpaM5H_handlePost_nb S b)
    (by decide) (by decide)

private theorem cpaM5H_phase6_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuCpaM5R2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    compLen (pqAuthEMF w) EC R.finish ≤ 30000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000 := by
  let P0 := aeadCpaM5_1KeyKindProgH S b
  let st := canonAuthPrimC_stats tightWidths P0.finish
  exact generic_phase_le_G (Lmax := 30000) hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    (auAuthPrimCapG authAnsCap) P0.finish (canonAuthPrimC tightWidths P0.finish)
    st.2.1 st.2.2.2.1 st.2.2.2.2 (cpaM5H_finish_pb S b) (cpaM5H_finish_nb S b)
    (by decide) (by decide)

/-- Per-phase `(compLen, compReq ≤ 2,000,000)` bounds for `canonAuCpaM5R2`. -/
theorem cpaM5H_phases_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := canonAuCpaM5R2 S b w hw0
    let EC := pqECNatAuthPrimG w hw0 authAnsCap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.handlePre ≤ 2650000 ∧ compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.chDone ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.chDone ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.resume ≤ 80000 ∧ compReq (pqAuthEMF w) EC R.resume ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.handlePost ≤ 2650000 ∧ compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000) ∧
    (compLen (pqAuthEMF w) EC R.finish ≤ 30000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨cpaM5H_phase1_le S b hw hw0, cpaM5H_phase2_le S b hw hw0, cpaM5H_phase3_le S b hw hw0,
   cpaM5H_phase4_le S b hw hw0, cpaM5H_phase5_le S b hw hw0, cpaM5H_phase6_le S b hw hw0⟩

end CpaPhasesLe

private theorem fits_authAnsCap_64 {w : ℕ} (hw64 : 64 ≤ w) : Fits w authAnsCap :=
  (fits_of_le_two_pow_24 hw64 (by unfold authAnsCap; decide)).1

/-- Closed `RedGenOK1HT` for `canonAuIntM5R` (`pqECNatPrfHmacG w hw authAnsCap`). -/
theorem canonAuIntM5G_redGenOK1HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqPrfHmacWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK1HT (I := reSampI pqPrfHmacIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqPrfHmacAnsBridge (pqBaseSampFn w (by omega)))
        (auPrfHmacCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatPrfHmacG w (by omega) authAnsCap) (canonAuIntM5R S b w (by omega)) :=
  canonPrfHmac_pqAuthEMFG_redGenOK1HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap_64 hw64)
    (prfHmacM5_1KeyKindProgH S b) (intM5H_pqAuthMFOpB S b)

/-- Closed `RedGenOK2HT` for `canonAuCpaM5R2` (`pqECNatAuthPrimG w hw authAnsCap`). -/
theorem canonAuCpaM5G_redGenOK2HT (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).domCodec
    letI := ((pqAuthPrimWireSecW tightWidths).reSamp (pqBaseSampFn w (by omega))).pairCodec
    RedGenOK2HT (I := reSampI pqAuthPrimIface (pqBaseSampFn w (by omega))) 35 w RAMMacros.none sEnc
      (nativeAnsAG (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w (by omega)))
        (auAuthPrimCapG authAnsCap)) (pqAuthEMF w)
      (pqECNatAuthPrimG w (by omega) authAnsCap) (canonAuCpaM5R2 S b w (by omega)) :=
  canonAuthPrim_pqAuthEMFG_redGenOK2HT tightWidths w authAnsCap hw64 hw192
    (by unfold authAnsCap; decide) (fits_authAnsCap_64 hw64)
    (aeadCpaM5_1KeyKindProgH S b) (cpaM5H_pqAuthMFOpB S b)

/-- Closed `pqCanon1Hp ≤ pqCanonHm` for `canonAuIntM5R` at `authM5IntXF`. -/
theorem canonAuIntM5_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon1Hp w (authNIO n) (canonAuIntM5R S b w hw0).init.cost
      (canonAuIntM5R S b w hw0).finish.cost (authM5IntXF b)
      10850 (authKindCounts b 0) n 280 100 6800050000
      (authM5IntSplitNums S b) c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := intM5H_exact S b
  have hSplit : (authM5IntSplitNums S b).cFix +
      authKindCounts b 0 * (authM5IntSplitNums S b).cOn +
      authKindCounts b 1 * (authM5IntSplitNums S b).cOff ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    rw [← authM5IntSplit_cFix, ← authM5IntSplit_cOn, ← authM5IntSplit_cOff]
    exact (prfHmacM5_1KeyKindProgH_splitCert S b).split_le
  refine canon1_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [authM5IntXF]; omega)
    (authM5IntSplitNums S b) ?_ hSplit
  have hi : (canonAuIntM5R S b w hw0).init.cost ≤ 55 * (prfHmacM5_1KeyKindProgH S b).init.cost := by
    dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.init
  have hf : (canonAuIntM5R S b w hw0).finish.cost ≤ 55 * (prfHmacM5_1KeyKindProgH S b).finish.cost := by
    dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.finish
  have hf0 : (prfHmacM5_1KeyKindProgH S b).init.cost + (prfHmacM5_1KeyKindProgH S b).finish.cost ≤
      (authM5IntSplitNums S b).cFix := by
    rw [← authM5IntSplit_cFix]; exact (prfHmacM5_1KeyKindProgH_splitCert S b).fix_le
  generalize (canonAuIntM5R S b w hw0).init.cost = cI at hi ⊢
  generalize (canonAuIntM5R S b w hw0).finish.cost = cF at hf ⊢
  generalize (prfHmacM5_1KeyKindProgH S b).init.cost = pI at hi hf0
  generalize (prfHmacM5_1KeyKindProgH S b).finish.cost = pF at hf hf0
  omega

/-- Closed `pqCanon2Hp ≤ pqCanonHm` for `canonAuCpaM5R2` at `authM5CpaXF`. -/
theorem canonAuCpaM5_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ authKindCounts b 0) (hc1 : c1 ≤ authKindCounts b 1) :
    pqCanon2Hp w (authNIO n) (canonAuCpaM5R2 S b w hw0).init.cost
      (canonAuCpaM5R2 S b w hw0).chDone.cost (canonAuCpaM5R2 S b w hw0).resume.cost
      (canonAuCpaM5R2 S b w hw0).finish.cost (authM5CpaXF b n)
      10850 (authKindCounts b 0) n 280 100 6800050000
      (authM5CpaSplitNums S b) c0 c1 ≤
      pqCanonHm S b (b.q_ro + b.q_roRoot) (authNIO n) n := by
  have hT := cpaM5H_inRange S b
  have hSplit : (authM5CpaSplitNums S b).cFix +
      authKindCounts b 0 * (authM5CpaSplitNums S b).cOn +
      authKindCounts b 1 * (authM5CpaSplitNums S b).cOff ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    rw [← authM5CpaSplit_cFix, ← authM5CpaSplit_cOn, ← authM5CpaSplit_cOff]
    exact (aeadCpaM5_1KeyKindProgH_splitCert S b).split_le
  refine canon2_hp_le_hm S b hw0 (authNIO_ge_n n) hq192 (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by dsimp only [authM5CpaXF]; omega)
    (authM5CpaSplitNums S b) ?_ hSplit
  have h1 : (canonAuCpaM5R2 S b w hw0).init.cost ≤ 310 * (aeadCpaM5_1KeyKindProgH S b).init.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.init
  have h2 : (canonAuCpaM5R2 S b w hw0).chDone.cost ≤ 310 * (aeadCpaM5_1KeyKindProgH S b).chDone.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.chDone
  have h3 : (canonAuCpaM5R2 S b w hw0).resume.cost ≤ 310 * (aeadCpaM5_1KeyKindProgH S b).resume.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.resume
  have h4 : (canonAuCpaM5R2 S b w hw0).finish.cost ≤ 310 * (aeadCpaM5_1KeyKindProgH S b).finish.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.finish
  have hf0 : (aeadCpaM5_1KeyKindProgH S b).init.cost + (aeadCpaM5_1KeyKindProgH S b).chDone.cost +
      (aeadCpaM5_1KeyKindProgH S b).resume.cost + (aeadCpaM5_1KeyKindProgH S b).finish.cost ≤
      (authM5CpaSplitNums S b).cFix := by
    rw [← authM5CpaSplit_cFix]; exact (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le
  generalize (canonAuCpaM5R2 S b w hw0).init.cost = c1 at h1 ⊢
  generalize (canonAuCpaM5R2 S b w hw0).chDone.cost = c2 at h2 ⊢
  generalize (canonAuCpaM5R2 S b w hw0).resume.cost = c3 at h3 ⊢
  generalize (canonAuCpaM5R2 S b w hw0).finish.cost = c4 at h4 ⊢
  generalize (aeadCpaM5_1KeyKindProgH S b).init.cost = p1 at h1 hf0
  generalize (aeadCpaM5_1KeyKindProgH S b).chDone.cost = p2 at h2 hf0
  generalize (aeadCpaM5_1KeyKindProgH S b).resume.cost = p3 at h3 hf0
  generalize (aeadCpaM5_1KeyKindProgH S b).finish.cost = p4 at h4 hf0
  omega

/-! ## §6. Static Fuel Bounds (`au_intM5_fuels_ok` & `au_cpaM5_fuels_ok`) -/

private theorem intM5H_handleCost_le_two_RAM (S : Setup) (b : QueryBudget) :
    (prfHmacM5_1KeyKindProgH S b).handle.cost ≤ 2 * stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hH := prfHmacM5HandleHC_cost_le S (AuthKindFuels.ofBudget S b)
    have hKon : (AuthKindFuels.ofBudget S b).K_on = 0 := by
      have := AuthKindFuels.K_on_le_q_total S b; omega
    have hKro : (AuthKindFuels.ofBudget S b).K_ro = 0 := by
      have := AuthKindFuels.K_ro_le_q_total S b; omega
    have hBits := ofBudget_bits_K_cap_le S b
    have hMdh : min (AuthKindFuels.ofBudget S b).K_on S.N_dh = 0 := by rw [hKon]; exact Nat.zero_min _
    have hFl := stepCostBudgetRAM_floor S b
    dsimp only [prfHmacM5_1KeyKindProgH] at hH ⊢
    omega
  · have hTot := prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
    change _ ≤ stepCostBudgetRAM S b at hTot
    unfold CostedReduction.totalCost at hTot
    have h1 : (prfHmacM5_1KeyKindProgH S b).handle.cost ≤
        max pqPrfHmacIface.uCost ((prfHmacM5_1KeyKindProgH S b).handle.cost + (authCodec S).codecCost) :=
      le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _)
    have h2 : 1 * (prfHmacM5_1KeyKindProgH S b).handle.cost ≤
        b.q_total * max pqPrfHmacIface.uCost
          ((prfHmacM5_1KeyKindProgH S b).handle.cost + (authCodec S).codecCost) :=
      Nat.mul_le_mul hpos h1
    omega

/-- All 3 static fuel obligations (`tStep ≤ TUnif`, `tInit + q * tStep + tFin ≤ TUnif`,
`RAMKindBudget ≤ TSplit`) for Audit-M5 `Auth.int` (`authM5IntTrans`). -/
theorem au_intM5_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let R := authM5IntTrans S b hs.1.1 n
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  have hc0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have hc1 : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hT := intM5H_exact S b
  have hI : (canonAuIntM5R S b w hw0).init.cost ≤ 55 * (prfHmacM5_1KeyKindProgH S b).init.cost := by
    dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.init
  have hH : (canonAuIntM5R S b w hw0).handle.cost ≤ 55 * (prfHmacM5_1KeyKindProgH S b).handle.cost := by
    dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.handle
  have hF : (canonAuIntM5R S b w hw0).finish.cost ≤ 55 * (prfHmacM5_1KeyKindProgH S b).finish.cost := by
    dsimp only [canonAuIntM5R, reSampR]; rw [cost_reSampC]; exact canonAuHmC_cost_le _ hT.finish
  have hHdl : 35 * (canonAuIntM5R S b w hw0).handle.cost ≤ 12000 * stepCostBudgetRAM S b := by
    have h0 := intM5H_handleCost_le_two_RAM S b
    generalize (canonAuIntM5R S b w hw0).handle.cost = cH at hH ⊢
    generalize (prfHmacM5_1KeyKindProgH S b).handle.cost = pH at hH h0
    omega
  have hTot : 35 * ((canonAuIntM5R S b w hw0).init.cost +
      b.q_total * (canonAuIntM5R S b w hw0).handle.cost +
      (canonAuIntM5R S b w hw0).finish.cost) ≤ 12000 * stepCostBudgetRAM S b := by
    have h0 : (prfHmacM5_1KeyKindProgH S b).init.cost +
        b.q_total * (prfHmacM5_1KeyKindProgH S b).handle.cost +
        (prfHmacM5_1KeyKindProgH S b).finish.cost ≤ stepCostBudgetRAM S b := by
      have ht := prfHmacM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
      change _ ≤ stepCostBudgetRAM S b at ht
      unfold CostedReduction.totalCost at ht
      have hle : (prfHmacM5_1KeyKindProgH S b).handle.cost ≤
          max pqPrfHmacIface.uCost ((prfHmacM5_1KeyKindProgH S b).handle.cost + (authCodec S).codecCost) :=
        le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _)
      have hmul := Nat.mul_le_mul_left b.q_total hle
      generalize (prfHmacM5_1KeyKindProgH S b).init.cost = pI at ht ⊢
      generalize (prfHmacM5_1KeyKindProgH S b).handle.cost = pH at ht hmul ⊢
      generalize (prfHmacM5_1KeyKindProgH S b).finish.cost = pF at ht ⊢
      omega
    have hmul := Nat.mul_le_mul_left b.q_total hH
    generalize (canonAuIntM5R S b w hw0).init.cost = cI at hI ⊢
    generalize (canonAuIntM5R S b w hw0).handle.cost = cH at hmul ⊢
    generalize (canonAuIntM5R S b w hw0).finish.cost = cF at hF ⊢
    generalize (prfHmacM5_1KeyKindProgH S b).init.cost = pI at hI h0
    generalize (prfHmacM5_1KeyKindProgH S b).handle.cost = pH at hmul h0
    generalize (prfHmacM5_1KeyKindProgH S b).finish.cost = pF at hF h0
    have hring : b.q_total * (55 * pH) = 55 * (b.q_total * pH) := by ring
    rw [hring] at hmul
    omega
  have hFix : 35 * ((canonAuIntM5R S b w hw0).init.cost + (canonAuIntM5R S b w hw0).finish.cost) ≤
      10850 * (authM5IntSplitNums S b).cFix + 200000000 := by
    have hf0 : (prfHmacM5_1KeyKindProgH S b).init.cost + (prfHmacM5_1KeyKindProgH S b).finish.cost ≤
        (authM5IntSplitNums S b).cFix := by
      rw [← authM5IntSplit_cFix]; exact (prfHmacM5_1KeyKindProgH_splitCert S b).fix_le
    generalize (canonAuIntM5R S b w hw0).init.cost = cI at hI ⊢
    generalize (canonAuIntM5R S b w hw0).finish.cost = cF at hF ⊢
    generalize (prfHmacM5_1KeyKindProgH S b).init.cost = pI at hI hf0
    generalize (prfHmacM5_1KeyKindProgH S b).finish.cost = pF at hF hf0
    omega
  have hSplit : (authM5IntSplitNums S b).cFix +
      authKindCounts b 0 * (authM5IntSplitNums S b).cOn +
      authKindCounts b 1 * (authM5IntSplitNums S b).cOff ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    rw [← authM5IntSplit_cFix, ← authM5IntSplit_cOn, ← authM5IntSplit_cOff]
    exact (prfHmacM5_1KeyKindProgH_splitCert S b).split_le
  dsimp only [authM5IntTrans, canonAuIntM5NatRC, authM5IntKs]
  exact natRC_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [authM5IntXF]; omega) (authM5IntSplitNums S b) hHdl hTot hFix hSplit

private theorem cpaM5H_handleCost_le_RAM (S : Setup) (b : QueryBudget) :
    max (aeadCpaM5_1KeyKindProgH S b).handlePre.cost (aeadCpaM5_1KeyKindProgH S b).handlePost.cost ≤
      stepCostBudgetRAM S b := by
  rcases Nat.eq_zero_or_pos b.q_total with h0 | hpos
  · have hPre := cpaM5KindHandlePreHC_cost_le S (AuthKindFuels.ofBudget S b)
    have hPost := cpaM5KindHandlePostHC_cost_le S (AuthKindFuels.ofBudget S b)
    have hKon : (AuthKindFuels.ofBudget S b).K_on = 0 := by
      have := AuthKindFuels.K_on_le_q_total S b; omega
    have hKro : (AuthKindFuels.ofBudget S b).K_ro = 0 := by
      have := AuthKindFuels.K_ro_le_q_total S b; omega
    have hBits := ofBudget_bits_K_cap_le S b
    have hFl := stepCostBudgetRAM_floor S b
    have hPre' : (cpaM5KindHandlePreHC S (AuthKindFuels.ofBudget S b)).cost ≤ stepCostBudgetRAM S b := by
      rw [hKon, hKro, Nat.zero_min] at hPre; omega
    have hPost' : (cpaM5KindHandlePostHC S (AuthKindFuels.ofBudget S b)).cost ≤ stepCostBudgetRAM S b := by
      rw [hKon, hKro, Nat.zero_min] at hPost; omega
    exact Nat.max_le.mpr ⟨hPre', hPost'⟩
  · have hTot := aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
    change _ ≤ stepCostBudgetRAM S b at hTot
    unfold TwoStageCostedReduction.totalCost at hTot
    have h1 : max (aeadCpaM5_1KeyKindProgH S b).handlePre.cost
        (aeadCpaM5_1KeyKindProgH S b).handlePost.cost ≤
        max pqAuthPrimIface.uCost (max (aeadCpaM5_1KeyKindProgH S b).handlePre.cost
          (aeadCpaM5_1KeyKindProgH S b).handlePost.cost + (authCodec S).codecCost) :=
      le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _)
    have h2 : 1 * max (aeadCpaM5_1KeyKindProgH S b).handlePre.cost
        (aeadCpaM5_1KeyKindProgH S b).handlePost.cost ≤
        b.q_total * max pqAuthPrimIface.uCost (max (aeadCpaM5_1KeyKindProgH S b).handlePre.cost
          (aeadCpaM5_1KeyKindProgH S b).handlePost.cost + (authCodec S).codecCost) :=
      Nat.mul_le_mul hpos h1
    generalize (aeadCpaM5_1KeyKindProgH S b).handlePre.cost = pPre at hTot h2 ⊢
    generalize (aeadCpaM5_1KeyKindProgH S b).handlePost.cost = pPost at hTot h2 ⊢
    omega

/-- All 4 static fuel obligations (`tPre ≤ TUnif`, `tPost ≤ TUnif`, `RAMTwoStageTotalTime`,
`RAMKindBudget2 ≤ TSplit`) for Audit-M5 `Auth.cpa` (`authM5CpaTrans`). -/
theorem au_cpaM5_fuels_ok (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    let R := authM5CpaTrans S b hs.1.1 n
    R.tPre ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tPost ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMTwoStageTotalTime R b.q_total (pqCanonTUnif S b (authNIO n)) ∧
    RAMKindBudget2 R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  have hn512 : 512 ≤ n := le_trans (by unfold authWireMin; decide) hs.2.1
  have hc0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have hc1 : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  have hw0 : 0 < w := by have := hs.1.1; omega
  have hT := cpaM5H_inRange S b
  have hI : (canonAuCpaM5R2 S b w hw0).init.cost ≤ 310 * (aeadCpaM5_1KeyKindProgH S b).init.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.init
  have hPre : (canonAuCpaM5R2 S b w hw0).handlePre.cost ≤
      310 * (aeadCpaM5_1KeyKindProgH S b).handlePre.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.handlePre
  have hCD : (canonAuCpaM5R2 S b w hw0).chDone.cost ≤
      310 * (aeadCpaM5_1KeyKindProgH S b).chDone.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.chDone
  have hRes : (canonAuCpaM5R2 S b w hw0).resume.cost ≤
      310 * (aeadCpaM5_1KeyKindProgH S b).resume.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.resume
  have hPost : (canonAuCpaM5R2 S b w hw0).handlePost.cost ≤
      310 * (aeadCpaM5_1KeyKindProgH S b).handlePost.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.handlePost
  have hFin : (canonAuCpaM5R2 S b w hw0).finish.cost ≤
      310 * (aeadCpaM5_1KeyKindProgH S b).finish.cost := by
    dsimp only [canonAuCpaM5R2, reSampR2]; rw [cost_reSampC]; exact canonAuPrimC_cost_le _ hT.finish
  have hHdl0 := cpaM5H_handleCost_le_RAM S b
  have hHdl : 35 * max (canonAuCpaM5R2 S b w hw0).handlePre.cost
      (canonAuCpaM5R2 S b w hw0).handlePost.cost ≤ 12000 * stepCostBudgetRAM S b := by
    have hm : max (canonAuCpaM5R2 S b w hw0).handlePre.cost
        (canonAuCpaM5R2 S b w hw0).handlePost.cost ≤ 310 * stepCostBudgetRAM S b :=
      Nat.max_le.mpr ⟨le_trans hPre (Nat.mul_le_mul_left 310 (le_trans (Nat.le_max_left _ _) hHdl0)),
        le_trans hPost (Nat.mul_le_mul_left 310 (le_trans (Nat.le_max_right _ _) hHdl0))⟩
    generalize max (canonAuCpaM5R2 S b w hw0).handlePre.cost
        (canonAuCpaM5R2 S b w hw0).handlePost.cost = mH at hm ⊢
    omega
  have hTot : 35 * ((canonAuCpaM5R2 S b w hw0).totalCost b.q_total +
      (canonAuCpaM5R2 S b w hw0).chDone.cost) ≤ 12000 * stepCostBudgetRAM S b := by
    have hTot0 := aeadCpaM5_1KeyKindProgH_totalCost_le_stepCostBudget S b
    change _ ≤ stepCostBudgetRAM S b at hTot0
    have hcd0 : (aeadCpaM5_1KeyKindProgH S b).chDone.cost ≤ 25010 := cpaM5KindChDoneHC_cost_le
    have hFl := stepCostBudgetRAM_floor S b
    unfold TwoStageCostedReduction.totalCost at hTot0 ⊢
    have hu : (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).uCost = 1 := rfl
    have hu0 : pqAuthPrimIface.uCost = 1 := rfl
    have hc : (authCodec S).codecCost = 32 := rfl
    rw [hu, hc]
    rw [hu0, hc] at hTot0
    generalize (canonAuCpaM5R2 S b w hw0).init.cost = cI at hI ⊢
    generalize (canonAuCpaM5R2 S b w hw0).handlePre.cost = cPre at hPre ⊢
    generalize (canonAuCpaM5R2 S b w hw0).chDone.cost = cCD at hCD ⊢
    generalize (canonAuCpaM5R2 S b w hw0).resume.cost = cRes at hRes ⊢
    generalize (canonAuCpaM5R2 S b w hw0).handlePost.cost = cPost at hPost ⊢
    generalize (canonAuCpaM5R2 S b w hw0).finish.cost = cFin at hFin ⊢
    generalize (aeadCpaM5_1KeyKindProgH S b).init.cost = pI at hI hTot0
    generalize (aeadCpaM5_1KeyKindProgH S b).handlePre.cost = pPre at hPre hTot0
    generalize (aeadCpaM5_1KeyKindProgH S b).chDone.cost = pCD at hCD hcd0 hTot0
    generalize (aeadCpaM5_1KeyKindProgH S b).resume.cost = pRes at hRes hTot0
    generalize (aeadCpaM5_1KeyKindProgH S b).handlePost.cost = pPost at hPost hTot0
    generalize (aeadCpaM5_1KeyKindProgH S b).finish.cost = pFin at hFin hTot0
    have hstep : max 1 (max cPre cPost + 32) ≤ 310 * max 1 (max pPre pPost + 32) := by omega
    have hmul := Nat.mul_le_mul_left b.q_total hstep
    have hring : b.q_total * (310 * max 1 (max pPre pPost + 32)) =
        310 * (b.q_total * max 1 (max pPre pPost + 32)) := by ring
    rw [hring] at hmul
    omega
  have hFix : 35 * ((canonAuCpaM5R2 S b w hw0).init.cost +
      (canonAuCpaM5R2 S b w hw0).chDone.cost +
      (canonAuCpaM5R2 S b w hw0).resume.cost +
      (canonAuCpaM5R2 S b w hw0).finish.cost) ≤
      10850 * (authM5CpaSplitNums S b).cFix + 200000000 := by
    have hf0 : (aeadCpaM5_1KeyKindProgH S b).init.cost + (aeadCpaM5_1KeyKindProgH S b).chDone.cost +
        (aeadCpaM5_1KeyKindProgH S b).resume.cost + (aeadCpaM5_1KeyKindProgH S b).finish.cost ≤
        (authM5CpaSplitNums S b).cFix := by
      rw [← authM5CpaSplit_cFix]; exact (aeadCpaM5_1KeyKindProgH_splitCert S b).fix_le
    generalize (canonAuCpaM5R2 S b w hw0).init.cost = c1 at hI ⊢
    generalize (canonAuCpaM5R2 S b w hw0).chDone.cost = c2 at hCD ⊢
    generalize (canonAuCpaM5R2 S b w hw0).resume.cost = c3 at hRes ⊢
    generalize (canonAuCpaM5R2 S b w hw0).finish.cost = c4 at hFin ⊢
    generalize (aeadCpaM5_1KeyKindProgH S b).init.cost = p1 at hI hf0
    generalize (aeadCpaM5_1KeyKindProgH S b).chDone.cost = p2 at hCD hf0
    generalize (aeadCpaM5_1KeyKindProgH S b).resume.cost = p3 at hRes hf0
    generalize (aeadCpaM5_1KeyKindProgH S b).finish.cost = p4 at hFin hf0
    omega
  have hSplit : (authM5CpaSplitNums S b).cFix +
      authKindCounts b 0 * (authM5CpaSplitNums S b).cOn +
      authKindCounts b 1 * (authM5CpaSplitNums S b).cOff ≤
      stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot) := by
    rw [← authM5CpaSplit_cFix, ← authM5CpaSplit_cOn, ← authM5CpaSplit_cOff]
    exact (aeadCpaM5_1KeyKindProgH_splitCert S b).split_le
  dsimp only [authM5CpaTrans, canonAuCpaM5NatRC2, authM5CpaKs]
  exact natRC2_all_fuels_ok S b hs.1.1 hn512 (authNIO_ge_n n) (authKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [authM5CpaXR]; omega) (by dsimp only [authM5CpaXF]; omega)
    (authM5CpaSplitNums S b) hHdl hTot hFix hSplit

/-! ## §7. Tight `55×` (`int`) & `45×` (`cpa`) Online `costAtS` Bounds -/

private theorem cost_canonAuthPTagQuery_hm55 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht0 : auPTagHmExactB t = true) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 55 * (e.cost + t.qCost) := by
  refine (AutoPqCanonMiscRen.cost_canonAuthPTagQuery_overhead tightWidths inj hinj t e).trans ?_
  have hTW :
      tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  rcases t with t0 | t0 <;> cases t0 <;>
    simp only [auPTagHmExactB, decide_eq_true_eq, canonAuthPTag,
      AutoPqCanonMiscRen.canonAuthPTagOverhead, AutoPqCanonMiscRen.widenPBEOverhead,
      AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost] at ht0 ⊢ <;>
    (try split_ifs) <;>
    omega

private theorem cost_canonPrfHmacQuery_hm55 {Γ : List (Ty pqAtomicSig)}
    (g : pqPrfHmacIface.Tag) (hg : TightPrfHmacExactTag g)
    (e : Expr pqAtomicOps Γ (pqPrfHmacIface.dom g)) :
    (canonPrfHmacQuery tightWidths g e).cost ≤ 55 * (Comp.query g e).cost := by
  rcases g with t0 | m
  · exact cost_canonAuthPTagQuery_hm55
      (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
      (fun _ _ => rfl) t0 hg e
  · have hm : m = tightWidths.hmac := Subtype.ext (of_decide_eq_true hg)
    subst hm
    simp only [canonPrfHmacQuery]
    exact Nat.le_mul_of_pos_left _ (by decide)

private theorem cost_canonAuthPTagQuery_cpa45 {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hinj : ∀ t e, (inj t e).cost = e.cost + t.qCost)
    (t : AuthPTag) (ht0 : auPTagCpa45B t = true) (e : Expr pqAtomicOps Γ t.dom) :
    (canonAuthPTagQuery tightWidths inj t e).cost ≤ 45 * (e.cost + t.qCost) := by
  refine (AutoPqCanonMiscRen.cost_canonAuthPTagQuery_overhead tightWidths inj hinj t e).trans ?_
  have hTW :
      tightWidths.sig.val = 1569 ∧ tightWidths.hkdf.val = 192 ∧
      tightWidths.spqrP.val = 32 ∧ tightWidths.spqrC.val = 8192 ∧
      tightWidths.spqrRecvC.val = 8192 ∧ tightWidths.dmk.val = 32 ∧
      tightWidths.encA.val = 8318 ∧ tightWidths.encM.val = 4096 ∧
      tightWidths.encC.val = 8184 ∧ tightWidths.decA.val = 8318 ∧
      tightWidths.decC.val = 8192 ∧ tightWidths.decM.val = 32 := by decide
  rcases t with t0 | t0 <;> cases t0 <;>
    simp only [auPTagCpa45B, auPTagHmExactB, decide_eq_true_eq, canonAuthPTag,
      AutoPqCanonMiscRen.canonAuthPTagOverhead, AutoPqCanonMiscRen.widenPBEOverhead,
      AuthPTag.qCost, PTag.qCost, FirstMsgPTag.qCost] at ht0 ⊢ <;>
    (try split_ifs) <;>
    omega

/-- Tight `55×` online `costAtS` bound on `canonAuIntM5R.handle` (`35 * costAtS ≤ 1925 * cOn`). -/
theorem canonAuIntM5_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuIntM5R S b w hw0).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonAuIntM5R S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1925 * (authM5IntSplitNums S b).cOn := by
  let ρ : _root_.ReductionDsl.Env [(prfHmacM5_1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hc := (prfHmacM5_1KeyKindProgH_splitCert S b).on_le st t h0
  rw [authM5IntSplit_cOn] at hc
  have hRe : costAtS (canonAuIntM5R S b w hw0).handle ρ =
      costAtS (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle) ρ :=
    costAtS_reSampC (I := pqPrfHmacIface) (pqBaseSampFn w hw0) _ ρ
  have h55 : costAtS (canonPrfHmacC tightWidths (prfHmacM5_1KeyKindProgH S b).handle) ρ ≤
      55 * costAtS (prfHmacM5_1KeyKindProgH S b).handle ρ := by
    have h := mapQueryComp_costAtS_le_mul (K := 55) (by decide)
      (fun g e => canonPrfHmacQuery tightWidths g e)
      (fun g e ρ' => by
        rcases g with t0 | m
        · exact pureEval?_canonAuthPTagQuery tightWidths
            (fun t' e' => Comp.query (I := pqPrfHmacIface) (Sum.inl t') e')
            (fun _ _ _ => rfl) t0 e ρ'
        · rfl)
      (fun g hg e => cost_canonPrfHmacQuery_hm55 g hg e)
      (prfHmacM5_1KeyKindProgH S b).handle (intM5H_exact S b).handle ρ
    simpa [canonPrfHmacC] using h
  have h1 : costAtS (canonAuIntM5R S b w hw0).handle ρ ≤ 55 * (authM5IntSplitNums S b).cOn :=
    le_trans (le_of_eq hRe) (le_trans h55 (Nat.mul_le_mul_left 55 hc))
  dsimp only [ρ] at h1
  calc 35 * costAtS (canonAuIntM5R S b w hw0).handle (.cons st (.cons ((authCodec S).qenc t) .nil))
      ≤ 35 * (55 * (authM5IntSplitNums S b).cOn) := Nat.mul_le_mul_left 35 h1
    _ = 1925 * (authM5IntSplitNums S b).cOn := by ring

/-- Tight `45×` online `costAtS` bounds on `canonAuCpaM5R2.{handlePre, handlePost}`
(`35 * costAtS ≤ 1575 * cOn`). -/
theorem canonAuCpaM5_costAtS_on_le (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w)
    (st : (canonAuCpaM5R2 S b w hw0).σ.denote) (t : AuthQuery S) (h0 : authQueryKind t = 0) :
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1575 * (authM5CpaSplitNums S b).cOn ∧
    35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil)) ≤
      1575 * (authM5CpaSplitNums S b).cOn := by
  let ρ : _root_.ReductionDsl.Env [(aeadCpaM5_1KeyKindProgH S b).σ, (authCodec S).Q] :=
    .cons st (.cons ((authCodec S).qenc t) .nil)
  have hcPre := (aeadCpaM5_1KeyKindProgH_splitCert S b).pre_on_le st t h0
  have hcPost := (aeadCpaM5_1KeyKindProgH_splitCert S b).post_on_le st t h0
  rw [authM5CpaSplit_cOn] at hcPre hcPost
  have hRePre : costAtS (canonAuCpaM5R2 S b w hw0).handlePre ρ =
      costAtS (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0) _ ρ
  have hRePost : costAtS (canonAuCpaM5R2 S b w hw0).handlePost ρ =
      costAtS (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost) ρ :=
    costAtS_reSampC (I := pqAuthPrimIface) (pqBaseSampFn w hw0) _ ρ
  have hPre45 : costAtS (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePre) ρ ≤
      45 * costAtS (aeadCpaM5_1KeyKindProgH S b).handlePre ρ := by
    have h := mapQueryComp_costAtS_le_mul (K := 45) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ _ => rfl) g e ρ')
      (fun g hg e => cost_canonAuthPTagQuery_cpa45
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
      (aeadCpaM5_1KeyKindProgH S b).handlePre (cpaM5H_cpa45 S b).handlePre ρ
    simpa [canonAuthPrimC] using h
  have hPost45 : costAtS (canonAuthPrimC tightWidths (aeadCpaM5_1KeyKindProgH S b).handlePost) ρ ≤
      45 * costAtS (aeadCpaM5_1KeyKindProgH S b).handlePost ρ := by
    have h := mapQueryComp_costAtS_le_mul (K := 45) (by decide)
      (fun g e => canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e)
      (fun g e ρ' => pureEval?_canonAuthPTagQuery tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ _ => rfl) g e ρ')
      (fun g hg e => cost_canonAuthPTagQuery_cpa45
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) g hg e)
      (aeadCpaM5_1KeyKindProgH S b).handlePost (cpaM5H_cpa45 S b).handlePost ρ
    simpa [canonAuthPrimC] using h
  have h1Pre : costAtS (canonAuCpaM5R2 S b w hw0).handlePre ρ ≤
      45 * (authM5CpaSplitNums S b).cOn :=
    le_trans (le_of_eq hRePre) (le_trans hPre45 (Nat.mul_le_mul_left 45 hcPre))
  have h1Post : costAtS (canonAuCpaM5R2 S b w hw0).handlePost ρ ≤
      45 * (authM5CpaSplitNums S b).cOn :=
    le_trans (le_of_eq hRePost) (le_trans hPost45 (Nat.mul_le_mul_left 45 hcPost))
  dsimp only [ρ] at h1Pre h1Post
  exact ⟨
    calc 35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePre (.cons st (.cons ((authCodec S).qenc t) .nil))
        ≤ 35 * (45 * (authM5CpaSplitNums S b).cOn) := Nat.mul_le_mul_left 35 h1Pre
      _ = 1575 * (authM5CpaSplitNums S b).cOn := by ring,
    calc 35 * costAtS (canonAuCpaM5R2 S b w hw0).handlePost (.cons st (.cons ((authCodec S).qenc t) .nil))
        ≤ 35 * (45 * (authM5CpaSplitNums S b).cOn) := Nat.mul_le_mul_left 35 h1Post
      _ = 1575 * (authM5CpaSplitNums S b).cOn := by ring⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase
