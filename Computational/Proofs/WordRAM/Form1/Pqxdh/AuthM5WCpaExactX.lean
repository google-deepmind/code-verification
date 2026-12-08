/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynGlue -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaExactXSkel -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactX -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Dynamic `exactX` Closure & `AuCpaM5DynReach` Instances for Audit-M5 `Auth.cpa` (`AuthM5WCpaExactX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Closes all 6 `exactX` bounds (`auCpaM5_xInit_le`, `auCpaM5_xPre_le`, `auCpaM5_xChDone_le`,
`auCpaM5_xResume_le`, `auCpaM5_xPost_le`, `auCpaM5_xFin_le`) and exports the closed dynamic
reachability certificates `auCpaM5DynReachG` and `auCpaM5DynReach`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaExactX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface PB Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRespAtomicTy emptyRoBothAvlE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5StateTy syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa (cpaM5BaseArmC
  cpaM5KindChDoneC cpaM5KindInitC cpaM5RoArmC cpaM5RoRootArmC m5CpaMetaTy m5CpaPayloadAtomTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH (
  aeadCpaM5_1KeyKindProgH cpaM5KindChDoneHC cpaM5KindFinishHC cpaM5KindInitHC cpaM5KindResumeHC
  cpaM5RecvArmHC cpaM5SendPostArmHC cpaM5SendPreArmHC cpaM5WrapInlH m5CpaPreAtomHTy
  m5CpaShadowStHTy)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (wireSpec)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynCaps (primWorstAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynGlue (AuCpaM5DynReach AuCpaM5DynReachG
  auCpaM5DynReachG_of_exactX auCpaM5DynReach_of_exactX m5CpaChDone_sites_qfit m5CpaFin_sites_qfit
  m5CpaHandlePost_arms_sites_qfit m5CpaHandlePre_arms_sites_qfit m5CpaInit_sites_qfit
  m5CpaResume_sites_qfit m5Cpa_reSampHandlePost_eq_dispatch m5Cpa_reSampHandlePre_eq_dispatch)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaExactXSkel (compSum_canonAuthPrimC_le
  compSum_cpaFin_le compSum_liftM5Comp1_tlAuthPrim compSum_liftPrimToHmC
  compSum_roM5ShadowArmC_authPrim_le compSum_roRootM5ShadowArmC_authPrim_le
  compSum_shadowArmC_authPrim compSum_shadowBindC_authPrim compSum_shadowFstC_authPrim
  compSum_shadowInitC_nil_authPrim compSum_syncM5ShadowRespC_authPrim_le m5Cpa_legSym_ok
  m5Cpa_poly_certs_ok pM5CpaChDone pM5CpaInit pM5CpaRecvF pM5CpaRecvT pM5CpaResume pM5CpaSend
  queryX_authPrim_le_qWt rM5CpaChDone rM5CpaInit rM5CpaRecvF rM5CpaRecvT rM5CpaResume
  rM5CpaSendPostF rM5CpaSendPostT rM5CpaSendPreF rM5CpaSendPreT skel_m5CpaChDone skel_m5CpaInit
  skel_m5CpaRecvF skel_m5CpaRecvT skel_m5CpaResume skel_m5CpaSendPostF skel_m5CpaSendPostT
  skel_m5CpaSendPreF skel_m5CpaSendPreT symM5CpaChDone symM5CpaInit symM5CpaRecvF symM5CpaRecvT
  symM5CpaResume symM5CpaSendPostF symM5CpaSendPostT symM5CpaSendPreF symM5CpaSendPreT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (authM5CpaSplitNums authM5CpaXF
  authM5CpaXR canonAuCpaM5R2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaReach (CpaM5PayOK CpaM5Reach2 cpaM5Arm1
  cpaM5Arm10 cpaM5Arm11 cpaM5Arm12 cpaM5Arm2 cpaM5Arm3 cpaM5Arm4 cpaM5Arm5Post cpaM5Arm5Pre
  cpaM5Arm6Post cpaM5Arm6Pre cpaM5Arm7 cpaM5Arm8 cpaM5Arm9 cpaM5BaseParams liftPrimToHmC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps (avlHeightCap_K_cap_le_400)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactX (compQFitAll_reSampC_mono
  compSum_reSampC cwTightB_mono exactX_dispatchAuthQ_v1 opCharge_mono sitesOK_reSampC_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactXSkel (costPolyEqB costPolyEqB_sound
  m5BaseWrap m5Base_legSym_ok pM5Base1 pM5Base12 pM5Base2 pM5Base3 pM5Base4 rM5Base1 rM5Base12
  rM5Base2 rM5Base3 rM5Base4 skel_m5Base1 skel_m5Base12 skel_m5Base2 skel_m5Base3 skel_m5Base4
  symM5Base1 symM5Base12 symM5Base2 symM5Base3 symM5Base4)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCpaV2 (AuCpaShortDom0 auCpaAns auCpaWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue (authQenc_arm_kind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase (B0_fin B0_worst Bad_worst
  Bfix_max Bmk_max Bpend_arg_max CostPoly FuelTag LegSkel LegSym W0_max checkOfflineArmPolyP
  checkOnlineArmPolyP cwFin cwStep evalLegSym evalSymPoly_sound instLoops_evalK_eq_eval pArm10
  pArm11 pArm9 pSyncAvl qWt queriesInExactB queryArgOK_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_byte0 Lin10 cwTightB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (QueryArgOK compQFitAll
  exactX_le_compSumR_qfit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_dom0 B_pend_arg B_pend_expr)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuIntSide)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG pqECNatAuthPrimG
  pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide authNIO)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)

/-! ## §1. `queriesInExactB` and `m5Cpa_compSum_le_poly` -/

theorem m5CpaRaw_queriesInExactB (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    queriesInExactB (liftPrimToHmC (cpaM5KindInitHC S b)) = true ∧
    queriesInExactB (liftPrimToHmC cpaM5KindChDoneHC) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5KindResumeHC S)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5KindFinishHC S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm1 S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm2 S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm3 S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm4 S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm5Pre S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm6Pre S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm5Post S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm6Post S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm7 S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm8 S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm9 S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm10 S F)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm11 S)) = true ∧
    queriesInExactB (liftPrimToHmC (cpaM5Arm12 S)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

private theorem queriesInExactB_wrapInl {S : Setup} {arg : Ty pqAtomicSig}
    (m : Comp pqAtomicOps pqAuthPrimIface [arg, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod authRespAtomicTy m5CpaShadowStHTy))
    (h : queriesInExactB (liftPrimToHmC m) = true) :
    queriesInExactB (liftPrimToHmC (cpaM5WrapInlH m)) = true := by
  dsimp only [cpaM5WrapInlH, liftPrimToHmC, CanonComp.mapQueryComp, queriesInExactB]
  rw [h]; rfl

private theorem compSum_wrapInl {S : Setup} {cw : AtomicPureOp → Nat} {swS : pqAuthPrimIface.smp.Samp → Nat}
    {swQ : AuthPTag → Nat} {arg : Ty pqAtomicSig}
    (m : Comp pqAtomicOps pqAuthPrimIface [arg, m5CpaShadowStHTy, (authCodec S).Q]
      (.prod authRespAtomicTy m5CpaShadowStHTy)) :
    compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩ (cpaM5WrapInlH m) =
      compSum (I := pqAuthPrimIface) ⟨opCharge cw, swS, swQ⟩ m := by
  dsimp only [cpaM5WrapInlH, compSum, opCharge, Expr.v0]
  omega

private theorem extract_cert {sym : LegSym} {r : Bool × CostPoly} {q p : CostPoly}
    (h : (sym.usesOnlyEvalK && r.1 && costPolyEqB q p) = true) :
    sym.usesOnlyEvalK = true ∧ r.1 = true ∧ q = p := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, costPolyEqB_sound h.2⟩

private theorem trans_instLoops_evalK (S : Setup) (b : QueryBudget)
    {c : LegSkel} (sym : LegSym) (u : sym.usesOnlyEvalK = true)
    (h1 : c = sym.instLoops (FuelTag.evalK S (AuthKindFuels.ofBudget S b).K_on
      (AuthKindFuels.ofBudget S b).K_ro)) :
    c = sym.instLoops (FuelTag.eval S (AuthKindFuels.ofBudget S b) b) :=
  h1.trans (instLoops_evalK_eq_eval S b sym u)

private theorem opCharge_pair_zero {cw : AtomicPureOp → Nat} {Γ : List (Ty pqAtomicSig)}
    {a b : Ty pqAtomicSig} (x : Expr pqAtomicOps Γ a) (y : Expr pqAtomicOps Γ b)
    (hx : opCharge cw x = 0) (hy : opCharge cw y = 0) :
    opCharge cw (.pair x y) = 0 := by
  dsimp only [opCharge]; rw [hx, hy]

private theorem eval_syncShape (S : Setup) (F : AuthKindFuels) (b : QueryBudget) (c0 cAvl : Nat) :
    c0 + cAvl * avlHeightCap F.K_cap ≤ (CostPoly.mk c0 0 0 0 0 cAvl 0 0).eval S F b := by
  unfold CostPoly.eval; dsimp only
  rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]

private theorem eval_constShape (S : Setup) (F : AuthKindFuels) (b : QueryBudget) (c0 : Nat) :
    (CostPoly.const c0).eval S F b = c0 := by
  unfold CostPoly.const CostPoly.eval; dsimp only
  rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero]

private theorem evalLegSym_sound (cw : AtomicPureOp → Nat) (B_arg B_ad : Nat)
    (S : Setup) (b : QueryBudget) (sym : LegSym)
    (h : (evalLegSym cw B_arg B_ad sym).1 = true) :
    _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.evalRawNat
      (fun o => cw (_root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.mapOpAtom o))
      (_root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.legSampWt5 cw)
      (fun g => qWt B_arg B_ad
        (_root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.tlPrfHmacTag g) + 30)
      (sym.instLoops (FuelTag.eval S (AuthKindFuels.ofBudget S b) b)) ≤
      (evalLegSym cw B_arg B_ad sym).2.eval S (AuthKindFuels.ofBudget S b) b :=
  evalSymPoly_sound _ _ _ S b sym h

private theorem compSum_m5CpaBaseArm_le (S : Setup) (b : QueryBudget) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (sym : LegSym) (r : Bool × CostPoly) (p : CostPoly)
    (hr : evalLegSym cwStep B0_worst Bad_worst sym = r)
    (hSkel : _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.primSkelC
        (m5BaseWrap step) =
      sym.instLoops (FuelTag.evalK S (AuthKindFuels.ofBudget S b).K_on
        (AuthKindFuels.ofBudget S b).K_ro))
    (hCert : (sym.usesOnlyEvalK && r.1 && costPolyEqB r.2 p) = true) :
    compSum (I := pqAuthPrimIface) ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst (.inl g) + 30⟩
      (shadowArmC (sh := shA) (Γ := [(authCodec S).Q]) (cpaM5BaseArmC step)) ≤
      p.eval S (AuthKindFuels.ofBudget S b) b := by
  obtain ⟨u, hOk, hp⟩ := extract_cert hCert
  rw [← hp, compSum_shadowArmC_authPrim]
  dsimp only [cpaM5BaseArmC, compSum]
  rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ rfl rfl) rfl),
      Nat.add_zero]
  refine (compSum_liftM5Comp1_tlAuthPrim (swQ := fun g => qWt B0_worst Bad_worst g + 30)
    (m5BaseWrap step) _ (opCharge_pair_zero _ _ rfl rfl)).trans_le ?_
  rw [trans_instLoops_evalK S b sym u hSkel, ← hr]
  exact evalLegSym_sound cwStep B0_worst Bad_worst S b sym (hr ▸ hOk)

section CompSumBound
attribute [local irreducible]
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.m5CpaInitLegC
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.m5CpaChDoneLegC
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaResumeLegHC
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaSendPreClosedHC
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaSendPostClosedHC
  Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaRecvClosedHC

theorem m5Cpa_compSum_le_poly (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let swI : Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW pqAtomicOps pqAuthPrimIface :=
      ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst B0_worst (.inl g) + 30⟩
    let swS : Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW pqAtomicOps pqAuthPrimIface :=
      ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst (.inl g) + 30⟩
    compSum swI (cpaM5KindInitHC S b) ≤ pM5CpaInit.eval S F b ∧
    compSum swS cpaM5KindChDoneHC ≤ pM5CpaChDone.eval S F b ∧
    compSum swS (cpaM5KindResumeHC S) ≤ pM5CpaResume.eval S F b ∧
    compSum swS (cpaM5Arm1 S F) ≤ pM5Base1.eval S F b ∧
    compSum swS (cpaM5Arm2 S F) ≤ pM5Base2.eval S F b ∧
    compSum swS (cpaM5Arm3 S F) ≤ pM5Base3.eval S F b ∧
    compSum swS (cpaM5Arm4 S F) ≤ pM5Base4.eval S F b ∧
    compSum swS (cpaM5Arm5Pre S F) ≤ pM5CpaSend.eval S F b ∧
    compSum swS (cpaM5Arm6Pre S F) ≤ pM5CpaSend.eval S F b ∧
    compSum swS (cpaM5Arm5Post S F) ≤ pM5CpaSend.eval S F b ∧
    compSum swS (cpaM5Arm6Post S F) ≤ pM5CpaSend.eval S F b ∧
    compSum swS (cpaM5Arm7 S F) ≤ pM5CpaRecvT.eval S F b ∧
    compSum swS (cpaM5Arm8 S F) ≤ pM5CpaRecvF.eval S F b ∧
    compSum swS (cpaM5Arm9 S F) ≤ pArm9.eval S F b ∧
    compSum swS (cpaM5Arm10 S F) ≤ pArm10.eval S F b ∧
    compSum swS (cpaM5Arm11 S) ≤ pArm11.eval S F b ∧
    compSum swS (cpaM5Arm12 S) ≤ pM5Base12.eval S F b := by
  intro F swI swS
  obtain ⟨hb1, hb2, hb3, hb4, hb12⟩ := m5Base_legSym_ok
  obtain ⟨hcI, hcCD, hcRes, hc5p, hc6p, hc5q, hc6q, hc7, hc8⟩ := m5Cpa_legSym_ok
  have hInit : compSum swI (cpaM5KindInitHC S b) ≤ pM5CpaInit.eval S F b := by
    obtain ⟨u, hOk, hp⟩ := extract_cert hcI
    rw [← hp, CostPoly.eval_add, eval_constShape]
    dsimp only [cpaM5KindInitHC]
    rw [compSum_shadowInitC_nil_authPrim _ _ rfl]
    dsimp only [cpaM5KindInitC, compSum, swI]
    rw [compSum_liftM5Comp1_tlAuthPrim (swQ := fun g => qWt B0_worst B0_worst g + 30)
          (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.m5CpaInitLegC S b.q_total) .v0 rfl,
        trans_instLoops_evalK S b symM5CpaInit u (skel_m5CpaInit S b.q_total F.K_on F.K_ro)]
    have hLeg := evalLegSym_sound cwStep B0_worst B0_worst S b symM5CpaInit hOk
    have hRet : opCharge cwStep
        (Expr.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0))
          (emptyRoBothAvlE (Γ := [.prod .unit (.prod authM5AtomicTy (embedTy m5CpaMetaTy)), .unit])))
          (.snd (.snd .v0)))) =
        opCharge cwStep (emptyRoBothAvlE (Γ := [.prod .unit (.prod authM5AtomicTy (embedTy m5CpaMetaTy)), .unit])) := by
      dsimp only [opCharge, Expr.v0]; omega
    rw [hRet]
    exact Nat.add_le_add_right hLeg _
  have hCD : compSum swS cpaM5KindChDoneHC ≤ pM5CpaChDone.eval S F b := by
    obtain ⟨u, hOk, hp⟩ := extract_cert hcCD
    rw [← hp]
    dsimp only [cpaM5KindChDoneHC]
    rw [compSum_shadowFstC_authPrim]
    dsimp only [cpaM5KindChDoneC, swS]
    refine (compSum_liftM5Comp1_tlAuthPrim (swQ := fun g => qWt B0_worst Bad_worst g + 30)
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpa.m5CpaChDoneLegC .unit rfl).trans_le ?_
    rw [trans_instLoops_evalK S b symM5CpaChDone u (skel_m5CpaChDone S F.K_on F.K_ro)]
    exact evalLegSym_sound cwStep B0_worst Bad_worst S b symM5CpaChDone hOk
  have hRes : compSum swS (cpaM5KindResumeHC S) ≤ pM5CpaResume.eval S F b := by
    obtain ⟨u, hOk, hp⟩ := extract_cert hcRes
    rw [← hp]
    dsimp only [cpaM5KindResumeHC, compSum, swS]
    rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ rfl rfl) rfl) rfl), Nat.add_zero]
    refine (compSum_liftM5Comp1_tlAuthPrim (swQ := fun g => qWt B0_worst Bad_worst g + 30)
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaResumeLegHC _
      (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ rfl rfl) (opCharge_pair_zero _ _ rfl rfl)) rfl)).trans_le ?_
    rw [trans_instLoops_evalK S b symM5CpaResume u (skel_m5CpaResume S F.K_on F.K_ro)]
    exact evalLegSym_sound cwStep B0_worst Bad_worst S b symM5CpaResume hOk
  have hSendPre : ∀ (opk : Bool) (sym : LegSym) (r : Bool × CostPoly) (p : CostPoly),
      evalLegSym cwStep B0_worst Bad_worst sym = r →
      _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.primSkelC
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaSendPreClosedHC S F.K_on F.K_ro opk) =
        sym.instLoops (FuelTag.evalK S F.K_on F.K_ro) →
      (sym.usesOnlyEvalK && r.1 && costPolyEqB (r.2.add pSyncAvl) p) = true →
      compSum swS (cpaM5SendPreArmHC S F opk (Γ := [(authCodec S).Q])) ≤ p.eval S F b := by
    intro opk sym r p hr hSkel hCert
    obtain ⟨u, hOk, hp⟩ := extract_cert hCert
    rw [← hp, CostPoly.eval_add]
    have hV0 : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig},
        opCharge (O := pqAtomicOps) cwStep (Expr.v0 (Γ := Γ) (t := t)) = 0 :=
      fun {_ _} => by simp only [Expr.v0, opCharge]
    have hInl0 : ∀ {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ a),
        opCharge (O := pqAtomicOps) cwStep e = 0 → opCharge (O := pqAtomicOps) cwStep (Expr.inl (u := b) e) = 0 :=
      fun _ h => by simp only [opCharge, h]
    have hInr0 : ∀ {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ b),
        opCharge (O := pqAtomicOps) cwStep e = 0 → opCharge (O := pqAtomicOps) cwStep (Expr.inr (t := a) e) = 0 :=
      fun _ h => by simp only [opCharge, h]
    dsimp only [cpaM5SendPreArmHC, compSum, swS]
    rw [hV0, Nat.zero_add,
      hInl0 _ (opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ rfl rfl) rfl)),
      Nat.add_zero,
      hInr0 _ (opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ rfl rfl)),
      Nat.max_zero]
    refine Nat.add_le_add ?_ ((compSum_syncM5ShadowRespC_authPrim_le (swS := fun _ => 6)
        (swQ := fun g => qWt B0_worst Bad_worst g + 30) cwStep F.K_cap (.fst (.fst .v0)) (.snd (.fst (.fst .v3))) rfl rfl).trans
      (eval_syncShape S F b _ _))
    refine (compSum_liftM5Comp1_tlAuthPrim (swQ := fun g => qWt B0_worst Bad_worst g + 30)
      (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaSendPreClosedHC S F.K_on F.K_ro opk) _
      (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ rfl rfl) rfl) rfl)).trans_le ?_
    rw [trans_instLoops_evalK S b sym u hSkel, ← hr]
    exact evalLegSym_sound cwStep B0_worst Bad_worst S b sym (hr ▸ hOk)
  have hSendPost : ∀ (opk : Bool) (sym : LegSym) (r : Bool × CostPoly) (p : CostPoly),
      evalLegSym cwStep B0_worst Bad_worst sym = r →
      _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.primSkelC
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaSendPostClosedHC S F.K_on F.K_ro opk) =
        sym.instLoops (FuelTag.evalK S F.K_on F.K_ro) →
      (sym.usesOnlyEvalK && r.1 && costPolyEqB (r.2.add pSyncAvl) p) = true →
      compSum swS (cpaM5SendPostArmHC S F opk (Γ := [(authCodec S).Q])) ≤ p.eval S F b := by
    intro opk sym r p hr hSkel hCert
    obtain ⟨u, hOk, hp⟩ := extract_cert hCert
    rw [← hp, CostPoly.eval_add]
    dsimp only [cpaM5SendPostArmHC, swS]
    rw [compSum_shadowBindC_authPrim]
    refine Nat.add_le_add ?_ ?_
    · refine (compSum_liftM5Comp1_tlAuthPrim (swQ := fun g => qWt B0_worst Bad_worst g + 30)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaSendPostClosedHC S F.K_on F.K_ro opk) _
        (by dsimp only [opCharge, Expr.v0, Expr.v1, Expr.v2])).trans_le ?_
      rw [trans_instLoops_evalK S b sym u hSkel, ← hr]
      exact evalLegSym_sound cwStep B0_worst Bad_worst S b sym (hr ▸ hOk)
    · dsimp only [compSum]
      rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ rfl rfl), Nat.add_zero]
      exact (compSum_syncM5ShadowRespC_authPrim_le (swS := fun _ => 6)
        (swQ := fun g => qWt B0_worst Bad_worst g + 30) cwStep F.K_cap (.fst .v0) (.snd (.fst .v2)) rfl rfl).trans
        (eval_syncShape S F b _ _)
  have hRecv : ∀ (opk : Bool) (sym : LegSym) (r : Bool × CostPoly) (p : CostPoly),
      evalLegSym cwStep B0_worst Bad_worst sym = r →
      _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.primSkelC
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaRecvClosedHC S F.K_on F.K_ro opk) =
        sym.instLoops (FuelTag.evalK S F.K_on F.K_ro) →
      (sym.usesOnlyEvalK && r.1 && costPolyEqB (r.2.add pSyncAvl) p) = true →
      compSum swS (cpaM5RecvArmHC S F opk (Γ := [(authCodec S).Q])) ≤ p.eval S F b := by
    intro opk sym r p hr hSkel hCert
    obtain ⟨u, hOk, hp⟩ := extract_cert hCert
    rw [← hp, CostPoly.eval_add]
    dsimp only [cpaM5RecvArmHC, swS]
    rw [compSum_shadowBindC_authPrim]
    refine Nat.add_le_add ?_ ?_
    · dsimp only [compSum]
      rw [opCharge_pair_zero _ _ rfl rfl, Nat.add_zero]
      refine (compSum_liftM5Comp1_tlAuthPrim (swQ := fun g => qWt B0_worst Bad_worst g + 30)
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KCpaH.m5CpaRecvClosedHC S F.K_on F.K_ro opk) _
        (by dsimp only [opCharge, Expr.v0, Expr.v1, Expr.v2])).trans_le ?_
      rw [trans_instLoops_evalK S b sym u hSkel, ← hr]
      exact evalLegSym_sound cwStep B0_worst Bad_worst S b sym (hr ▸ hOk)
    · dsimp only [compSum]
      rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ rfl rfl), Nat.add_zero]
      exact (compSum_syncM5ShadowRespC_authPrim_le (swS := fun _ => 6)
        (swQ := fun g => qWt B0_worst Bad_worst g + 30) cwStep F.K_cap .v0 (.snd (.fst .v2)) rfl rfl).trans
        (eval_syncShape S F b _ _)
  have hArm9 : compSum swS (cpaM5Arm9 S F) ≤ pArm9.eval S F b := by
    dsimp only [cpaM5Arm9, cpaM5RoArmC, swS, authCodec]
    rw [compSum_shadowArmC_authPrim]
    dsimp only [compSum]
    rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ rfl rfl), Nat.add_zero]
    exact (compSum_roM5ShadowArmC_authPrim_le (swQ := fun g => qWt B0_worst Bad_worst g + 30) cwStep F.K_cap (.fst .v1) .v0 rfl rfl).trans
      (eval_syncShape S F b _ _)
  have hArm10 : compSum swS (cpaM5Arm10 S F) ≤ pArm10.eval S F b := by
    dsimp only [cpaM5Arm10, cpaM5RoRootArmC, swS, authCodec]
    rw [compSum_shadowArmC_authPrim]
    dsimp only [compSum]
    rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ rfl rfl), Nat.add_zero]
    exact (compSum_roRootM5ShadowArmC_authPrim_le (swQ := fun g => qWt B0_worst Bad_worst g + 30) cwStep F.K_cap (.fst .v1) .v0 rfl rfl).trans
      (eval_syncShape S F b _ _)
  have hArm11 : compSum swS (cpaM5Arm11 S) ≤ pArm11.eval S F b := by
    dsimp only [cpaM5Arm11, compSum, swS, aNoneAtomicE, opCharge, Expr.v1]
    exact Nat.zero_le _
  exact ⟨hInit, hCD, hRes,
    compSum_m5CpaBaseArm_le S b _ symM5Base1 rM5Base1 pM5Base1 rfl (skel_m5Base1 S F.K_on F.K_ro) hb1,
    compSum_m5CpaBaseArm_le S b _ symM5Base2 rM5Base2 pM5Base2 rfl (skel_m5Base2 S F.K_on F.K_ro) hb2,
    compSum_m5CpaBaseArm_le S b _ symM5Base3 rM5Base3 pM5Base3 rfl (skel_m5Base3 S F.K_on F.K_ro) hb3,
    compSum_m5CpaBaseArm_le S b _ symM5Base4 rM5Base4 pM5Base4 rfl (skel_m5Base4 S F.K_on F.K_ro) hb4,
    hSendPre true symM5CpaSendPreT rM5CpaSendPreT pM5CpaSend rfl (skel_m5CpaSendPreT S F.K_on F.K_ro) hc5p,
    hSendPre false symM5CpaSendPreF rM5CpaSendPreF pM5CpaSend rfl (skel_m5CpaSendPreF S F.K_on F.K_ro) hc6p,
    hSendPost true symM5CpaSendPostT rM5CpaSendPostT pM5CpaSend rfl (skel_m5CpaSendPostT S F.K_on F.K_ro) hc5q,
    hSendPost false symM5CpaSendPostF rM5CpaSendPostF pM5CpaSend rfl (skel_m5CpaSendPostF S F.K_on F.K_ro) hc6q,
    hRecv true symM5CpaRecvT rM5CpaRecvT pM5CpaRecvT rfl (skel_m5CpaRecvT S F.K_on F.K_ro) hc7,
    hRecv false symM5CpaRecvF rM5CpaRecvF pM5CpaRecvF rfl (skel_m5CpaRecvF S F.K_on F.K_ro) hc8,
    hArm9, hArm10, hArm11,
    compSum_m5CpaBaseArm_le S b _ symM5Base12 rM5Base12 pM5Base12 rfl (skel_m5Base12 S F.K_on F.K_ro) hb12⟩

end CompSumBound

/-! ## §2. `exactX_cpaCanon_le` & Polynomial Target Inequalities -/

set_option linter.style.haveILetI false in
private theorem exactX_cpaCanon_le_bound {w B_arg B_ad B : Nat} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (cw : AtomicPureOp → Nat) (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cRaw : Comp pqAtomicOps pqAuthPrimIface Γ t) (ρ : Env Γ)
    {R1 : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig}, Expr pqAtomicOps Γ' t' → Env Γ' → Prop}
    {Q1 : ∀ g : AuthPTag, (pqAuthPrimIface.dom g).denote → Prop}
    (hR : ∀ {Γ' t'} (e : Expr pqAtomicOps Γ' t') (ρ' : Env Γ'), R1 e ρ' → exprExtra (pqAuthEMF w) e ρ' ≤ opCharge cw e)
    (hQ : ∀ g x, Q1 g x → QueryArgOK Bfix_max Bmk_max W0_max B_ad B_arg (.inl g) x)
    (hCompLe : compSum (I := pqAuthPrimIface) ⟨opCharge cw, fun _ => 6, fun g => qWt B_arg B_ad (.inl g) + 30⟩ cRaw ≤ B)
    (hEx : queriesInExactB (liftPrimToHmC cRaw) = true)
    (hSites :
      letI : BitCodec (Σ g : AuthPTag, (pqAuthPrimIface.dom g).denote) := (auCpaWS w hw0).domCodec
      letI : BitCodec (Σ q : (Σ g : AuthPTag, (pqAuthPrimIface.dom g).denote), (wireSpec pqAuthPrimIface).Range q) := (auCpaWS w hw0).pairCodec
      SitesOK primWorstAns R1 (canonAuthPrimC tightWidths cRaw) ρ)
    (hQFit :
      letI : BitCodec (Σ g : AuthPTag, (pqAuthPrimIface.dom g).denote) := (auCpaWS w hw0).domCodec
      letI : BitCodec (Σ q : (Σ g : AuthPTag, (pqAuthPrimIface.dom g).denote), (wireSpec pqAuthPrimIface).Range q) := (auCpaWS w hw0).pairCodec
      compQFitAll primWorstAns Q1 (canonAuthPrimC tightWidths cRaw) ρ) :
    exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)) ρ ≤ B := by
  letI : BitCodec (Σ g : AuthPTag, (pqAuthPrimIface.dom g).denote) := (auCpaWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : AuthPTag, (pqAuthPrimIface.dom g).denote), (wireSpec pqAuthPrimIface).Range q) := (auCpaWS w hw0).pairCodec
  let f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn pqAuthPrimIface := pqBaseSampFn w hw0
  letI : BitCodec (Σ g : (reSampI pqAuthPrimIface f).Tag, ((reSampI pqAuthPrimIface f).dom g).denote) := ‹_›
  letI : BitCodec (Σ q : (Σ g : (reSampI pqAuthPrimIface f).Tag, ((reSampI pqAuthPrimIface f).dom g).denote), (wireSpec (reSampI pqAuthPrimIface f)).Range q) := ‹_›
  have h1 : exactX (I := reSampI pqAuthPrimIface f) primWorstAns (pqAuthEMF w)
      (pqECNatAuthPrimG w hw0 authAnsCap) (reSampC f (canonAuthPrimC tightWidths cRaw)) ρ ≤
      compSum (I := reSampI pqAuthPrimIface f) ⟨opCharge cw, fun _ => 6, fun g => qWt B_arg B_ad (.inl g)⟩
        (reSampC f (canonAuthPrimC tightWidths cRaw)) :=
    exactX_le_compSumR_qfit (I := reSampI pqAuthPrimIface f) primWorstAns
      (fun g x => QueryArgOK Bfix_max Bmk_max W0_max B_ad B_arg (.inl g) x) (pqAuthEMF w)
      (pqECNatAuthPrimG w hw0 authAnsCap)
      ⟨opCharge cw, fun _ => 6, fun g => qWt B_arg B_ad (.inl g)⟩
      (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge cw e') (fun {_ _} _ _ h => h)
      (fun s {_} e' ρ' _ => by
        dsimp only [pqECNatAuthPrimG]
        rw [pqECNatReSampG_sampX w hw0 f rfl (pqAuthPrimQuerySer hw0) (auAuthPrimCapG authAnsCap) s (e'.eval ρ')])
      (fun g {_} e' ρ' _ hqa => queryX_authPrim_le_qWt hw0 hw192 g (e'.eval ρ') hqa)
      (reSampC f (canonAuthPrimC tightWidths cRaw)) ρ
      (sitesOK_reSampC_mono f (pqBaseSampFn_deq w hw0) primWorstAns hR _ ρ hSites)
      (compQFitAll_reSampC_mono f (pqBaseSampFn_deq w hw0) primWorstAns hQ _ ρ hQFit)
  exact le_trans h1 ((compSum_reSampC (I := pqAuthPrimIface) f cw (fun _ => 6)
      (fun g => qWt B_arg B_ad (.inl g)) _).trans_le
    (le_trans (compSum_canonAuthPrimC_le hcw (fun _ => 6) B_arg B_ad cRaw hEx) hCompLe))

private theorem avlHeightCap_le_of_lt {k m : Nat} (hm : 1 ≤ m) (hk : k < 2 ^ m) : avlHeightCap k ≤ 2 * m := by
  have := bits_le_of_lt_two_pow hm hk; unfold avlHeightCap; omega

private theorem poly_on_le_cpa_target (S : Setup) (b : QueryBudget) (n : Nat) (cOn : Nat)
    (hq192 : b.q_total ≤ 2 ^ 192) (hq1 : 1 ≤ b.q_total) (hmOn1 : 1 ≤ authKindCounts b 0)
    (p : CostPoly) (hcInit : p.cInit = 0) (hcOn2 : p.cOn2 = 0)
    (hcOnBnd : p.cRo * (AuthKindFuels.ofBudget S b).K_ro +
        p.cAvl * (2 * bits (AuthKindFuels.ofBudget S b).K_cap) ≤ 9100 * cOn)
    (hb0 : p.c0 + (p.cOn + p.cDh + p.cSess) ≤ 8000000000) (hbAvl : 2 * p.cAvl ≤ 68041600)
    (hbSmall : (p.c0 + 6 * p.cAvl) + (p.cOn + p.cDh + p.cSess + p.cRo) ≤ 8000000000)
    (hbLin : p.cOn + p.cDh + p.cSess + p.cRo ≤ 3869100000) :
    p.eval S (AuthKindFuels.ofBudget S b) b ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (9100 * cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) := by
  set F := AuthKindFuels.ofBudget S b
  have hKon : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  have hMonEq : F.M_on = authKindCounts b 0 := rfl
  have hMonQ : F.M_on ≤ b.q_total := Nat.min_le_right _ _
  have hMoffQ : F.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hDhQ : min F.K_on S.N_dh ≤ b.q_total := le_trans (Nat.min_le_left _ _) (AuthKindFuels.K_on_le_q_total S b)
  have hSessQ : min F.K_on S.N_sess_tot ≤ b.q_total := le_trans (Nat.min_le_left _ _) (AuthKindFuels.K_on_le_q_total S b)
  have hRoQ : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hKcapEq : F.K_cap = F.M_off + 2 * F.M_on + 1 := rfl
  refine le_min ?_ ?_
  · dsimp only [CostPoly.eval]; rw [hcInit, hcOn2]; simp only [Nat.zero_mul, Nat.add_zero]
    have := Nat.mul_le_mul_left p.cOn hMonQ; have := Nat.mul_le_mul_left p.cDh hDhQ
    have := Nat.mul_le_mul_left p.cSess hSessQ; have := Nat.mul_le_mul_left p.cRo hRoQ
    have hLin : (p.cOn + p.cDh + p.cSess + p.cRo) * b.q_total ≤
        (p.cOn + p.cDh + p.cSess + p.cRo) + 3869100000 * (b.q_total - 1) := by
      calc (p.cOn + p.cDh + p.cSess + p.cRo) * b.q_total
        _ = (p.cOn + p.cDh + p.cSess + p.cRo) + (p.cOn + p.cDh + p.cSess + p.cRo) * (b.q_total - 1) := by
            (conv_lhs => rw [show b.q_total = 1 + (b.q_total - 1) by omega]); ring
        _ ≤ (p.cOn + p.cDh + p.cSess + p.cRo) + 3869100000 * (b.q_total - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ hbLin) _
    have hAdd : p.cOn * b.q_total + p.cDh * b.q_total + p.cSess * b.q_total + p.cRo * b.q_total =
        (p.cOn + p.cDh + p.cSess + p.cRo) * b.q_total := by ring
    by_cases hq2 : b.q_total ≤ 2
    · have := Nat.mul_le_mul_left p.cAvl (avlHeightCap_le_of_lt (m := 3) (by decide) (by omega : F.K_cap < 2 ^ 3))
      omega
    · by_cases hq4 : b.q_total ≤ 4
      · have := Nat.mul_le_mul_left p.cAvl (avlHeightCap_le_of_lt (m := 4) (by decide) (by omega : F.K_cap < 2 ^ 4))
        omega
      · by_cases hq255 : b.q_total ≤ 255
        · have := Nat.mul_le_mul_left p.cAvl (avlHeightCap_le_of_lt (m := 10) (by decide) (by omega : F.K_cap < 2 ^ 10))
          omega
        · have := Nat.mul_le_mul_left p.cAvl (avlHeightCap_le_of_lt (m := 195) (by decide) (by omega : F.K_cap < 2 ^ 195))
          omega
  · dsimp only [CostPoly.eval]; rw [hcInit, hcOn2]; simp only [Nat.zero_mul, Nat.add_zero]
    unfold avlHeightCap; rw [← hMonEq, ← hKon]
    have hKon1 : 1 ≤ F.K_on := by omega
    have := Nat.mul_le_mul_left p.cDh (Nat.min_le_left F.K_on S.N_dh)
    have := Nat.mul_le_mul_left p.cSess (Nat.min_le_left F.K_on S.N_sess_tot)
    have hKonLin : p.c0 + p.cOn * F.K_on + p.cDh * F.K_on + p.cSess * F.K_on ≤ 8000000000 + 3869100000 * (F.K_on - 1) := by
      calc p.c0 + p.cOn * F.K_on + p.cDh * F.K_on + p.cSess * F.K_on
        _ = (p.c0 + (p.cOn + p.cDh + p.cSess)) + (p.cOn + p.cDh + p.cSess) * (F.K_on - 1) := by
            (conv_lhs => rw [show F.K_on = 1 + (F.K_on - 1) by omega]); ring
        _ ≤ 8000000000 + 3869100000 * (F.K_on - 1) := Nat.add_le_add hb0 (Nat.mul_le_mul_right _ (by omega))
    omega

private theorem offline_poly_le_cpa_target {S : Setup} {b : QueryBudget} {w n : Nat}
    (hSide : AuIntSide S b w n) (hq1 : 1 ≤ b.q_total) (cOff : Nat)
    (hcOff : 4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750 ≤ cOff)
    (p : CostPoly) (hcOn : p.cOn = 0) (hcDh : p.cDh = 0) (hcSess : p.cSess = 0)
    (hcRo : p.cRo = 0) (hcInit : p.cInit = 0) (hcOn2 : p.cOn2 = 0)
    (hb : p.c0 + 2 * p.cAvl ≤ 417500000 ∧ 2 * p.cAvl ≤ 44200000 ∧ p.c0 + 400 * p.cAvl ≤ 8000000000) :
    p.eval S (AuthKindFuels.ofBudget S b) b ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10000 * cOff + 30 * (n + 1) + 400000000) := by
  set F := AuthKindFuels.ofBudget S b
  dsimp only [CostPoly.eval]; rw [hcOn, hcDh, hcSess, hcRo, hcInit, hcOn2]; simp only [Nat.zero_mul, Nat.add_zero]
  refine le_min ?_ ?_
  · have hAvl400 : avlHeightCap F.K_cap ≤ 400 := avlHeightCap_K_cap_le_400 hSide
    have := Nat.mul_le_mul_left p.cAvl hAvl400
    omega
  · unfold avlHeightCap
    have hbPos : 1 ≤ bits F.K_cap := Nat.succ_pos _
    have := Nat.mul_le_mul_right (bits F.K_cap - 1) hb.2.1
    have : p.cAvl * (2 * bits F.K_cap) = 2 * p.cAvl + 2 * p.cAvl * (bits F.K_cap - 1) := by
      (conv_lhs => rw [show bits F.K_cap = 1 + (bits F.K_cap - 1) by omega]); ring
    omega

private theorem cpaM5BaseParams_bounds {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ}
    (hq_cap : q_cap ≤ 2 ^ 20) :
    let P := cpaM5BaseParams S b q_cap c0 c1
    B_dom0.eval P + 30000 ≤ Bfix_max ∧ PqCanonAuthIntReach.B_mk0.eval P ≤ Bmk_max ∧
    B_dom0.eval P ≤ W0_max ∧ P.W0 ≤ W0_max := by
  dsimp only [B_dom0, PqCanonAuthIntReach.B_mk0, Lin10.wireW, Lin10.const, Lin10.eval,
    cpaM5BaseParams, Bfix_max, Bmk_max, W0_max]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ## §3. Closed `exactX` Bounds for All 6 Phases & `auCpaM5DynReach` -/

set_option linter.style.haveILetI false in
theorem auCpaM5_xInit_le {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaM5R2 S b w hw0).init (.cons () .nil) ≤ 1000000000 := by
  intro hw0
  obtain ⟨hFix0, hMk0, hDom0, hW0⟩ := cpaM5BaseParams_bounds (S := S) (b := b) (c0 := 0) (c1 := 0) hq_cap
  have hByte0 : B_byte0.eval (cpaM5BaseParams S b q_cap 0 0) ≤ B0_worst := by
    dsimp only [B_byte0, Lin10.eval, cpaM5BaseParams, B0_worst]; omega
  obtain ⟨hS0, hQ0⟩ := m5CpaInit_sites_qfit hSide hq_cap
  have hMain := exactX_cpaCanon_le_bound (B_arg := B0_worst) (B_ad := B0_worst) hw0 hSide.1.2
    cwStep (fun _ _ => le_rfl) (cpaM5KindInitHC S b) (.cons () .nil)
    (fun {_ _} e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW0 hByte0) e'))
    (fun g x hq => queryArgOK_mono hFix0 hMk0 hDom0 hByte0 hByte0 (.inl g) x hq)
    (m5Cpa_compSum_le_poly S b).1 (m5CpaRaw_queriesInExactB S b).1 hS0 hQ0
  exact hMain.trans (by unfold pM5CpaInit CostPoly.eval; dsimp only; simp only [Nat.zero_mul, Nat.add_zero]; omega)

set_option linter.style.haveILetI false in
theorem auCpaM5_xChDone_le {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (bv : Bool) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaM5R2 S b w hw0).chDone (.cons s (.cons bv .nil)) ≤ 1000000000 := by
  intro hw0
  obtain ⟨hFix0, hMk0, hDom0, hW0⟩ := cpaM5BaseParams_bounds (S := S) (b := b) (c0 := c0) (c1 := c1) hq_cap
  have hByte0 : B_byte0.eval (cpaM5BaseParams S b q_cap c0 c1) ≤ B0_worst := by
    dsimp only [B_byte0, Lin10.eval, cpaM5BaseParams, B0_worst]; omega
  have hAd0 : PqCanonAuthIntReachEval.B_ad_worst.eval (cpaM5BaseParams S b q_cap c0 c1) ≤ Bad_worst := by
    dsimp only [PqCanonAuthIntReachEval.B_ad_worst, Lin10.eval, cpaM5BaseParams, Bad_worst]; omega
  obtain ⟨hS0, hQ0⟩ := m5CpaChDone_sites_qfit hSide hq_cap hc s bv hR
  have hMain := exactX_cpaCanon_le_bound (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2
    cwStep (fun _ _ => le_rfl) cpaM5KindChDoneHC (.cons s (.cons bv .nil))
    (fun {_ _} e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW0 hByte0) e'))
    (fun g x hq => queryArgOK_mono hFix0 hMk0 hDom0 hAd0 hByte0 (.inl g) x hq)
    (m5Cpa_compSum_le_poly S b).2.1 (m5CpaRaw_queriesInExactB S b).2.1 hS0 hQ0
  exact hMain.trans (by unfold pM5CpaChDone CostPoly.eval; dsimp only; simp only [Nat.zero_mul, Nat.add_zero]; omega)

set_option linter.style.haveILetI false in
theorem auCpaM5_xResume_le {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hn20 : n ≤ 2 ^ 20) (hq_cap : q_cap ≤ 2 ^ 20)
    (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (pay : m5CpaPayloadAtomTy.denote) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hR : CpaM5Reach2 S b q_cap c0 c1 s) (hP : CpaM5PayOK S b q_cap c0 c1 pay) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaM5R2 S b w hw0).resume (.cons s (.cons pay (.cons y .nil))) ≤ authM5CpaXR n := by
  intro hw0
  obtain ⟨hFix0, hMk0, hDom0, hW0⟩ := cpaM5BaseParams_bounds (S := S) (b := b) (c0 := c0) (c1 := c1) hq_cap
  have hByte0 : B_byte0.eval (cpaM5BaseParams S b q_cap c0 c1) ≤ B0_worst := by
    dsimp only [B_byte0, Lin10.eval, cpaM5BaseParams, B0_worst]; omega
  have hAd0 : PqCanonAuthIntReachEval.B_ad_worst.eval (cpaM5BaseParams S b q_cap c0 c1) ≤ Bad_worst := by
    dsimp only [PqCanonAuthIntReachEval.B_ad_worst, Lin10.eval, cpaM5BaseParams, Bad_worst]; omega
  obtain ⟨hS0, hQ0⟩ := m5CpaResume_sites_qfit hSide hn20 hq_cap hc s pay y hy hR hP
  have hMain := exactX_cpaCanon_le_bound (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2
    cwStep (fun _ _ => le_rfl) (cpaM5KindResumeHC S) (.cons s (.cons pay (.cons y .nil)))
    (fun {_ _} e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW0 hByte0) e'))
    (fun g x hq => queryArgOK_mono hFix0 hMk0 hDom0 hAd0 hByte0 (.inl g) x hq)
    (m5Cpa_compSum_le_poly S b).2.2.1 (m5CpaRaw_queriesInExactB S b).2.2.1 hS0 hQ0
  exact hMain.trans (by
    unfold pM5CpaResume CostPoly.eval authM5CpaXR; dsimp only
    simp only [Nat.zero_mul, Nat.add_zero]; omega)

set_option linter.style.haveILetI false in
theorem auCpaM5_xFin_le {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hn20 : n ≤ 2 ^ 20) (hq_cap : q_cap ≤ 2 ^ 20)
    (hc : c0 + c1 ≤ 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (bv : Bool) (y : Option Bytes)
    (hy : ((cpaWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
    (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaM5R2 S b w hw0).finish (.cons s (.cons bv (.cons y .nil))) ≤ authM5CpaXF b n := by
  intro hw0
  obtain ⟨hFix0, hMk0, hDom0, hW0⟩ := cpaM5BaseParams_bounds (S := S) (b := b) (c0 := c0) (c1 := c1) hq_cap
  have hPendE : B_pend_expr.eval (cpaM5BaseParams S b q_cap c0 c1) ≤ B0_fin := by
    dsimp only [B_pend_expr, Lin10.eval, cpaM5BaseParams, B0_fin]; omega
  have hPendA : B_pend_arg.eval (cpaM5BaseParams S b q_cap c0 c1) ≤ Bpend_arg_max := by
    dsimp only [B_pend_arg, Lin10.eval, cpaM5BaseParams, Bpend_arg_max]; omega
  obtain ⟨hS0, hQ0⟩ := m5CpaFin_sites_qfit hSide hn20 hq_cap hc s bv y hy hR
  have hMain := exactX_cpaCanon_le_bound (B_arg := Bpend_arg_max) (B_ad := B0_fin) hw0 hSide.1.2
    cwFin (fun _ _ => le_rfl) (cpaM5KindFinishHC S (AuthKindFuels.ofBudget S b))
    (.cons s (.cons bv (.cons y .nil)))
    (fun {_ _} e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW0 hPendE) e'))
    (fun g x hq => queryArgOK_mono hFix0 hMk0 hDom0 hPendE hPendA (.inl g) x hq)
    (compSum_cpaFin_le S b) (m5CpaRaw_queriesInExactB S b).2.2.2.1 hS0 hQ0
  refine hMain.trans ?_
  dsimp only [authM5CpaXF]
  set mOn := authKindCounts b 0
  have h1 : 380000000 * (mOn * (mOn + 1)) ≤ 500000000 * (mOn * (mOn + 1)) :=
    Nat.mul_le_mul_right _ (by decide)
  change 380000000 * (mOn * (mOn + 1)) + 1000 ≤
    1000000000 + 500000000 * (mOn * (mOn + 1)) + 60 * ((mOn + 1) * (n + 1))
  omega

set_option linter.style.haveILetI false in
theorem auCpaM5_xPre_le {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hk0_lt : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaM5R2 S b w hw0).handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (9100 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000) := by
  intro hw0
  letI := (auCpaWS w hw0).domCodec; letI := (auCpaWS w hw0).pairCodec
  letI : BitCodec (Σ g : (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).Tag,
    ((reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).dom g).denote) := ‹_›
  letI : BitCodec (Σ q : (Σ g : (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).Tag,
    ((reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).dom g).denote),
    (wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))).Range q) := ‹_›
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have hq1 : 1 ≤ b.q_total := by omega
  have hW : q_cap / 9 ≤ W0_max := by dsimp only [W0_max]; omega
  have hB : 2 * (q_cap / 9) + 1950000 ≤ B0_worst := by dsimp only [B0_worst]; omega
  have hAd : q_cap / 9 + 965000 ≤ Bad_worst := by dsimp only [Bad_worst]; omega
  have hBfix : q_cap / 9 + 30000 ≤ Bfix_max := by dsimp only [Bfix_max]; omega
  have hMk0 : 14563 ≤ Bmk_max := by dsimp only [Bmk_max]; decide
  have hR_step : ∀ {Γ' t'} (e' : Expr pqAtomicOps Γ' t') (ρ' : Env Γ'),
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e' →
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge cwStep e' :=
    fun e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW hB) e')
  have hQ_step := fun g xa hq => queryArgOK_mono hBfix hMk0 hW hAd hB (.inl g) xa hq
  set F := AuthKindFuels.ofBudget S b; let qv := (authCodec S).qenc t
  let Tgt := if (authGame S).kind t = 0 then
    min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (9100 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
    else min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  have hArms := m5CpaHandlePre_arms_sites_qfit hSide hq_cap (le_of_lt hc) s t hlen hR
  obtain ⟨_, _, _, cs1, cs2, cs3, cs4, cs5p, cs6p, _, _, cs7, cs8, cs9, cs10, _, cs12⟩ := m5Cpa_compSum_le_poly S b
  obtain ⟨_, _, _, _, ex1, ex2, ex3, ex4, ex5p, ex6p, _, _, ex7, ex8, ex9, ex10, _, ex12⟩ := m5CpaRaw_queriesInExactB S b
  obtain ⟨_, _, _, pc1, pc2, pc3, pc4, pcSend, pcRecvT, pcRecvF, pc9, pc10, _, pc12⟩ := m5Cpa_poly_certs_ok
  have hCOnLB : 825 * F.K_ro + 8500 * bits F.K_cap ≤ (authM5CpaSplitNums S b).cOn := by
    dsimp only [authM5CpaSplitNums, F]; omega
  have hCOffLB : 4420 * bits F.K_cap + 1750 ≤ (authM5CpaSplitNums S b).cOff := by
    dsimp only [authM5CpaSplitNums, F]; omega
  have hFromLB : ∀ (p : CostPoly), p.cRo ≤ 7507500 → 2 * p.cAvl ≤ 77350000 →
      p.cRo * F.K_ro + p.cAvl * (2 * bits F.K_cap) ≤ 9100 * (authM5CpaSplitNums S b).cOn := by
    intro p hr ha
    have := Nat.mul_le_mul_right F.K_ro hr; have := Nat.mul_le_mul_right (bits F.K_cap) ha
    have : p.cAvl * (2 * bits F.K_cap) = 2 * p.cAvl * bits F.K_cap := by ring
    omega
  have hOnArm : ∀ {argT : Ty pqAtomicSig}
      (cRaw : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
      (p : CostPoly) (x : argT.denote),
      compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst (.inl g) + 30⟩ cRaw ≤ p.eval S F b →
      queriesInExactB (liftPrimToHmC cRaw) = true → checkOnlineArmPolyP p = true →
      p.cRo ≤ 7507500 → 2 * p.cAvl ≤ 77350000 →
      (SitesOK primWorstAns (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e')
          (canonAuthPrimC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll primWorstAns (fun g xa => QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000) (2 * (q_cap / 9) + 1950000) (.inl g) xa)
          (canonAuthPrimC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil)))) →
      (authGame S).kind t = 0 →
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ Tgt := by
    intro argT cRaw p x hcs hex hpc hro havl ⟨hs0, hq0⟩ hk0
    dsimp only [Tgt]; simp only [hk0, ↓reduceIte]
    have hmOn1 : 1 ≤ authKindCounts b 0 := by have := hk0_lt hk0; omega
    dsimp only [checkOnlineArmPolyP] at hpc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
    rcases hpc with ⟨⟨hcI, hcO2⟩, hbnd⟩
    exact (exactX_cpaCanon_le_bound (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
      cRaw _ hR_step hQ_step hcs hex hs0 hq0).trans
      (poly_on_le_cpa_target S b n (authM5CpaSplitNums S b).cOn hq192 hq1 hmOn1 p hcI hcO2
        (hFromLB p hro havl) (by omega) hbnd.2.2.1 (by omega) hbnd.2.2.2.2)
  have hOffArm : ∀ {argT : Ty pqAtomicSig}
      (cRaw : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q] m5CpaPreAtomHTy)
      (p : CostPoly) (x : argT.denote),
      compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst (.inl g) + 30⟩ cRaw ≤ p.eval S F b →
      queriesInExactB (liftPrimToHmC cRaw) = true → checkOfflineArmPolyP p = true →
      (SitesOK primWorstAns (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e')
          (canonAuthPrimC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll primWorstAns (fun g xa => QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000) (2 * (q_cap / 9) + 1950000) (.inl g) xa)
          (canonAuthPrimC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil)))) →
      (authGame S).kind t ≠ 0 →
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ Tgt := by
    intro argT cRaw p x hcs hex hpc ⟨hs0, hq0⟩ hkn
    dsimp only [Tgt]; simp only [hkn, ↓reduceIte]
    dsimp only [checkOfflineArmPolyP] at hpc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
    rcases hpc with ⟨⟨⟨⟨⟨⟨hcOn, hcDh⟩, hcSess⟩, hcRo⟩, hcI⟩, hcO2⟩, hbnd⟩
    exact (exactX_cpaCanon_le_bound (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
      cRaw _ hR_step hQ_step hcs hex hs0 hq0).trans
      (offline_poly_le_cpa_target hSide hq1 (authM5CpaSplitNums S b).cOff hCOffLB p hcOn hcDh hcSess hcRo hcI hcO2 hbnd)
  have hKindArm := authQenc_arm_kind S t
  rw [m5Cpa_reSampHandlePre_eq_dispatch S b w hw0]
  exact exactX_dispatchAuthQ_v1 (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
    (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) _ _ _ _ _ _ _ _ _ _ _ _ s qv
    (fun u hu => hOnArm (cpaM5WrapInlH (cpaM5Arm1 S F)) pM5Base1 u ((compSum_wrapInl _).trans_le cs1) (queriesInExactB_wrapInl _ ex1) pc1 (by decide) (by decide) (hArms.1 u hu) (hKindArm.1 u hu))
    (fun u hu => hOnArm (cpaM5WrapInlH (cpaM5Arm2 S F)) pM5Base2 u ((compSum_wrapInl _).trans_le cs2) (queriesInExactB_wrapInl _ ex2) pc2 (by decide) (by decide) (hArms.2.1 u hu) (hKindArm.2.1 u hu))
    (fun x hx => hOnArm (cpaM5WrapInlH (cpaM5Arm3 S F)) pM5Base3 x ((compSum_wrapInl _).trans_le cs3) (queriesInExactB_wrapInl _ ex3) pc3 (by decide) (by decide) (hArms.2.2.1 x hx) (hKindArm.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5WrapInlH (cpaM5Arm4 S F)) pM5Base4 x ((compSum_wrapInl _).trans_le cs4) (queriesInExactB_wrapInl _ ex4) pc4 (by decide) (by decide) (hArms.2.2.2.1 x hx) (hKindArm.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5Arm5Pre S F) pM5CpaSend x cs5p ex5p pcSend (by decide) (by decide) (hArms.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5Arm6Pre S F) pM5CpaSend x cs6p ex6p pcSend (by decide) (by decide) (hArms.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5WrapInlH (cpaM5Arm7 S F)) pM5CpaRecvT x ((compSum_wrapInl _).trans_le cs7) (queriesInExactB_wrapInl _ ex7) pcRecvT (by decide) (by decide) (hArms.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5WrapInlH (cpaM5Arm8 S F)) pM5CpaRecvF x ((compSum_wrapInl _).trans_le cs8) (queriesInExactB_wrapInl _ ex8) pcRecvF (by decide) (by decide) (hArms.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOffArm (cpaM5WrapInlH (cpaM5Arm9 S F)) pArm9 x ((compSum_wrapInl _).trans_le cs9) (queriesInExactB_wrapInl _ ex9) pc9 (hArms.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOffArm (cpaM5WrapInlH (cpaM5Arm10 S F)) pArm10 x ((compSum_wrapInl _).trans_le cs10) (queriesInExactB_wrapInl _ ex10) pc10 (hArms.2.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun _ _ => Nat.zero_le _)
    (fun x hx => hOnArm (cpaM5WrapInlH (cpaM5Arm12 S)) pM5Base12 x ((compSum_wrapInl _).trans_le cs12) (queriesInExactB_wrapInl _ ex12) pc12 (by decide) (by decide) (hArms.2.2.2.2.2.2.2.2.2.2.2 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.2.2 x hx))

set_option linter.style.haveILetI false in
theorem auCpaM5_xPost_le {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < 2 * b.q_total)
    (s : m5CpaShadowStHTy.denote) (t : AuthQuery S) (hk0_lt : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : CpaM5Reach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonAuCpaM5R2 S b w hw0).handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (9100 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000) := by
  intro hw0
  letI := (auCpaWS w hw0).domCodec; letI := (auCpaWS w hw0).pairCodec
  letI : BitCodec (Σ g : (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).Tag,
    ((reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).dom g).denote) := ‹_›
  letI : BitCodec (Σ q : (Σ g : (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).Tag,
    ((reSampI pqAuthPrimIface (pqBaseSampFn w hw0)).dom g).denote),
    (wireSpec (reSampI pqAuthPrimIface (pqBaseSampFn w hw0))).Range q) := ‹_›
  have hq192 := q_total_le_two_pow_192_of_ramWidthOK hSide.1 hSide.2.2.2
  have hq1 : 1 ≤ b.q_total := by omega
  have hW : q_cap / 9 ≤ W0_max := by dsimp only [W0_max]; omega
  have hB : 2 * (q_cap / 9) + 1950000 ≤ B0_worst := by dsimp only [B0_worst]; omega
  have hAd : q_cap / 9 + 965000 ≤ Bad_worst := by dsimp only [Bad_worst]; omega
  have hBfix : q_cap / 9 + 30000 ≤ Bfix_max := by dsimp only [Bfix_max]; omega
  have hMk0 : 14563 ≤ Bmk_max := by dsimp only [Bmk_max]; decide
  have hR_step : ∀ {Γ' t'} (e' : Expr pqAtomicOps Γ' t') (ρ' : Env Γ'),
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e' →
      exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge cwStep e' :=
    fun e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW hB) e')
  have hQ_step := fun g xa hq => queryArgOK_mono hBfix hMk0 hW hAd hB (.inl g) xa hq
  set F := AuthKindFuels.ofBudget S b; let qv := (authCodec S).qenc t
  let Tgt := if (authGame S).kind t = 0 then
    min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (9100 * (authM5CpaSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
    else min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (10000 * (authM5CpaSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  have hArms := m5CpaHandlePost_arms_sites_qfit hSide hq_cap (le_of_lt hc) s t hlen hR
  obtain ⟨_, _, _, cs1, cs2, cs3, cs4, _, _, cs5q, cs6q, cs7, cs8, cs9, cs10, cs11, cs12⟩ := m5Cpa_compSum_le_poly S b
  obtain ⟨_, _, _, _, ex1, ex2, ex3, ex4, _, _, ex5q, ex6q, ex7, ex8, ex9, ex10, ex11, ex12⟩ := m5CpaRaw_queriesInExactB S b
  obtain ⟨_, _, _, pc1, pc2, pc3, pc4, pcSend, pcRecvT, pcRecvF, pc9, pc10, pc11, pc12⟩ := m5Cpa_poly_certs_ok
  have hCOnLB : 825 * F.K_ro + 8500 * bits F.K_cap ≤ (authM5CpaSplitNums S b).cOn := by
    dsimp only [authM5CpaSplitNums, F]; omega
  have hCOffLB : 4420 * bits F.K_cap + 1750 ≤ (authM5CpaSplitNums S b).cOff := by
    dsimp only [authM5CpaSplitNums, F]; omega
  have hFromLB : ∀ (p : CostPoly), p.cRo ≤ 7507500 → 2 * p.cAvl ≤ 77350000 →
      p.cRo * F.K_ro + p.cAvl * (2 * bits F.K_cap) ≤ 9100 * (authM5CpaSplitNums S b).cOn := by
    intro p hr ha
    have := Nat.mul_le_mul_right F.K_ro hr; have := Nat.mul_le_mul_right (bits F.K_cap) ha
    have : p.cAvl * (2 * bits F.K_cap) = 2 * p.cAvl * bits F.K_cap := by ring
    omega
  have hOnArm : ∀ {argT : Ty pqAtomicSig}
      (cRaw : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
      (p : CostPoly) (x : argT.denote),
      compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst (.inl g) + 30⟩ cRaw ≤ p.eval S F b →
      queriesInExactB (liftPrimToHmC cRaw) = true → checkOnlineArmPolyP p = true →
      p.cRo ≤ 7507500 → 2 * p.cAvl ≤ 77350000 →
      (SitesOK primWorstAns (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e')
          (canonAuthPrimC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll primWorstAns (fun g xa => QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000) (2 * (q_cap / 9) + 1950000) (.inl g) xa)
          (canonAuthPrimC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil)))) →
      (authGame S).kind t = 0 →
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ Tgt := by
    intro argT cRaw p x hcs hex hpc hro havl ⟨hs0, hq0⟩ hk0
    dsimp only [Tgt]; simp only [hk0, ↓reduceIte]
    have hmOn1 : 1 ≤ authKindCounts b 0 := by have := hk0_lt hk0; omega
    dsimp only [checkOnlineArmPolyP] at hpc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
    rcases hpc with ⟨⟨hcI, hcO2⟩, hbnd⟩
    exact (exactX_cpaCanon_le_bound (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
      cRaw _ hR_step hQ_step hcs hex hs0 hq0).trans
      (poly_on_le_cpa_target S b n (authM5CpaSplitNums S b).cOn hq192 hq1 hmOn1 p hcI hcO2
        (hFromLB p hro havl) (by omega) hbnd.2.2.1 (by omega) hbnd.2.2.2.2)
  have hOffArm : ∀ {argT : Ty pqAtomicSig}
      (cRaw : Comp pqAtomicOps pqAuthPrimIface [argT, m5CpaShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R m5CpaShadowStHTy))
      (p : CostPoly) (x : argT.denote),
      compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst (.inl g) + 30⟩ cRaw ≤ p.eval S F b →
      queriesInExactB (liftPrimToHmC cRaw) = true → checkOfflineArmPolyP p = true →
      (SitesOK primWorstAns (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e')
          (canonAuthPrimC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll primWorstAns (fun g xa => QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000) (2 * (q_cap / 9) + 1950000) (.inl g) xa)
          (canonAuthPrimC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil)))) →
      (authGame S).kind t ≠ 0 →
      exactX (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths cRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ Tgt := by
    intro argT cRaw p x hcs hex hpc ⟨hs0, hq0⟩ hkn
    dsimp only [Tgt]; simp only [hkn, ↓reduceIte]
    dsimp only [checkOfflineArmPolyP] at hpc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
    rcases hpc with ⟨⟨⟨⟨⟨⟨hcOn, hcDh⟩, hcSess⟩, hcRo⟩, hcI⟩, hcO2⟩, hbnd⟩
    exact (exactX_cpaCanon_le_bound (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
      cRaw _ hR_step hQ_step hcs hex hs0 hq0).trans
      (offline_poly_le_cpa_target hSide hq1 (authM5CpaSplitNums S b).cOff hCOffLB p hcOn hcDh hcSess hcRo hcI hcO2 hbnd)
  have hKindArm := authQenc_arm_kind S t
  rw [m5Cpa_reSampHandlePost_eq_dispatch S b w hw0]
  exact exactX_dispatchAuthQ_v1 (I := reSampI pqAuthPrimIface (pqBaseSampFn w hw0))
    (auCpaAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) _ _ _ _ _ _ _ _ _ _ _ _ s qv
    (fun u hu => hOnArm (cpaM5Arm1 S F) pM5Base1 u cs1 ex1 pc1 (by decide) (by decide) (hArms.1 u hu) (hKindArm.1 u hu))
    (fun u hu => hOnArm (cpaM5Arm2 S F) pM5Base2 u cs2 ex2 pc2 (by decide) (by decide) (hArms.2.1 u hu) (hKindArm.2.1 u hu))
    (fun x hx => hOnArm (cpaM5Arm3 S F) pM5Base3 x cs3 ex3 pc3 (by decide) (by decide) (hArms.2.2.1 x hx) (hKindArm.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5Arm4 S F) pM5Base4 x cs4 ex4 pc4 (by decide) (by decide) (hArms.2.2.2.1 x hx) (hKindArm.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5Arm5Post S F) pM5CpaSend x cs5q ex5q pcSend (by decide) (by decide) (hArms.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5Arm6Post S F) pM5CpaSend x cs6q ex6q pcSend (by decide) (by decide) (hArms.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5Arm7 S F) pM5CpaRecvT x cs7 ex7 pcRecvT (by decide) (by decide) (hArms.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5Arm8 S F) pM5CpaRecvF x cs8 ex8 pcRecvF (by decide) (by decide) (hArms.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOffArm (cpaM5Arm9 S F) pArm9 x cs9 ex9 pc9 (hArms.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOffArm (cpaM5Arm10 S F) pArm10 x cs10 ex10 pc10 (hArms.2.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5Arm11 S) pArm11 x cs11 ex11 pc11 (by decide) (by decide) (hArms.2.2.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (cpaM5Arm12 S) pM5Base12 x cs12 ex12 pc12 (by decide) (by decide) (hArms.2.2.2.2.2.2.2.2.2.2.2 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.2.2 x hx))

/-- Closed Regime-A & Regime-B `AuCpaM5DynReachG` instance for Audit-M5 `Auth.cpa`. -/
def auCpaM5DynReachG (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hn20 : n ≤ 2 ^ 20) (hq_cap : q_cap ≤ 2 ^ 20) :
    AuCpaM5DynReachG S b (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) AuCpaShortDom0 q_cap hSide :=
  auCpaM5DynReachG_of_exactX S b hSide hn20 hq_cap
    (auCpaM5_xInit_le hSide hq_cap)
    (fun _ _ hc hk0_lt _ hlen hR => auCpaM5_xPre_le hSide hq_cap hc _ _ hk0_lt hlen hR)
    (fun bv _ _ hc hR => auCpaM5_xChDone_le hSide hq_cap hc _ bv hR)
    (fun y _ _ hc hy hR hP => auCpaM5_xResume_le hSide hn20 hq_cap (le_of_lt hc) _ _ y hy hR hP)
    (fun _ _ hc hk0_lt _ hlen hR => auCpaM5_xPost_le hSide hq_cap hc _ _ hk0_lt hlen hR)
    (fun bv y _ _ hc hy hR => auCpaM5_xFin_le hSide hn20 hq_cap hc _ bv y hy hR)

/-- Closed headline `AuCpaM5DynReach` instance under `UnboundedAuthSide S b w n`. -/
def auCpaM5DynReach (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    AuCpaM5DynReach S b hs :=
  auCpaM5DynReach_of_exactX S b hs
    (auCpaM5_xInit_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1)
    (fun _ _ hc hk0_lt _ hlen hR => auCpaM5_xPre_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ _ hk0_lt hlen hR)
    (fun bv _ _ hc hR => auCpaM5_xChDone_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ bv hR)
    (fun y _ _ hc hy hR hP => auCpaM5_xResume_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hs.2.2.1 (le_of_lt hc) _ _ y hy hR hP)
    (fun _ _ hc hk0_lt _ hlen hR => auCpaM5_xPost_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ _ hk0_lt hlen hR)
    (fun bv y _ _ hc hy hR => auCpaM5_xFin_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hs.2.2.1 hc _ bv y hy hR)

/-- Exposes `(auCpaM5DynReach S b hs).Reach2 = CpaM5Reach2 S b n`. -/
theorem auCpaM5DynReach_reach2 (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) :
    (auCpaM5DynReach S b hs).Reach2 = CpaM5Reach2 S b n := by
  unfold auCpaM5DynReach
  exact Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaDynGlue.auCpaM5DynReach_of_exactX_reach2
    S b hs
    (auCpaM5_xInit_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1)
    (fun _ _ hc hk0_lt _ hlen hR => auCpaM5_xPre_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ _ hk0_lt hlen hR)
    (fun bv _ _ hc hR => auCpaM5_xChDone_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ bv hR)
    (fun y _ _ hc hy hR hP => auCpaM5_xResume_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hs.2.2.1 (le_of_lt hc) _ _ y hy hR hP)
    (fun _ _ hc hk0_lt _ hlen hR => auCpaM5_xPost_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ _ hk0_lt hlen hR)
    (fun bv y _ _ hc hy hR => auCpaM5_xFin_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hs.2.2.1 hc _ bv y hy hR)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaExactX
