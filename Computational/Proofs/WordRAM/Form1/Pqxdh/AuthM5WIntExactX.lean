/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynGlue -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactXSkel -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Native.PqQuerySer

/-!
# Dynamic `exactX` Closure & `AuHmM5DynReach` Instances for Audit-M5 `Auth.int` (`AuthM5WIntExactX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
Closes `auHmM5_xInit_le`, `auHmM5_xStep_le`, `auHmM5_xFin_le`, and exports the closed
dynamic reachability certificates `auHmM5DynReachG` and `auHmM5DynReach`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface PB Ty Var atomicPureOps bits foldML iterM
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ emptyRoBothAvlE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (RSM5
  authM5AtomicTy authM5StateTy syncM5ShadowRespC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt (intArmStateTy
  m5IntBaseArmC prfHmacM5FinishC prfHmacM5InitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH (intShadowStHTy
  m5IntRecvArmHC m5IntSendArmHC prfHmacM5FinishHC prfHmacM5InitHC prfHmacM5_1KeyKindProgH)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WCpaIntBase (authM5IntSplitNums authM5IntXF
  canonAuIntM5R)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynCaps (avlHeightCap_K_cap_le_400)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntDynGlue (AuHmM5DynReach AuHmM5DynReachG
  auHmM5DynReachG_of_exactX auHmM5DynReach_of_exactX m5IntFin_sites_qfit
  m5IntHandle_arms_sites_qfit m5IntInit_sites_qfit m5Int_reSampHandle_eq_dispatch)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactXSkel (compSum_liftM5Comp1_tlPrfHmac
  compSum_liftM5PrimChal1_tlPrfHmac compSum_roM5ShadowArmC_le compSum_roRootM5ShadowArmC_le
  compSum_syncM5ShadowRespC_le costPolyEqB costPolyEqB_sound m5BaseWrap m5Base_legSym_ok
  m5Int_legSym_ok m5Int_poly_certs_ok opCharge_addNonB2IfSBAtomicE_zero pM5Base1 pM5Base12
  pM5Base2 pM5Base3 pM5Base4 pM5IntArm5 pM5IntArm6 pM5IntArm7 pM5IntArm8 pM5IntFin pM5IntInit
  rM5Base1 rM5Base12 rM5Base2 rM5Base3 rM5Base4 rM5IntFin rM5IntInit rM5IntRecvF rM5IntRecvT
  rM5IntSendF rM5IntSendT skel_m5Base1 skel_m5Base12 skel_m5Base2 skel_m5Base3 skel_m5Base4
  skel_m5IntFin skel_m5IntInit skel_m5IntRecvF skel_m5IntRecvT skel_m5IntSendF skel_m5IntSendT
  symM5Base1 symM5Base12 symM5Base2 symM5Base3 symM5Base4 symM5IntFin symM5IntInit symM5IntRecvF
  symM5IntRecvT symM5IntSendF symM5IntSendT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntReach (IntM5Reach2 intM5BaseParams
  m5IntArm1 m5IntArm10 m5IntArm11 m5IntArm12 m5IntArm2 m5IntArm3 m5IntArm4 m5IntArm5 m5IntArm6
  m5IntArm7 m5IntArm8 m5IntArm9)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfHmacC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthHmDomShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthArmLeaves (auHmWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynCaps (hmWorstAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntDynGlue (authQenc_arm_kind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase (B0_fin B0_worst Bad_worst
  Bfix_max Bmk_max Bpend_arg_max CostPoly FuelTag LegSkel LegSym W0_max checkFinPolyP
  checkOfflineArmPolyP checkOnlineArmPolyP compSum_canonPrfHmacC_le compSum_mapComp_tlPrfHmac
  compSum_shadowArmC compSum_shadowBindC compSum_shadowFstC compSum_shadowInitC_nil cwFin cwStep
  evalLegSym evalSymPoly_sound instLoops_evalK_eq_eval pArm10 pArm11 pArm9 pSyncAvl qWt
  queriesInExactB queryArgOK_mono queryX_le_qWt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachEval (B_byte0 Lin10 cwTightB
  tyMaxWords)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReachSound (QueryArgOK compQFitAll
  exactX_le_compSumR_qfit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (B_dom0 B_pend_arg B_pend_expr)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntSim (AuHmShortDom AuIntSide auHmAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (q_total_le_two_pow_192_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfHmacCapG pqECNatPrfHmacG
  pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (gsupp_bind_congr_sub
  gsupp_reSampC_eq_of_deq mem_gsupp_pure_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqPrfHmacQuerySer)

/-! ## §1. `queriesInExactB` and `m5Int_compSum_le_poly` -/

theorem m5IntRaw_queriesInExactB (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    queriesInExactB (prfHmacM5_1KeyKindProgH S b).init = true ∧
    queriesInExactB (prfHmacM5FinishHC F) = true ∧
    queriesInExactB (m5IntArm1 S F) = true ∧
    queriesInExactB (m5IntArm2 S F) = true ∧
    queriesInExactB (m5IntArm3 S F) = true ∧
    queriesInExactB (m5IntArm4 S F) = true ∧
    queriesInExactB (m5IntArm5 S F) = true ∧
    queriesInExactB (m5IntArm6 S F) = true ∧
    queriesInExactB (m5IntArm7 S F) = true ∧
    queriesInExactB (m5IntArm8 S F) = true ∧
    queriesInExactB (m5IntArm9 S F) = true ∧
    queriesInExactB (m5IntArm10 S F) = true ∧
    queriesInExactB (m5IntArm11 S) = true ∧
    queriesInExactB (m5IntArm12 S) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (as_aux_lemma => kernel_rfl)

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

private theorem compSum_m5IntBaseArm_le (S : Setup) (b : QueryBudget) {arg : PT}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authM5StateTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSM5)
    (sym : LegSym) (r : Bool × CostPoly) (p : CostPoly)
    (hr : evalLegSym cwStep B0_worst Bad_worst sym = r)
    (hSkel : _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.primSkelC
        (m5BaseWrap step) =
      sym.instLoops (FuelTag.evalK S (AuthKindFuels.ofBudget S b).K_on
        (AuthKindFuels.ofBudget S b).K_ro))
    (hCert : (sym.usesOnlyEvalK && r.1 && costPolyEqB r.2 p) = true) :
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (shadowArmC (sh := shA) (Γ := [(authCodec S).Q]) (m5IntBaseArmC S step)) ≤
      p.eval S (AuthKindFuels.ofBudget S b) b := by
  obtain ⟨u, hOk, hp⟩ := extract_cert hCert
  rw [← hp, compSum_shadowArmC]
  dsimp only [m5IntBaseArmC, compSum]
  rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ rfl rfl) rfl),
      Nat.add_zero]
  refine (compSum_liftM5PrimChal1_tlPrfHmac (m5BaseWrap step) _
    (opCharge_pair_zero _ _ rfl rfl)).trans_le ?_
  rw [trans_instLoops_evalK S b sym u hSkel, ← hr]
  exact evalLegSym_sound cwStep B0_worst Bad_worst S b sym (hr ▸ hOk)

theorem m5Int_compSum_le_poly (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    let swI : Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW pqAtomicOps pqPrfHmacIface :=
      ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst B0_worst g + 30⟩
    let swF : Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW pqAtomicOps pqPrfHmacIface :=
      ⟨opCharge cwFin, fun _ => 6, fun g => qWt Bpend_arg_max B0_fin g + 30⟩
    let swS : Computational.Proofs.ReductionDsl.CostAlg.CompSites.SiteW pqAtomicOps pqPrfHmacIface :=
      ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
    compSum swI (prfHmacM5_1KeyKindProgH S b).init ≤ pM5IntInit.eval S F b ∧
    compSum swF (prfHmacM5FinishHC F) ≤ pM5IntFin.eval S F b ∧
    compSum swS (m5IntArm1 S F) ≤ pM5Base1.eval S F b ∧
    compSum swS (m5IntArm2 S F) ≤ pM5Base2.eval S F b ∧
    compSum swS (m5IntArm3 S F) ≤ pM5Base3.eval S F b ∧
    compSum swS (m5IntArm4 S F) ≤ pM5Base4.eval S F b ∧
    compSum swS (m5IntArm5 S F) ≤ pM5IntArm5.eval S F b ∧
    compSum swS (m5IntArm6 S F) ≤ pM5IntArm6.eval S F b ∧
    compSum swS (m5IntArm7 S F) ≤ pM5IntArm7.eval S F b ∧
    compSum swS (m5IntArm8 S F) ≤ pM5IntArm8.eval S F b ∧
    compSum swS (m5IntArm9 S F) ≤ pArm9.eval S F b ∧
    compSum swS (m5IntArm10 S F) ≤ pArm10.eval S F b ∧
    compSum swS (m5IntArm11 S) ≤ pArm11.eval S F b ∧
    compSum swS (m5IntArm12 S) ≤ pM5Base12.eval S F b := by
  intro F swI swF swS
  obtain ⟨hb1, hb2, hb3, hb4, hb12⟩ := m5Base_legSym_ok
  obtain ⟨hiI, hiF, hi5, hi6, hi7, hi8⟩ := m5Int_legSym_ok
  have hInit : compSum swI (prfHmacM5_1KeyKindProgH S b).init ≤ pM5IntInit.eval S F b := by
    obtain ⟨u, hOk, hp⟩ := extract_cert hiI
    rw [← hp, CostPoly.eval_add, eval_constShape]
    dsimp only [prfHmacM5_1KeyKindProgH, prfHmacM5InitHC, swI]
    rw [compSum_shadowInitC_nil]
    dsimp only [prfHmacM5InitC, compSum]
    rw [compSum_mapComp_tlPrfHmac, trans_instLoops_evalK S b symM5IntInit u
        (skel_m5IntInit S b F.K_on F.K_ro)]
    have hLeg := evalLegSym_sound cwStep B0_worst B0_worst S b symM5IntInit hOk
    have hRet : opCharge cwStep
        (Expr.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0))
          (emptyRoBothAvlE (Γ := [.prod .unit (.prod authM5AtomicTy (embedTy intArmStateTy)), .unit])))
          (.snd (.snd .v0)))) =
        opCharge cwStep (emptyRoBothAvlE (Γ := [.prod .unit (.prod authM5AtomicTy (embedTy intArmStateTy)), .unit])) := by
      dsimp only [opCharge, Expr.v0]; omega
    rw [hRet]
    exact Nat.add_le_add_right hLeg _
  have hFin : compSum swF (prfHmacM5FinishHC F) ≤ pM5IntFin.eval S F b := by
    obtain ⟨u, hOk, hp⟩ := extract_cert hiF
    rw [← hp]
    dsimp only [prfHmacM5FinishHC, prfHmacM5FinishC, swF]
    refine (compSum_shadowFstC _).trans_le ?_
    refine (compSum_liftM5Comp1_tlPrfHmac _ _ rfl).trans_le ?_
    rw [trans_instLoops_evalK S b symM5IntFin u (skel_m5IntFin S F.K_on F.K_ro)]
    exact evalLegSym_sound cwFin Bpend_arg_max B0_fin S b symM5IntFin hOk
  have hSync : ∀ {argT : Ty pqAtomicSig}, compSum swS
      (Comp.bind
        (syncM5ShadowRespC (I := pqPrfHmacIface)
          (Γ := [embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.RSIntArm,
            argT, Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KInt.intShadowStTy,
            (authCodec S).Q])
          F.K_cap (.fst .v0) (.snd (.fst .v2)))
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))) ≤ pSyncAvl.eval S F b := by
    intro argT
    dsimp only [compSum, swS]
    rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ rfl rfl), Nat.add_zero]
    exact (compSum_syncM5ShadowRespC_le cwStep F.K_cap _ _ rfl rfl).trans
      (eval_syncShape S F b _ _)
  have hSend : ∀ (opk : Bool) (sym : LegSym) (r : Bool × CostPoly) (p : CostPoly),
      evalLegSym cwStep B0_worst Bad_worst sym = r →
      _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.legSkelC
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH.m5IntSendHC S F opk) =
        sym.instLoops (FuelTag.evalK S F.K_on F.K_ro) →
      (sym.usesOnlyEvalK && r.1 && costPolyEqB (r.2.add pSyncAvl) p) = true →
      compSum swS (m5IntSendArmHC S F opk) ≤ p.eval S F b := by
    intro opk sym r p hr hSkel hCert
    obtain ⟨u, hOk, hp⟩ := extract_cert hCert
    rw [← hp, CostPoly.eval_add]
    dsimp only [m5IntSendArmHC, swS]
    refine (compSum_shadowBindC _ _).trans_le ?_
    refine Nat.add_le_add ?_ hSync
    refine (compSum_liftM5Comp1_tlPrfHmac _ _
      (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ rfl rfl) rfl) rfl)).trans_le ?_
    rw [trans_instLoops_evalK S b sym u hSkel, ← hr]
    exact evalLegSym_sound cwStep B0_worst Bad_worst S b sym (hr ▸ hOk)
  have hRecv : ∀ (opk : Bool) (sym : LegSym) (r : Bool × CostPoly) (p : CostPoly),
      evalLegSym cwStep B0_worst Bad_worst sym = r →
      _root_.Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase.legSkelC
        (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KIntH.m5IntRecvHC S F opk) =
        sym.instLoops (FuelTag.evalK S F.K_on F.K_ro) →
      (sym.usesOnlyEvalK && r.1 && costPolyEqB (r.2.add pSyncAvl) p) = true →
      compSum swS (m5IntRecvArmHC S F opk) ≤ p.eval S F b := by
    intro opk sym r p hr hSkel hCert
    obtain ⟨u, hOk, hp⟩ := extract_cert hCert
    rw [← hp, CostPoly.eval_add]
    dsimp only [m5IntRecvArmHC, swS]
    refine (compSum_shadowBindC _ _).trans_le ?_
    refine Nat.add_le_add ?_ hSync
    dsimp only [compSum]
    rw [opCharge_pair_zero _ _ rfl rfl, Nat.add_zero]
    refine (compSum_liftM5Comp1_tlPrfHmac _ _
      (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ (opCharge_pair_zero _ _ rfl rfl) rfl) rfl)).trans_le ?_
    rw [trans_instLoops_evalK S b sym u hSkel, ← hr]
    exact evalLegSym_sound cwStep B0_worst Bad_worst S b sym (hr ▸ hOk)
  have hArm9 : compSum swS (m5IntArm9 S F) ≤ pArm9.eval S F b := by
    dsimp only [m5IntArm9, swS]
    rw [compSum_shadowArmC]
    dsimp only [compSum]
    rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ rfl rfl), Nat.add_zero]
    exact (compSum_roM5ShadowArmC_le cwStep F.K_cap _ _ rfl rfl).trans
      (eval_syncShape S F b _ _)
  have hArm10 : compSum swS (m5IntArm10 S F) ≤ pArm10.eval S F b := by
    dsimp only [m5IntArm10, swS]
    rw [compSum_shadowArmC]
    dsimp only [compSum]
    rw [opCharge_pair_zero _ _ rfl
          (opCharge_pair_zero _ _ rfl (opCharge_addNonB2IfSBAtomicE_zero cwStep _ _ rfl rfl)),
        Nat.add_zero]
    exact (compSum_roRootM5ShadowArmC_le cwStep F.K_cap _ _ rfl rfl).trans
      (eval_syncShape S F b _ _)
  have hArm11 : compSum swS (m5IntArm11 S) ≤ pArm11.eval S F b := by
    dsimp only [m5IntArm11, compSum, swS, aNoneAtomicE, opCharge, Expr.v1]
    exact Nat.zero_le _
  exact ⟨hInit, hFin,
    compSum_m5IntBaseArm_le S b _ symM5Base1 rM5Base1 pM5Base1 rfl (skel_m5Base1 S F.K_on F.K_ro) hb1,
    compSum_m5IntBaseArm_le S b _ symM5Base2 rM5Base2 pM5Base2 rfl (skel_m5Base2 S F.K_on F.K_ro) hb2,
    compSum_m5IntBaseArm_le S b _ symM5Base3 rM5Base3 pM5Base3 rfl (skel_m5Base3 S F.K_on F.K_ro) hb3,
    compSum_m5IntBaseArm_le S b _ symM5Base4 rM5Base4 pM5Base4 rfl (skel_m5Base4 S F.K_on F.K_ro) hb4,
    hSend true symM5IntSendT rM5IntSendT pM5IntArm5 rfl
      (skel_m5IntSendT S F.M_on F.M_off F.M_dh F.M_sess F.K_on F.K_on1 F.K_ro F.K_cap) hi5,
    hSend false symM5IntSendF rM5IntSendF pM5IntArm6 rfl
      (skel_m5IntSendF S F.M_on F.M_off F.M_dh F.M_sess F.K_on F.K_on1 F.K_ro F.K_cap) hi6,
    hRecv true symM5IntRecvT rM5IntRecvT pM5IntArm7 rfl
      (skel_m5IntRecvT S F.M_on F.M_off F.M_dh F.M_sess F.K_on F.K_on1 F.K_ro F.K_cap) hi7,
    hRecv false symM5IntRecvF rM5IntRecvF pM5IntArm8 rfl
      (skel_m5IntRecvF S F.M_on F.M_off F.M_dh F.M_sess F.K_on F.K_on1 F.K_ro F.K_cap) hi8,
    hArm9, hArm10, hArm11,
    compSum_m5IntBaseArm_le S b _ symM5Base12 rM5Base12 pM5Base12 rfl (skel_m5Base12 S F.K_on F.K_ro) hb12⟩

/-! ## §2. `reSampC` Transport, `dispatchAuthQ` Router, & Polynomial Bounds -/

section ReSampTransport

private theorem gsupp_foldML_sub {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface pqAtomicSig T₁} {I₂ : Iface pqAtomicSig T₂} (A₁ : AnsPred I₁) (A₂ : AnsPred I₂)
    {α β : Type} {f₁ : α → β → OracleComp (unifSpec + wireSpec I₁) β}
    {f₂ : α → β → OracleComp (unifSpec + wireSpec I₂) β}
    (hf : ∀ x acc, gsupp I₁ A₁ (f₁ x acc) ⊆ gsupp I₂ A₂ (f₂ x acc)) :
    ∀ (xs : List α) (b : β), gsupp I₁ A₁ (foldML f₁ b xs) ⊆ gsupp I₂ A₂ (foldML f₂ b xs)
  | [], _ => fun _ hy => (mem_gsupp_pure_iff A₂).mpr ((mem_gsupp_pure_iff A₁).mp hy)
  | x :: xs, b => gsupp_bind_congr_sub A₁ A₂ (hf x b) fun b' _ => gsupp_foldML_sub A₁ A₂ hf xs b'

private theorem gsupp_iterM_sub {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface pqAtomicSig T₁} {I₂ : Iface pqAtomicSig T₂} (A₁ : AnsPred I₁) (A₂ : AnsPred I₂)
    {α : Type} {f₁ : α → OracleComp (unifSpec + wireSpec I₁) α}
    {f₂ : α → OracleComp (unifSpec + wireSpec I₂) α}
    (hf : ∀ a, gsupp I₁ A₁ (f₁ a) ⊆ gsupp I₂ A₂ (f₂ a)) :
    ∀ (k : ℕ) (a : α), gsupp I₁ A₁ (iterM f₁ k a) ⊆ gsupp I₂ A₂ (iterM f₂ k a)
  | 0, _ => fun _ hy => (mem_gsupp_pure_iff A₂).mpr ((mem_gsupp_pure_iff A₁).mp hy)
  | k + 1, a => gsupp_bind_congr_sub A₁ A₂ (hf a) fun x _ => gsupp_iterM_sub A₁ A₂ hf k x

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
  (f : SampFn I) (hdeq : ∀ s x, f s x =ᵈ I.smp.samp s x) (A : AnsPred I)
include hdeq

private theorem foldrM_reSamp_eq {α t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (body : Comp pqAtomicOps I (α :: t :: Γ) t) (ρ : Env Γ) (z : t.denote) (xs : List α.denote) :
    gsupp (reSampI I f) A (foldML (fun x acc => wireEval (reSampC f body) (.cons x (.cons acc ρ))) z xs) =
      gsupp I A (foldML (fun x acc => wireEval body (.cons x (.cons acc ρ))) z xs) :=
  Set.Subset.antisymm
    (gsupp_foldML_sub (I₁ := reSampI I f) (I₂ := I) A A (fun x acc => le_of_eq (gsupp_reSampC_eq_of_deq f hdeq A body (.cons x (.cons acc ρ)))) xs z)
    (gsupp_foldML_sub (I₁ := I) (I₂ := reSampI I f) A A (fun x acc => le_of_eq (gsupp_reSampC_eq_of_deq f hdeq A body (.cons x (.cons acc ρ))).symm) xs z)

private theorem iterM_reSamp_eq {t : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (body : Comp pqAtomicOps I (t :: Γ) t) (ρ : Env Γ) (k : Nat) (z : t.denote) :
    gsupp (reSampI I f) A (iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k z) =
      gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) k z) :=
  Set.Subset.antisymm
    (gsupp_iterM_sub (I₁ := reSampI I f) (I₂ := I) A A (fun a => le_of_eq (gsupp_reSampC_eq_of_deq f hdeq A body (.cons a ρ))) k z)
    (gsupp_iterM_sub (I₁ := I) (I₂ := reSampI I f) A A (fun a => le_of_eq (gsupp_reSampC_eq_of_deq f hdeq A body (.cons a ρ)).symm) k z)

theorem sitesOK_reSampC_mono
    {R1 R2 : ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}, Expr pqAtomicOps Γ t → Env Γ → Prop}
    (hR : ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (ρ : Env Γ), R1 e ρ → R2 e ρ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      SitesOK (I := I) A R1 cm ρ → SitesOK (I := reSampI I f) A R2 (reSampC f cm) ρ := by
  intro Γ₀ t₀ cm
  induction cm with
  | ret e | sample _ e | query _ e => exact fun ρ h => hR e ρ h
  | bind c k ihc ihk =>
    intro ρ ⟨hc, hk⟩
    exact ⟨ihc ρ hc, fun x hx => ihk _ (hk x (by rwa [gsupp_reSampC_eq_of_deq f hdeq A c ρ] at hx))⟩
  | ite b _ _ ihc ihd => exact fun ρ ⟨hb, hc, hd⟩ => ⟨hR b ρ hb, fun ht => ihc ρ (hc ht), fun hf => ihd ρ (hd hf)⟩
  | caseOpt e _ _ ihn ihs =>
    intro ρ ⟨he, h⟩; refine ⟨hR e ρ he, ?_⟩
    rcases hval : e.eval ρ with _ | v <;> simp only [hval, Option.elim] at h ⊢
    · exact ihn ρ h
    · exact ihs _ h
  | caseSum e _ _ ihl ihr =>
    intro ρ ⟨he, h⟩; refine ⟨hR e ρ he, ?_⟩
    rcases hval : e.eval ρ with a | b <;> simp only [hval, Sum.elim] at h ⊢
    · exact ihl _ h
    · exact ihr _ h
  | iter _ e body ih =>
    intro ρ ⟨he, hb⟩
    exact ⟨hR e ρ he, fun k hk a ha => ih _ (hb k hk a (by rwa [iterM_reSamp_eq f hdeq A body ρ k (e.eval ρ)] at ha))⟩
  | findM _ l _ ih | anyM _ l _ ih | mapM _ l _ ih => exact fun ρ ⟨hl, hp⟩ => ⟨hR l ρ hl, fun x hx => ih _ (hp x hx)⟩
  | consumeFirstM _ l _ mk ih => exact fun ρ ⟨hl, hp⟩ => ⟨hR l ρ hl, fun x hx => ⟨ih _ (hp x hx).1, hR mk _ (hp x hx).2⟩⟩
  | foldM _ l z body ih =>
    intro ρ ⟨hl, hz, hb⟩
    exact ⟨hR l ρ hl, hR z ρ hz, fun k hk x hx acc hacc =>
      ih _ (hb k hk x hx acc (by rwa [foldrM_reSamp_eq f hdeq A body ρ (z.eval ρ) ((l.eval ρ).take k)] at hacc))⟩

theorem compQFitAll_reSampC_mono
    {Q1 Q2 : ∀ g : I.Tag, (I.dom g).denote → Prop} (hQ : ∀ g x, Q1 g x → Q2 g x) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ),
      compQFitAll (I := I) A Q1 cm ρ → compQFitAll (I := reSampI I f) A Q2 (reSampC f cm) ρ := by
  intro Γ₀ t₀ cm
  induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query g e => exact fun ρ h => hQ g (e.eval ρ) h
  | bind c k ihc ihk =>
    intro ρ ⟨hc, hk⟩
    exact ⟨ihc ρ hc, fun x hx => ihk _ (hk x (by rwa [gsupp_reSampC_eq_of_deq f hdeq A c ρ] at hx))⟩
  | ite b _ _ ihc ihd =>
    intro ρ h; dsimp only [reSampC, compQFitAll] at h ⊢
    split at h <;> (next hb => simp only [hb]; first | exact ihc ρ h | exact ihd ρ h)
  | caseOpt e _ _ ihn ihs =>
    intro ρ h; dsimp only [reSampC, compQFitAll] at h ⊢
    rcases hval : e.eval ρ with _ | v <;> simp only [hval] at h ⊢
    · exact ihn ρ h
    · exact ihs _ h
  | caseSum e _ _ ihl ihr =>
    intro ρ h; dsimp only [reSampC, compQFitAll] at h ⊢
    rcases hval : e.eval ρ with a | b <;> simp only [hval] at h ⊢
    · exact ihl _ h
    · exact ihr _ h
  | iter _ e body ih =>
    exact fun ρ h k hk a ha => ih _ (h k hk a (by rwa [iterM_reSamp_eq f hdeq A body ρ k (e.eval ρ)] at ha))
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih => exact fun ρ h x hx => ih _ (h x hx)
  | foldM _ l z body ih =>
    exact fun ρ h k hk x hx acc hacc =>
      ih _ (h k hk x hx acc (by rwa [foldrM_reSamp_eq f hdeq A body ρ (z.eval ρ) ((l.eval ρ).take k)] at hacc))

end ReSampTransport

theorem compSum_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (cw : AtomicPureOp → Nat) (swS : I.smp.Samp → Nat) (swQ : I.Tag → Nat) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t),
      compSum (I := reSampI I f) ⟨opCharge cw, swS, swQ⟩ (reSampC f cm) = compSum ⟨opCharge cw, swS, swQ⟩ cm := by
  intro _ _ cm; induction cm <;> simp_all [reSampI, reSampC, compSum]

theorem tyMaxWords_mono {B B' : Nat} (hB : B ≤ B') :
    ∀ (t : Ty pqAtomicSig), tyMaxWords B t ≤ tyMaxWords B' t
  | .base b => by cases b <;> dsimp only [tyMaxWords] <;> omega
  | .unit | .bool | .nat | .list _ | .tbl _ => le_rfl
  | .opt t => Nat.add_le_add_right (tyMaxWords_mono hB t) 1
  | .prod t1 t2 | .sum t1 t2 => Nat.add_le_add_right (Nat.add_le_add (tyMaxWords_mono hB t1) (tyMaxWords_mono hB t2)) 1

theorem cwTightB_mono {W0 W0' B B' : Nat} (hW : W0 ≤ W0') (hB : B ≤ B') (o : AtomicPureOp) :
    cwTightB true W0 B o ≤ cwTightB true W0' B' o := by
  have hd := tyMaxWords_mono hB (pqAtomicOps.dom o); have hc := tyMaxWords_mono hB (pqAtomicOps.cod o)
  dsimp only [pqAtomicOps, atomicPureOps] at hd hc; unfold cwTightB; dsimp only [pqAtomicOps, atomicPureOps]
  split <;> (try simp only [Bool.true_and, ↓reduceIte]) <;> (try split_ifs) <;> omega

theorem opCharge_mono {cw1 cw2 : AtomicPureOp → Nat} (h : ∀ o, cw1 o ≤ cw2 o) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t), opCharge cw1 e ≤ opCharge cw2 e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => le_rfl
  | _, _, .op o a => Nat.add_le_add (opCharge_mono h a) (h o)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => opCharge_mono h a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b | _, _, .pair a b
  | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b | _, _, .tget a b | _, _, .letE a b =>
      Nat.add_le_add (opCharge_mono h a) (opCharge_mono h b)
  | _, _, .tset m i a => Nat.add_le_add (Nat.add_le_add (opCharge_mono h m) (opCharge_mono h i)) (opCharge_mono h a)
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      Nat.add_le_add (opCharge_mono h c) (max_le_max (opCharge_mono h a) (opCharge_mono h b))
  | _, _, .findB K l q | _, _, .anyB K l q | _, _, .mapB K l q =>
      Nat.add_le_add (opCharge_mono h l) (Nat.mul_le_mul_left K (opCharge_mono h q))
  | _, _, .foldrB K l z f =>
      Nat.add_le_add (Nat.add_le_add (opCharge_mono h l) (opCharge_mono h z)) (Nat.mul_le_mul_left K (opCharge_mono h f))

theorem exactX_dispatchAuthQ_v1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {sTy outTy : Ty pqAtomicSig}
    (A : AnsPred I) (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps I)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (a1 a2 : Comp pqAtomicOps I [.nat, sTy, (authCodec S).Q] outTy)
    (a3 : Comp pqAtomicOps I [.prod .nat .nat, sTy, (authCodec S).Q] outTy)
    (a4 : Comp pqAtomicOps I [.prod .nat (.prod .nat .nat), sTy, (authCodec S).Q] outTy)
    (a5 a6 : Comp pqAtomicOps I [authSendQAtomicTy, sTy, (authCodec S).Q] outTy)
    (a7 a8 : Comp pqAtomicOps I [authRecvQAtomicTy, sTy, (authCodec S).Q] outTy)
    (a9 : Comp pqAtomicOps I [PB 192, sTy, (authCodec S).Q] outTy)
    (a10 : Comp pqAtomicOps I [.prod (PB 32) (PB 32), sTy, (authCodec S).Q] outTy)
    (a11 : Comp pqAtomicOps I [.unit, sTy, (authCodec S).Q] outTy)
    (a12 : Comp pqAtomicOps I [PB 32, sTy, (authCodec S).Q] outTy)
    (s : sTy.denote) (qv : (authCodec S).Q.denote) {B : Nat}
    (h1 : ∀ u, qv = .inl u → exactX A E EC a1 (.cons u (.cons s (.cons qv .nil))) ≤ B)
    (h2 : ∀ u, qv = .inr (.inl u) → exactX A E EC a2 (.cons u (.cons s (.cons qv .nil))) ≤ B)
    (h3 : ∀ x, qv = .inr (.inr (.inl x)) → exactX A E EC a3 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h4 : ∀ x, qv = .inr (.inr (.inr (.inl x))) → exactX A E EC a4 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h5 : ∀ x, qv = .inr (.inr (.inr (.inr (.inl x)))) → exactX A E EC a5 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h6 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inl x))))) → exactX A E EC a6 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h7 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))) → exactX A E EC a7 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h8 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))) → exactX A E EC a8 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h9 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))) → exactX A E EC a9 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h10 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))))) → exactX A E EC a10 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h11 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl x)))))))))) → exactX A E EC a11 (.cons x (.cons s (.cons qv .nil))) ≤ B)
    (h12 : ∀ x, qv = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr x)))))))))) → exactX A E EC a12 (.cons x (.cons s (.cons qv .nil))) ≤ B) :
    exactX A E EC (dispatchAuthQ .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) (.cons s (.cons qv .nil)) ≤ B := by
  have hInl : ∀ {Γ : List (Ty pqAtomicSig)} {t₁ t₂ u0 : Ty pqAtomicSig}
      {e : Expr pqAtomicOps Γ (.sum t₁ t₂)} {l : Comp pqAtomicOps I (t₁ :: Γ) u0} {r : Comp pqAtomicOps I (t₂ :: Γ) u0}
      {ρ : Env Γ} {x : t₁.denote}, exprExtra E e ρ = 0 → e.eval ρ = .inl x → exactX A E EC l (.cons x ρ) ≤ B →
      exactX A E EC (.caseSum e l r) ρ ≤ B := fun hx he hl => by dsimp only [exactX]; rw [hx, he, Nat.zero_add]; exact hl
  have hInr : ∀ {Γ : List (Ty pqAtomicSig)} {t₁ t₂ u0 : Ty pqAtomicSig}
      {e : Expr pqAtomicOps Γ (.sum t₁ t₂)} {l : Comp pqAtomicOps I (t₁ :: Γ) u0} {r : Comp pqAtomicOps I (t₂ :: Γ) u0}
      {ρ : Env Γ} {y : t₂.denote}, exprExtra E e ρ = 0 → e.eval ρ = .inr y → exactX A E EC r (.cons y ρ) ≤ B →
      exactX A E EC (.caseSum e l r) ρ ≤ B := fun hx he hr => by dsimp only [exactX]; rw [hx, he, Nat.zero_add]; exact hr
  have hren : ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (c : Comp pqAtomicOps I Γ t) (f : ∀ {x}, Var Γ x → Var Δ x) (ρ : Env Γ) (ρ' : Env Δ),
      exactX A E EC c ρ ≤ B → (∀ {a} (v : Var Γ a), ρ'.get (f v) = ρ.get v) →
      exactX A E EC (compRename f c) ρ' ≤ B :=
    fun c f ρ ρ' hle hρ =>
      (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore.exactX_compRename A E EC c f ρ ρ' hρ).trans_le hle
  dsimp only [dispatchAuthQ]
  rcases qv with u | u | x | x | x | x | x | x | x | x | x | x
  · exact hInl rfl rfl (h1 u rfl)
  all_goals
    repeat refine hInr rfl rfl ?_
    try refine hInl rfl rfl ?_
  · exact hren _ _ _ _ (h2 u rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h3 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h4 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h5 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h6 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h7 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h8 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h9 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h10 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h11 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])
  · exact hren _ _ _ _ (h12 x rfl) (by intro _ v; rcases v with _ | (_ | (_ | v)) <;> [rfl; rfl; rfl; nomatch v])

set_option linter.style.haveILetI false in
private theorem exactX_canon_le_poly {w B_arg B_ad : Nat} (hw0 : 0 < w) (hw192 : w ≤ 192)
    (cw : AtomicPureOp → Nat) (hcw : ∀ m n, cw (.pbytesWiden m n) ≤ 6)
    (S : Setup) (b : QueryBudget) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cRaw : Comp pqAtomicOps pqPrfHmacIface Γ t) (ρ : Env Γ) (p : CostPoly)
    {R1 : ∀ {Γ' : List (Ty pqAtomicSig)} {t' : Ty pqAtomicSig}, Expr pqAtomicOps Γ' t' → Env Γ' → Prop}
    {Q1 : ∀ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote → Prop}
    (hR : ∀ {Γ' t'} (e : Expr pqAtomicOps Γ' t') (ρ' : Env Γ'), R1 e ρ' → exprExtra (pqAuthEMF w) e ρ' ≤ opCharge cw e)
    (hQ : ∀ g x, Q1 g x → QueryArgOK Bfix_max Bmk_max W0_max B_ad B_arg g x)
    (hCompLe : compSum ⟨opCharge cw, fun _ => 6, fun g => qWt B_arg B_ad g + 30⟩ cRaw ≤ p.eval S (AuthKindFuels.ofBudget S b) b)
    (hEx : queriesInExactB cRaw = true)
    (hSites :
      letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
      letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
      SitesOK hmWorstAns R1 (canonPrfHmacC tightWidths cRaw) ρ)
    (hQFit :
      letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
      letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
      compQFitAll hmWorstAns Q1 (canonPrfHmacC tightWidths cRaw) ρ) :
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths cRaw)) ρ ≤ p.eval S (AuthKindFuels.ofBudget S b) b := by
  letI : BitCodec (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote) := (auHmWS w hw0).domCodec
  letI : BitCodec (Σ q : (Σ g : pqPrfHmacIface.Tag, (pqPrfHmacIface.dom g).denote), (wireSpec pqPrfHmacIface).Range q) := (auHmWS w hw0).pairCodec
  let f := pqBaseSampFn w hw0
  letI : BitCodec (Σ g : (reSampI pqPrfHmacIface f).Tag, ((reSampI pqPrfHmacIface f).dom g).denote) := ‹_›
  letI : BitCodec (Σ q : (Σ g : (reSampI pqPrfHmacIface f).Tag, ((reSampI pqPrfHmacIface f).dom g).denote), (wireSpec (reSampI pqPrfHmacIface f)).Range q) := ‹_›
  have h1 := exactX_le_compSumR_qfit (I := reSampI pqPrfHmacIface f) hmWorstAns
    (QueryArgOK Bfix_max Bmk_max W0_max B_ad B_arg) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
    ⟨opCharge cw, fun _ => 6, qWt B_arg B_ad⟩
    (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge cw e') (fun {_ _} _ _ h => h)
    (fun s {_} e' ρ' _ => by
      dsimp only [pqECNatPrfHmacG]
      rw [pqECNatReSampG_sampX w hw0 f rfl (pqPrfHmacQuerySer hw0) (auPrfHmacCapG authAnsCap) s (e'.eval ρ')])
    (fun g {_} e' ρ' _ hqa => queryX_le_qWt hw0 hw192 g (e'.eval ρ') hqa)
    (reSampC f (canonPrfHmacC tightWidths cRaw)) ρ
    (sitesOK_reSampC_mono f (pqBaseSampFn_deq w hw0) hmWorstAns hR _ ρ hSites)
    (compQFitAll_reSampC_mono f (pqBaseSampFn_deq w hw0) hmWorstAns hQ _ ρ hQFit)
  exact le_trans h1 ((compSum_reSampC (I := pqPrfHmacIface) f cw (fun _ => 6) (qWt B_arg B_ad) _).trans_le
    (le_trans (compSum_canonPrfHmacC_le hcw (fun _ => 6) B_arg B_ad cRaw hEx) hCompLe))

private theorem avlHeightCap_le_of_lt {k m : Nat} (hm : 1 ≤ m) (hk : k < 2 ^ m) : avlHeightCap k ≤ 2 * m := by
  have := bits_le_of_lt_two_pow hm hk; unfold avlHeightCap; omega

private theorem poly_on_le_m5_target (S : Setup) (b : QueryBudget) (n : Nat) (cOn : Nat)
    (hq192 : b.q_total ≤ 2 ^ 192) (hq1 : 1 ≤ b.q_total) (hmOn1 : 1 ≤ authKindCounts b 0)
    (p : CostPoly) (hcInit : p.cInit = 0) (hcOn2 : p.cOn2 = 0)
    (hcOnBnd : p.cRo * (AuthKindFuels.ofBudget S b).K_ro +
        p.cAvl * (2 * bits (AuthKindFuels.ofBudget S b).K_cap) ≤ 8800 * cOn)
    (hb0 : p.c0 + (p.cOn + p.cDh + p.cSess) ≤ 8000000000) (hbAvl : 2 * p.cAvl ≤ 68041600)
    (hbSmall : (p.c0 + 6 * p.cAvl) + (p.cOn + p.cDh + p.cSess + p.cRo) ≤ 8000000000)
    (hbLin : p.cOn + p.cDh + p.cSess + p.cRo ≤ 3869100000) :
    p.eval S (AuthKindFuels.ofBudget S b) b ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (8800 * cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1)) := by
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

private theorem offline_poly_le_m5_target {S : Setup} {b : QueryBudget} {w n : Nat}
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

private theorem pM5IntFin_eval_le (S : Setup) (b : QueryBudget) :
    pM5IntFin.eval S (AuthKindFuels.ofBudget S b) b ≤ authM5IntXF b := by
  have hCert := m5Int_poly_certs_ok.2.1; dsimp only [checkFinPolyP] at hCert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCert
  rcases hCert with ⟨⟨⟨⟨⟨hcDh, hcSess⟩, hcRo⟩, hcAvl⟩, hcInit⟩, hNum0, hNumOn⟩
  dsimp only [CostPoly.eval, authM5IntXF]
  rw [hcDh, hcSess, hcRo, hcAvl, hcInit]; simp only [Nat.zero_mul, Nat.add_zero]
  set mOn := authKindCounts b 0
  have := Nat.mul_le_mul_left pM5IntFin.cOn (Nat.le_mul_of_pos_right mOn (by omega : 0 < mOn + 1))
  have := Nat.mul_le_mul_left pM5IntFin.cOn2 (Nat.mul_le_mul_left mOn (by omega : mOn ≤ mOn + 1))
  have hQuad : pM5IntFin.cOn * (mOn * (mOn + 1)) + pM5IntFin.cOn2 * (mOn * (mOn + 1)) =
      (pM5IntFin.cOn + pM5IntFin.cOn2) * (mOn * (mOn + 1)) := by ring
  have := Nat.mul_le_mul_right (mOn * (mOn + 1)) hNumOn
  change pM5IntFin.c0 + pM5IntFin.cOn * mOn + pM5IntFin.cOn2 * (mOn * mOn) ≤
    1000000000 + 500000000 * (mOn * (mOn + 1))
  omega

private theorem intM5BaseParams_bounds {S : Setup} {b : QueryBudget} {q_cap c0 c1 : ℕ}
    (hq_cap : q_cap ≤ 2 ^ 20) :
    let P := intM5BaseParams S b q_cap c0 c1
    B_dom0.eval P + 30000 ≤ Bfix_max ∧ PqCanonAuthIntReach.B_mk0.eval P ≤ Bmk_max ∧
    B_dom0.eval P ≤ W0_max ∧ P.W0 ≤ W0_max := by
  dsimp only [B_dom0, PqCanonAuthIntReach.B_mk0, Lin10.wireW, Lin10.const, Lin10.eval,
    intM5BaseParams, Bfix_max, Bmk_max, W0_max]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ## §3. Closed `auHmM5_xInit_le`, `auHmM5_xFin_le`, `auHmM5_xStep_le`, & `auHmM5DynReach` -/

set_option linter.style.haveILetI false in
theorem auHmM5_xInit_le {S : Setup} {b : QueryBudget} {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).init (.cons () .nil) ≤ 1000000000 := by
  intro hw0
  obtain ⟨hFix0, hMk0, hDom0, hW0⟩ := intM5BaseParams_bounds (S := S) (b := b) (c0 := 0) (c1 := 0) hq_cap
  have hByte0 : B_byte0.eval (intM5BaseParams S b q_cap 0 0) ≤ B0_worst := by
    dsimp only [B_byte0, Lin10.eval, intM5BaseParams, B0_worst]; omega
  obtain ⟨hS0, hQ0⟩ := m5IntInit_sites_qfit hSide hq_cap
  have hMain := exactX_canon_le_poly (B_arg := B0_worst) (B_ad := B0_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
    S b (prfHmacM5_1KeyKindProgH S b).init (.cons () .nil) pM5IntInit
    (fun {_ _} e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW0 hByte0) e'))
    (fun g x hq => queryArgOK_mono hFix0 hMk0 hDom0 hByte0 hByte0 g x hq)
    (m5Int_compSum_le_poly S b).1 (m5IntRaw_queriesInExactB S b).1 hS0 hQ0
  exact hMain.trans (by unfold pM5IntInit CostPoly.eval; dsimp only; simp only [Nat.zero_mul, Nat.add_zero]; omega)

set_option linter.style.haveILetI false in
theorem auHmM5_xFin_le {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 ≤ b.q_total)
    (s : intShadowStHTy.denote) (bv : Bool) (hR : IntM5Reach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).finish (.cons s (.cons bv .nil)) ≤ authM5IntXF b := by
  intro hw0
  obtain ⟨hFix0, hMk0, hDom0, hW0⟩ := intM5BaseParams_bounds (S := S) (b := b) (c0 := c0) (c1 := c1) hq_cap
  have hPendE : B_pend_expr.eval (intM5BaseParams S b q_cap c0 c1) ≤ B0_fin := by
    dsimp only [B_pend_expr, Lin10.eval, intM5BaseParams, B0_fin]; omega
  have hPendA : B_pend_arg.eval (intM5BaseParams S b q_cap c0 c1) ≤ Bpend_arg_max := by
    dsimp only [B_pend_arg, Lin10.eval, intM5BaseParams, Bpend_arg_max]; omega
  obtain ⟨hS0, hQ0⟩ := m5IntFin_sites_qfit hSide hq_cap hc s bv hR
  exact (exactX_canon_le_poly (B_arg := Bpend_arg_max) (B_ad := B0_fin) hw0 hSide.1.2 cwFin (fun _ _ => le_rfl)
    S b (prfHmacM5FinishHC (AuthKindFuels.ofBudget S b)) (.cons s (.cons bv .nil)) pM5IntFin
    (fun {_ _} e' _ h => le_trans h (opCharge_mono (cwTightB_mono hW0 hPendE) e'))
    (fun g x hq => queryArgOK_mono hFix0 hMk0 hDom0 hPendE hPendA g x hq)
    (m5Int_compSum_le_poly S b).2.1 (m5IntRaw_queriesInExactB S b).2.1 hS0 hQ0).trans (pM5IntFin_eval_le S b)

set_option linter.style.haveILetI false in
theorem auHmM5_xStep_le {S : Setup} {b : QueryBudget} {w n q_cap c0 c1 : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) (hc : c0 + c1 < b.q_total)
    (s : intShadowStHTy.denote) (t : AuthQuery S) (hk0_lt : (authGame S).kind t = 0 → c0 < authKindCounts b 0)
    (hlen : ((authGame S).encQ t).length ≤ q_cap) (hR : IntM5Reach2 S b q_cap c0 c1 s) :
    let hw0 : 0 < w := by have := hSide.1.1; omega
    exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
      (canonAuIntM5R S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8800 * (authM5IntSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000) := by
  intro hw0
  letI := (auHmWS w hw0).domCodec; letI := (auHmWS w hw0).pairCodec
  letI : BitCodec (Σ g : (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).Tag,
    ((reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).dom g).denote) := ‹_›
  letI : BitCodec (Σ q : (Σ g : (reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).Tag,
    ((reSampI pqPrfHmacIface (pqBaseSampFn w hw0)).dom g).denote),
    (wireSpec (reSampI pqPrfHmacIface (pqBaseSampFn w hw0))).Range q) := ‹_›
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
  have hQ_step := fun g xa hq => queryArgOK_mono hBfix hMk0 hW hAd hB g xa hq
  set F := AuthKindFuels.ofBudget S b; let qv := (authCodec S).qenc t
  let Tgt := if (authGame S).kind t = 0 then
    min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (8800 * (authM5IntSplitNums S b).cOn + 4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
    else min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (10000 * (authM5IntSplitNums S b).cOff + 30 * (n + 1) + 400000000)
  have hArms := m5IntHandle_arms_sites_qfit hSide hq_cap (le_of_lt hc) s t hlen hR
  obtain ⟨_, _, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9, cs10, cs11, cs12⟩ := m5Int_compSum_le_poly S b
  obtain ⟨_, _, ex1, ex2, ex3, ex4, ex5, ex6, ex7, ex8, ex9, ex10, ex11, ex12⟩ := m5IntRaw_queriesInExactB S b
  obtain ⟨_, _, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, pc9, pc10, pc11, pc12⟩ := m5Int_poly_certs_ok
  have hCOnLB : 384 * F.K_ro + 7732 * bits F.K_cap ≤ (authM5IntSplitNums S b).cOn := by
    dsimp only [authM5IntSplitNums, F]; omega
  have hCOffLB : 4420 * bits F.K_cap + 1750 ≤ (authM5IntSplitNums S b).cOff := by
    dsimp only [authM5IntSplitNums, F]; omega
  have hFromLB : ∀ (p : CostPoly), p.cRo ≤ 3379200 → 2 * p.cAvl ≤ 68041600 →
      p.cRo * F.K_ro + p.cAvl * (2 * bits F.K_cap) ≤ 8800 * (authM5IntSplitNums S b).cOn := by
    intro p hr ha
    have := Nat.mul_le_mul_right F.K_ro hr; have := Nat.mul_le_mul_right (bits F.K_cap) ha
    have : p.cAvl * (2 * bits F.K_cap) = 2 * p.cAvl * bits F.K_cap := by ring
    omega
  have hOnArm : ∀ {argT : Ty pqAtomicSig}
      (cRaw : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (p : CostPoly) (x : argT.denote),
      compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩ cRaw ≤ p.eval S F b →
      queriesInExactB cRaw = true → checkOnlineArmPolyP p = true →
      p.cRo ≤ 3379200 → 2 * p.cAvl ≤ 68041600 →
      (SitesOK hmWorstAns (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e')
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll hmWorstAns (QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000) (2 * (q_cap / 9) + 1950000))
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil)))) →
      (authGame S).kind t = 0 →
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths cRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ Tgt := by
    intro argT cRaw p x hcs hex hpc hro havl ⟨hs0, hq0⟩ hk0
    dsimp only [Tgt]; simp only [hk0, ↓reduceIte]
    have hmOn1 : 1 ≤ authKindCounts b 0 := by have := hk0_lt hk0; omega
    dsimp only [checkOnlineArmPolyP] at hpc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
    rcases hpc with ⟨⟨hcI, hcO2⟩, hbnd⟩
    exact (exactX_canon_le_poly (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
      S b cRaw _ p hR_step hQ_step hcs hex hs0 hq0).trans
      (poly_on_le_m5_target S b n (authM5IntSplitNums S b).cOn hq192 hq1 hmOn1 p hcI hcO2
        (hFromLB p hro havl) (by omega) hbnd.2.2.1 (by omega) hbnd.2.2.2.2)
  have hOffArm : ∀ {argT : Ty pqAtomicSig}
      (cRaw : Comp pqAtomicOps pqPrfHmacIface [argT, intShadowStHTy, (authCodec S).Q] (.prod (authCodec S).R intShadowStHTy))
      (p : CostPoly) (x : argT.denote),
      compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩ cRaw ≤ p.eval S F b →
      queriesInExactB cRaw = true → checkOfflineArmPolyP p = true →
      (SitesOK hmWorstAns (fun e' ρ' => exprExtra (pqAuthEMF w) e' ρ' ≤ opCharge (cwTightB true (q_cap / 9) (2 * (q_cap / 9) + 1950000)) e')
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil))) ∧
       compQFitAll hmWorstAns (QueryArgOK (q_cap / 9 + 30000) 14563 (q_cap / 9) (q_cap / 9 + 965000) (2 * (q_cap / 9) + 1950000))
          (canonPrfHmacC tightWidths cRaw) (.cons x (.cons s (.cons qv .nil)))) →
      (authGame S).kind t ≠ 0 →
      exactX (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap)
        (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC tightWidths cRaw)) (.cons x (.cons s (.cons qv .nil))) ≤ Tgt := by
    intro argT cRaw p x hcs hex hpc ⟨hs0, hq0⟩ hkn
    dsimp only [Tgt]; simp only [hkn, ↓reduceIte]
    dsimp only [checkOfflineArmPolyP] at hpc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpc
    rcases hpc with ⟨⟨⟨⟨⟨⟨hcOn, hcDh⟩, hcSess⟩, hcRo⟩, hcI⟩, hcO2⟩, hbnd⟩
    exact (exactX_canon_le_poly (B_arg := B0_worst) (B_ad := Bad_worst) hw0 hSide.1.2 cwStep (fun _ _ => le_rfl)
      S b cRaw _ p hR_step hQ_step hcs hex hs0 hq0).trans
      (offline_poly_le_m5_target hSide hq1 (authM5IntSplitNums S b).cOff hCOffLB p hcOn hcDh hcSess hcRo hcI hcO2 hbnd)
  have hKindArm := authQenc_arm_kind S t
  rw [m5Int_reSampHandle_eq_dispatch S b w hw0]
  exact exactX_dispatchAuthQ_v1 (I := reSampI pqPrfHmacIface (pqBaseSampFn w hw0))
    (auHmAns w hw0) (pqAuthEMF w) (pqECNatPrfHmacG w hw0 authAnsCap) _ _ _ _ _ _ _ _ _ _ _ _ s qv
    (fun u hu => hOnArm (m5IntArm1 S F) pM5Base1 u cs1 ex1 pc1 (by decide) (by decide) (hArms.1 u hu) (hKindArm.1 u hu))
    (fun u hu => hOnArm (m5IntArm2 S F) pM5Base2 u cs2 ex2 pc2 (by decide) (by decide) (hArms.2.1 u hu) (hKindArm.2.1 u hu))
    (fun x hx => hOnArm (m5IntArm3 S F) pM5Base3 x cs3 ex3 pc3 (by decide) (by decide) (hArms.2.2.1 x hx) (hKindArm.2.2.1 x hx))
    (fun x hx => hOnArm (m5IntArm4 S F) pM5Base4 x cs4 ex4 pc4 (by decide) (by decide) (hArms.2.2.2.1 x hx) (hKindArm.2.2.2.1 x hx))
    (fun x hx => hOnArm (m5IntArm5 S F) pM5IntArm5 x cs5 ex5 pc5 (by decide) (by decide) (hArms.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (m5IntArm6 S F) pM5IntArm6 x cs6 ex6 pc6 (by decide) (by decide) (hArms.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (m5IntArm7 S F) pM5IntArm7 x cs7 ex7 pc7 (by decide) (by decide) (hArms.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (m5IntArm8 S F) pM5IntArm8 x cs8 ex8 pc8 (by decide) (by decide) (hArms.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOffArm (m5IntArm9 S F) pArm9 x cs9 ex9 pc9 (hArms.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOffArm (m5IntArm10 S F) pArm10 x cs10 ex10 pc10 (hArms.2.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (m5IntArm11 S) pArm11 x cs11 ex11 pc11 (by decide) (by decide) (hArms.2.2.2.2.2.2.2.2.2.2.1 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.2.1 x hx))
    (fun x hx => hOnArm (m5IntArm12 S) pM5Base12 x cs12 ex12 pc12 (by decide) (by decide) (hArms.2.2.2.2.2.2.2.2.2.2.2 x hx) (hKindArm.2.2.2.2.2.2.2.2.2.2.2 x hx))

/-- Closed Regime-A & Regime-B `AuHmM5DynReachG` instance for Audit-M5 `Auth.int`. -/
def auHmM5DynReachG (S : Setup) (b : QueryBudget) {w n q_cap : ℕ}
    (hSide : AuIntSide S b w n) (hq_cap : q_cap ≤ 2 ^ 20) :
    AuHmM5DynReachG S b (AuthHmDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) AuHmShortDom q_cap hSide :=
  auHmM5DynReachG_of_exactX S b hSide hq_cap (auHmM5_xInit_le hSide hq_cap)
    (fun _ _ hc hk0_lt _ hlen hR => auHmM5_xStep_le hSide hq_cap hc _ _ hk0_lt hlen hR)
    (fun bv _ _ hc hR => auHmM5_xFin_le hSide hq_cap hc _ bv hR)

/-- Closed headline `AuHmM5DynReach` instance under `UnboundedAuthSide S b w n`. -/
def auHmM5DynReach (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n) :
    AuHmM5DynReach S b hs :=
  auHmM5DynReach_of_exactX S b hs (auHmM5_xInit_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1)
    (fun _ _ hc hk0_lt _ hlen hR => auHmM5_xStep_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ _ hk0_lt hlen hR)
    (fun bv _ _ hc hR => auHmM5_xFin_le (AuIntSide.of_unboundedAuthSide hs) hs.2.2.1 hc _ bv hR)

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WIntExactX
