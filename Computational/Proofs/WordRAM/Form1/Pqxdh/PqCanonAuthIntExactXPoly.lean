/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXSkel -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV

/-!
# Symbolic Skeleton Instantiation Part 2 (`recv` Arms) & `hm_compSum_le_poly` (`PqCanonAuthIntExactXPoly`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXPoly

open _root_.ReductionDsl (AtomicPureOp Comp Expr Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqPrfHmacIface)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (Ext PT RSF authHybridStateFixedTy
  authRespTy idealShadowTy recvQTy sendQTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrfHmac (hmStTy)
open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.ReductionDsl.CostAlg.CompSitesV (opCharge)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBindC shadowFstC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE fixedRoCacheE fixedRootRoCacheE syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsBaseH (hmRecvKC
  hmSendKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (hmBaseArmC
  hmRebuildE liftPrfHmac1 prfHmac1KeyKindProgH prfHmacKindFinishC prfHmacKindInitC shA)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXBase (B0_fin B0_worst Bad_worst
  Bpend_arg_max CostPoly FuelTag LegSkel LegSym SymSkel baseWrap compSum_compRename
  compSum_liftPrfHmac1 compSum_mapComp_tlPrfHmac compSum_roFixedShadowArmC_le
  compSum_roRootFixedShadowArmC_le compSum_shadowArmC compSum_shadowBindC compSum_shadowFstC
  compSum_shadowInitC_nil compSum_syncRoBothC_le cwFin cwStep evalLegSym evalSymPoly_sound
  hm_legSym_ok instLoops_evalK_eq_eval legSkelC legSkelC_liftPrimComp onlineWrap
  opCharge_liftExpr1_zero pArm1 pArm2 pArm3 pArm4 pArm5 pArm6 pArm7 pArm8 pArm9 pArm10 pArm11
  pArm12 pFin pInit pSyncAvl primSkelC qWt rBase1 rBase2 rBase3 rBase4 rBase12 rLegFin rLegInit
  rOn5 rOn6 rOn7 rOn8 symBase1 symBase2 symBase3 symBase4 symBase12 symLegFin symLegInit
  symOnline5 symOnline6 symOnline7 symOnline8)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXSkel (skel_b1 skel_b2 skel_b3
  skel_b4 skel_b12 skel_fin skel_init skel_on5 skel_on6)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntReach (HmFullStTy hmArm1 hmArm2 hmArm3
  hmArm4 hmArm5 hmArm6 hmArm7 hmArm8 hmArm9 hmArm10 hmArm11 hmArm12)

private theorem skel_on7 (S : Setup) (kOn kRo : Nat) :
    legSkelC (onlineWrap (arg := recvQTy) kOn
      (fun jt fhst mst x sh => hmRecvKC S kOn kRo true jt fhst mst x sh)) =
      symOnline7.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

private theorem skel_on8 (S : Setup) (kOn kRo : Nat) :
    legSkelC (onlineWrap (arg := recvQTy) kOn
      (fun jt fhst mst x sh => hmRecvKC S kOn kRo false jt fhst mst x sh)) =
      symOnline8.instLoops (FuelTag.evalK S kOn kRo) := by
  as_aux_lemma => kernel_rfl

private theorem trans_instLoops_evalK (S : Setup) (b : QueryBudget)
    {c : LegSkel} (sym : LegSym) (u : sym.usesOnlyEvalK = true)
    (h1 : c = sym.instLoops (FuelTag.evalK S (AuthKindFuels.ofBudget S b).K_on
      (AuthKindFuels.ofBudget S b).K_ro)) :
    c = sym.instLoops (FuelTag.eval S (AuthKindFuels.ofBudget S b) b) :=
  h1.trans (instLoops_evalK_eq_eval S b sym u)

private theorem extract_cert {sym : LegSym} {r : Bool × CostPoly} {q : CostPoly} {p : CostPoly}
    (h : (sym.usesOnlyEvalK && r.1 && decide (q = p)) = true) :
    sym.usesOnlyEvalK = true ∧ r.1 = true ∧ q = p := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem compSum_liftPrfHmac1_of_skel (S : Setup) (b : QueryBudget)
    {a tOut : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] tOut)
    {Γ : List (Ty pqAtomicSig)} (e : Expr pqAtomicOps Γ (embedTy a)) (he : opCharge cwStep e = 0)
    (sym : LegSym) (r : Bool × CostPoly)
    (hr : evalLegSym cwStep B0_worst Bad_worst sym = r)
    (hSkel : legSkelC c = sym.instLoops (FuelTag.eval S (AuthKindFuels.ofBudget S b) b))
    (hOk : r.1 = true) :
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (liftPrfHmac1 c e) ≤
      r.2.eval S (AuthKindFuels.ofBudget S b) b := by
  rw [← hr] at hOk ⊢
  rw [compSum_liftPrfHmac1 c e he, hSkel]
  exact evalSymPoly_sound _ _ _ S b sym hOk

private theorem opCharge_pair_zero {cw : AtomicPureOp → Nat} {Γ : List (Ty pqAtomicSig)}
    {a b : Ty pqAtomicSig} (x : Expr pqAtomicOps Γ a) (y : Expr pqAtomicOps Γ b)
    (hx : opCharge cw x = 0) (hy : opCharge cw y = 0) :
    opCharge cw (.pair x y) = 0 := by
  dsimp only [opCharge]; rw [hx, hy]

private theorem compSum_hmBaseArm_le (S : Setup) (b : QueryBudget) {arg : Ty pqSig}
    (step : ∀ {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ],
      Var Γ₁ authHybridStateFixedTy → Var Γ₂ arg → Comp pqxdhOps pqPrimIface Δ RSF)
    (sym : LegSym) (r : Bool × CostPoly) (p : CostPoly)
    (hr : evalLegSym cwStep B0_worst Bad_worst sym = r)
    (hSkel : primSkelC (baseWrap step) = sym.instLoops (FuelTag.evalK S
      (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro))
    (hCert : (sym.usesOnlyEvalK && r.1 && decide (r.2 = p)) = true) :
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (shadowArmC (sh := shA) (Γ := [(authCodec S).Q]) (hmBaseArmC S step)) ≤
      p.eval S (AuthKindFuels.ofBudget S b) b := by
  obtain ⟨u, hOk, hp⟩ := extract_cert hCert
  rw [← hp, compSum_shadowArmC]
  dsimp only [hmBaseArmC, compSum]
  have hEq : legSkelC (_root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (baseWrap step)) =
      sym.instLoops (FuelTag.eval S (AuthKindFuels.ofBudget S b) b) :=
    (legSkelC_liftPrimComp (baseWrap step)).trans (trans_instLoops_evalK S b sym u hSkel)
  dsimp only [baseWrap] at hEq
  rw [opCharge_pair_zero _ _ rfl rfl, Nat.add_zero]
  exact compSum_liftPrfHmac1_of_skel S b _ _ rfl sym r hr hEq hOk

private abbrev wrapOnlinePre (S : Setup) (kCap : Nat) {arg : Ty pqSig}
    (pre : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy arg) idealShadowTy]
      (.prod (.prod authRespTy hmStTy) idealShadowTy)) :
    Comp pqAtomicOps pqPrfHmacIface
      [embedTy arg, HmFullStTy, (authCodec S).Q]
      (.prod (authCodec S).R HmFullStTy) :=
  shadowBindC (r := (authCodec S).R)
    (t := embedTy (.prod authRespTy hmStTy)) (Γ := [(authCodec S).Q])
    (liftPrfHmac1 pre (.pair (.pair (.fst .v1) .v0) .v2))
    (.bind (syncRoBothC kCap
        (fixedRoCacheE (.fst (.snd (.snd .v0))))
        (fixedRootRoCacheE (.fst (.snd (.snd .v0))))
        (.snd .v2))
      (.ret (.pair (.fst .v1) (.pair (.snd .v1) .v0))))

private theorem eval_syncShape (S : Setup) (F : AuthKindFuels) (b : QueryBudget) (c0 cAvl : Nat) :
    c0 + cAvl * avlHeightCap F.K_cap ≤ (CostPoly.mk c0 0 0 0 0 cAvl 0 0).eval S F b := by
  unfold CostPoly.eval
  dsimp only
  rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]

private theorem eval_constShape (S : Setup) (F : AuthKindFuels) (b : QueryBudget) (c0 : Nat) :
    (CostPoly.const c0).eval S F b = c0 := by
  unfold CostPoly.const CostPoly.eval
  dsimp only
  rw [Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.zero_mul, Nat.add_zero]

private theorem opCharge_roCache_zero (S : Setup) {arg : Ty pqSig} :
    opCharge cwStep (fixedRoCacheE (Γ := [embedTy (.prod authRespTy hmStTy), embedTy arg,
      .prod (embedTy hmStTy) Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy,
      (authCodec S).Q]) (.fst (.snd (.snd .v0)))) = 0 :=
  opCharge_liftExpr1_zero _ rfl _ rfl

private theorem opCharge_rootRoCache_zero (S : Setup) {arg : Ty pqSig} :
    opCharge cwStep (fixedRootRoCacheE (Γ := [embedTy (.prod authRespTy hmStTy), embedTy arg,
      .prod (embedTy hmStTy) Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.roBothAvlTy,
      (authCodec S).Q]) (.fst (.snd (.snd .v0)))) = 0 :=
  opCharge_liftExpr1_zero _ rfl _ rfl

private theorem compSum_wrapOnlinePre_le (S : Setup) (b : QueryBudget) {arg : Ty pqSig}
    (pre : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface
      [.prod (.prod hmStTy arg) idealShadowTy]
      (.prod (.prod authRespTy hmStTy) idealShadowTy))
    (sym : LegSym) (r : Bool × CostPoly) (p : CostPoly)
    (hr : evalLegSym cwStep B0_worst Bad_worst sym = r)
    (hSkel : legSkelC pre = sym.instLoops (FuelTag.evalK S (AuthKindFuels.ofBudget S b).K_on
      (AuthKindFuels.ofBudget S b).K_ro))
    (hCert : (sym.usesOnlyEvalK && r.1 && decide ((r.2.add pSyncAvl) = p)) = true) :
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (wrapOnlinePre S (AuthKindFuels.ofBudget S b).K_cap pre) ≤
      p.eval S (AuthKindFuels.ofBudget S b) b := by
  obtain ⟨u, hOk, hp⟩ := extract_cert hCert
  rw [← hp, CostPoly.eval_add]
  dsimp only [wrapOnlinePre]
  rw [compSum_shadowBindC]
  refine Nat.add_le_add
    (compSum_liftPrfHmac1_of_skel S b pre _ rfl sym r hr
      (trans_instLoops_evalK S b sym u hSkel) hOk) ?_
  dsimp only [compSum]
  rw [opCharge_pair_zero _ _ rfl (opCharge_pair_zero _ _ rfl rfl), Nat.add_zero]
  exact le_trans (compSum_syncRoBothC_le cwStep (AuthKindFuels.ofBudget S b).K_cap _ _ _
    (opCharge_roCache_zero S) (opCharge_rootRoCache_zero S) rfl)
    (eval_syncShape S (AuthKindFuels.ofBudget S b) b _ _)

private theorem hmArm5_eq_wrap (S : Setup) (F : AuthKindFuels) :
    hmArm5 S F = wrapOnlinePre S F.K_cap (onlineWrap (arg := sendQTy) F.K_on
      (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro true jt fhst mst x sh)) := rfl

private theorem hmArm6_eq_wrap (S : Setup) (F : AuthKindFuels) :
    hmArm6 S F = wrapOnlinePre S F.K_cap (onlineWrap (arg := sendQTy) F.K_on
      (fun jt fhst mst x sh => hmSendKC S F.K_on F.K_ro false jt fhst mst x sh)) := rfl

private theorem hmArm7_eq_wrap (S : Setup) (F : AuthKindFuels) :
    hmArm7 S F = wrapOnlinePre S F.K_cap (onlineWrap (arg := recvQTy) F.K_on
      (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro true jt fhst mst x sh)) := rfl

private theorem hmArm8_eq_wrap (S : Setup) (F : AuthKindFuels) :
    hmArm8 S F = wrapOnlinePre S F.K_cap (onlineWrap (arg := recvQTy) F.K_on
      (fun jt fhst mst x sh => hmRecvKC S F.K_on F.K_ro false jt fhst mst x sh)) := rfl

private theorem compSum_of_eq_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c1 c2 : Comp pqAtomicOps pqPrfHmacIface Γ t) (heq : c1 = c2) {B : Nat}
    (hle : compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩ c2 ≤ B) :
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩ c1 ≤ B :=
  Eq.mp (congrArg (fun c => compSum ⟨opCharge cwStep, fun _ => 6,
    fun g => qWt B0_worst Bad_worst g + 30⟩ c ≤ B) heq.symm) hle

private theorem compSum_mapComp_of_skel (S : Setup) (b : QueryBudget)
    (cw : AtomicPureOp → Nat) (B_arg B_ad : Nat)
    {Γ : List (Ty pqSig)} {tOut : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface Γ tOut)
    (sym : LegSym) (r : Bool × CostPoly)
    (hr : evalLegSym cw B_arg B_ad sym = r)
    (u : sym.usesOnlyEvalK = true)
    (hSkel : legSkelC c = sym.instLoops (FuelTag.evalK S (AuthKindFuels.ofBudget S b).K_on
      (AuthKindFuels.ofBudget S b).K_ro))
    (hOk : r.1 = true) :
    compSum ⟨opCharge cw, fun _ => 6, fun g => qWt B_arg B_ad g + 30⟩
      (Computational.Proofs.SignalPqxdh.AtomicLift.mapComp
        Computational.Proofs.SignalPqxdh.AtomicLift.tlPrfHmac c) ≤
      r.2.eval S (AuthKindFuels.ofBudget S b) b := by
  rw [← hr] at hOk ⊢
  rw [compSum_mapComp_tlPrfHmac, trans_instLoops_evalK S b sym u hSkel]
  exact evalSymPoly_sound _ _ _ S b sym hOk

theorem hm_compSum_le_poly (S : Setup) (b : QueryBudget) :
    let F := AuthKindFuels.ofBudget S b
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst B0_worst g + 30⟩
      (prfHmac1KeyKindProgH S b).init ≤ pInit.eval S F b ∧
    compSum ⟨opCharge cwFin, fun _ => 6, fun g => qWt Bpend_arg_max B0_fin g + 30⟩
      (shadowFstC (sh := shA) (Γ := [.bool]) (prfHmacKindFinishC F)) ≤ pFin.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm1 S F) ≤ pArm1.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm2 S F) ≤ pArm2.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm3 S F) ≤ pArm3.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm4 S F) ≤ pArm4.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm5 S F) ≤ pArm5.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm6 S F) ≤ pArm6.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm7 S F) ≤ pArm7.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm8 S F) ≤ pArm8.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm9 S F) ≤ pArm9.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm10 S F) ≤ pArm10.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm11 S) ≤ pArm11.eval S F b ∧
    compSum ⟨opCharge cwStep, fun _ => 6, fun g => qWt B0_worst Bad_worst g + 30⟩
      (hmArm12 S) ≤ pArm12.eval S F b := by
  dsimp only
  obtain ⟨cI, cF, c1, c2, c3, c4, c5, c6, c7, c8, c12⟩ := hm_legSym_ok
  refine ⟨?_, ?_,
    compSum_hmBaseArm_le S b _ symBase1 rBase1 pArm1 rfl
      (skel_b1 S (AuthKindFuels.ofBudget S b).M_on (AuthKindFuels.ofBudget S b).M_off
        (AuthKindFuels.ofBudget S b).M_dh (AuthKindFuels.ofBudget S b).M_sess
        (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_on1
        (AuthKindFuels.ofBudget S b).K_ro (AuthKindFuels.ofBudget S b).K_cap) c1,
    compSum_hmBaseArm_le S b _ symBase2 rBase2 pArm2 rfl
      (skel_b2 S (AuthKindFuels.ofBudget S b).M_on (AuthKindFuels.ofBudget S b).M_off
        (AuthKindFuels.ofBudget S b).M_dh (AuthKindFuels.ofBudget S b).M_sess
        (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_on1
        (AuthKindFuels.ofBudget S b).K_ro (AuthKindFuels.ofBudget S b).K_cap) c2,
    compSum_hmBaseArm_le S b _ symBase3 rBase3 pArm3 rfl
      (skel_b3 S (AuthKindFuels.ofBudget S b).M_on (AuthKindFuels.ofBudget S b).M_off
        (AuthKindFuels.ofBudget S b).M_dh (AuthKindFuels.ofBudget S b).M_sess
        (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_on1
        (AuthKindFuels.ofBudget S b).K_ro (AuthKindFuels.ofBudget S b).K_cap) c3,
    compSum_hmBaseArm_le S b _ symBase4 rBase4 pArm4 rfl
      (skel_b4 S (AuthKindFuels.ofBudget S b).M_on (AuthKindFuels.ofBudget S b).M_off
        (AuthKindFuels.ofBudget S b).M_dh (AuthKindFuels.ofBudget S b).M_sess
        (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_on1
        (AuthKindFuels.ofBudget S b).K_ro (AuthKindFuels.ofBudget S b).K_cap) c4,
    compSum_of_eq_le _ _ (hmArm5_eq_wrap S (AuthKindFuels.ofBudget S b))
      (compSum_wrapOnlinePre_le S b _ symOnline5 rOn5 pArm5 rfl
        (skel_on5 S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro) c5),
    compSum_of_eq_le _ _ (hmArm6_eq_wrap S (AuthKindFuels.ofBudget S b))
      (compSum_wrapOnlinePre_le S b _ symOnline6 rOn6 pArm6 rfl
        (skel_on6 S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro) c6),
    compSum_of_eq_le _ _ (hmArm7_eq_wrap S (AuthKindFuels.ofBudget S b))
      (compSum_wrapOnlinePre_le S b _ symOnline7 rOn7 pArm7 rfl
        (skel_on7 S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro) c7),
    compSum_of_eq_le _ _ (hmArm8_eq_wrap S (AuthKindFuels.ofBudget S b))
      (compSum_wrapOnlinePre_le S b _ symOnline8 rOn8 pArm8 rfl
        (skel_on8 S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro) c8),
    ?_, ?_, ?_,
    compSum_hmBaseArm_le S b _ symBase12 rBase12 pArm12 rfl
      (skel_b12 S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro) c12⟩
  · obtain ⟨uI, okI, hPI⟩ := extract_cert cI
    rw [← hPI]
    dsimp only [prfHmac1KeyKindProgH, prfHmacKindInitC]
    rw [compSum_shadowInitC_nil]
    dsimp only [compSum, opCharge, Expr.v0]
    have hI := compSum_mapComp_of_skel S b cwStep B0_worst B0_worst _ symLegInit rLegInit rfl uI
      (skel_init S b.q_total (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro) okI
    rw [CostPoly.eval_add, eval_constShape]
    exact Nat.add_le_add_right hI _
  · obtain ⟨uF, okF, hPF⟩ := extract_cert cF
    rw [← hPF, compSum_shadowFstC]
    dsimp only [prfHmacKindFinishC, compSum, opCharge, Expr.v0]
    rw [Nat.zero_add]
    refine le_of_eq_of_le (compSum_compRename _ _) ?_
    exact compSum_mapComp_of_skel S b cwFin Bpend_arg_max B0_fin _ symLegFin rLegFin rfl uF
      (skel_fin S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro) okF
  · dsimp only [hmArm9]
    rw [compSum_shadowArmC]
    dsimp only [compSum]
    rw [opCharge_pair_zero _ _ rfl rfl, Nat.add_zero]
    exact le_trans (compSum_roFixedShadowArmC_le cwStep (AuthKindFuels.ofBudget S b).K_cap _ _ rfl rfl)
      (eval_syncShape S (AuthKindFuels.ofBudget S b) b _ _)
  · dsimp only [hmArm10]
    rw [compSum_shadowArmC]
    dsimp only [compSum]
    rw [opCharge_pair_zero _ _ rfl rfl, Nat.add_zero]
    exact le_trans (compSum_roRootFixedShadowArmC_le cwStep (AuthKindFuels.ofBudget S b).K_cap _ _ rfl rfl)
      (eval_syncShape S (AuthKindFuels.ofBudget S b) b _ _)
  · dsimp only [hmArm11]
    rw [compSum_shadowArmC]
    dsimp only [compSum, aNoneAtomicE, Expr.v1, opCharge, pArm11]
    have h0 : CostPoly.zero = CostPoly.const 0 := rfl
    rw [h0, eval_constShape]

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthIntExactXPoly
