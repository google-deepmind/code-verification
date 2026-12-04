/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhCerts  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepWit
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn

/-!
# Reflective `dynX` + `PosCanon32` Closer for `Auth.gdh` (`AutoPqAuthGdhDX`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Consumes the `#dxhybC` + `#capswalk` certificates from `AutoPqAuthGdhCerts` to prove:
1. `AuTGdhPosCanon32 s := CShpOK 0 a1g2ShadowStTy gdhStShp s` (preserved by `init` and all 12
   `handle` arms at `n ≤ ramWireMax`);
2. `auTGdh_costXFin_of_stOK`: `canonAuTGdhR.finish` `exactX ≤ gdhXF`;
3. `auTGdh_handle_exactX_le`: all 12 `canonAuTGdhR.handle` arms satisfy the `AuTGdhXStepN` budget.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX

open _root_.MainSecurity (ramWireMax)
open _root_.ReductionDsl (Comp Env Expr PB Ty Var bits bits_le_succ pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedCtx embedTy mapComp mapExpr
  tlAuthSigDdh)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindFinish
  a1g2KindInit a1g2ShadowStTy a1gArm_corrupt a1gArm_genOPK a1gArm_initPrin a1gArm_recv
  a1gArm_registerKey a1gArm_revealDh a1gArm_roQuery emptyFgAuthShadowAuxE fgAuthShadowAuxTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindHandleH
  a1g2KindProgH a1gArm_genSPKH a1gArm_roRootQueryH a1gArm_sendH)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (redOpsB_reSampR)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhDynXArms (auTGdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhQencLev (authQuery_wire_bytes_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhXStepWit (gdh_cOn_ge_Kro)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (FuelPoly compLoopCaps exprLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhCerts (cGCorrupt.cert cGFin.cert
  cGGenOPK.cert cGGenSPK.cert cGInitPrin.cert cGRecvF.cert cGRecvT.cert cGReg.cert cGReveal.cert
  cGRoQ.cert cGRoRoot.cert cGSendF.cert cGSendT.cert gCorrupt.cert gCorrupt.r gFin.cert
  gGenOPK.cert gGenOPK.r gGenSPK.cert gGenSPK.r gInitPrin.cert gInitPrin.r gRecvF.cert gRecvF.r
  gRecvT.cert gRecvT.r gReg.cert gReg.r gReveal.cert gReveal.r gRoQ.cert gRoQ.r gRoRoot.cert
  gRoRoot.r gSendF.cert gSendF.r gSendT.cert gSendT.r)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthSigGdhDX (CShp CShpOK EnvCShp EnvCShpOK
  auSigDdhRawAns auSigDdhRawSiteD auSigDdh_exactX_and_shp_of_eval auSigDdh_exactX_le_dynX
  dynX_reSampC_eq_sigDdh evalExprDXC evalExprDXC_sound gsupp_reSampC_sigDdh)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthWalk (auSigDdh_arm_of_cert auxShp
  cShpOK_cW_bytes cShpOK_cW_qenc cShpOK_cW_recv cShpOK_cW_send canonAuTruncC_compRename
  dynX_and_wireEval_dispatch gdhStShp simShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT (canonAuTGdhR canonAuTruncC
  redOpsB_canonAuTruncR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (wireEval_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampPhase1 needsClamp
  redOpsB_pqAuthMFOpB_clampIn1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonAuthHeadlineFuels
  canonAuthSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (a1g2H_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (a1g2KindProgH_splitCert_cOff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthSigDdhCapG)

/-! ## §1. State Invariant `AuTGdhPosCanon32` & `init` Preservation -/

/-- `Auth.gdh` state shape invariant (`CShpOK 0 a1g2ShadowStTy gdhStShp`). -/
@[expose] def AuTGdhPosCanon32 (s : a1g2ShadowStTy.denote) : Prop :=
  CShpOK 0 a1g2ShadowStTy gdhStShp s

/-- `hq17` from `q_cap ≤ 2 ^ 20`. -/
theorem hq17_of_le_ramWireMax {q_cap : ℕ} (h : q_cap ≤ 2 ^ 20) : q_cap / 9 ≤ 2 ^ 17 := by omega

/-- Derive `CShpOK 0 t target (e.eval ρ)` from a one-shot `evalExprDXC` check. -/
theorem cShpOK_of_evalExprDXC {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (sh : EnvCShp Γ) (e : Expr pqAtomicOps Γ t) (target : CShp t)
    (hCap : exprLoopCaps e = [])
    (hEval : ((evalExprDXC [] sh e).map fun r => CShp.le t r.2.1 target) = some true)
    {ρ : Env Γ} (hρ : EnvCShpOK 0 sh ρ) :
    CShpOK 0 t target (e.eval ρ) := by
  cases he : evalExprDXC [] sh e with
  | none => simp [he] at hEval
  | some r =>
      simp only [he, Option.map_some, Option.some.injEq] at hEval
      have hS := (evalExprDXC_sound (w := 64) (by decide) ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ 0 0 e [] sh r he []
        (by rw [hCap]; trivial)).2 ρ hρ
      exact CShp.le_ok t r.2.1 target (e.eval ρ) hEval hS.2

theorem cShpOK_emptySim_map0 (b : Bool) :
    CShpOK 0 (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy) simShp
      ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE (Γ := []) (.litBool b))).eval .nil) := by
  cases b
  · exact cShpOK_of_evalExprDXC .nil
      (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE (Γ := []) (.litBool false)))
      simShp rfl (by decide) trivial
  · exact cShpOK_of_evalExprDXC .nil
      (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE (Γ := []) (.litBool true)))
      simShp rfl (by decide) trivial

theorem cShpOK_emptySim_mapExpr {Γ : List (Ty _root_.SignalPqxdh.LegacyCosted.pqSig)}
    (e : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps Γ .bool) (ρ : Env (embedCtx Γ)) :
    CShpOK 0 (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy) simShp
      ((mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE e)).eval ρ) := by
  have hEq : (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE e)).eval ρ =
      (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE (Γ := [])
        (.litBool ((mapExpr e).eval ρ)))).eval .nil := rfl
  rw [hEq]
  exact cShpOK_emptySim_map0 ((mapExpr e).eval ρ)

theorem cShpOK_emptyAux :
    CShpOK 0 fgAuthShadowAuxTy auxShp ((emptyFgAuthShadowAuxE (Γ := [])).eval .nil) :=
  cShpOK_of_evalExprDXC .nil (emptyFgAuthShadowAuxE (Γ := [])) auxShp rfl (by decide) trivial

private theorem gdhStShp_mk {u v : Bytes}
    {role : ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))} {spk : Option (ℕ × ℕ)} {ctr : ℕ}
    {sim : (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy).denote}
    {aux : fgAuthShadowAuxTy.denote}
    (hu : u.length ≤ 32) (hv : v.length ≤ 32)
    (hSim : CShpOK 0 (embedTy _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgSimTy) simShp sim)
    (hAux : CShpOK 0 fgAuthShadowAuxTy auxShp aux) :
    AuTGdhPosCanon32 ((((u, (v, (role, spk))), sim), ctr), aux) :=
  ⟨⟨⟨⟨by show u.length ≤ 32 + 0 * 0; omega,
    ⟨by show v.length ≤ 32 + 0 * 0; omega,
      ⟨⟨fun _ _ => trivial,
        fun _ _ => ⟨fun _ _ => ⟨trivial, trivial, fun h => nomatch h⟩,
          fun _ _ => ⟨trivial, trivial, fun h => nomatch h⟩⟩⟩,
        fun _ _ => ⟨trivial, trivial, fun h => nomatch h⟩, fun h => nomatch h⟩,
      fun h => nomatch h⟩, fun h => nomatch h⟩,
    hSim, fun h => nomatch h⟩, trivial, fun h => nomatch h⟩,
    hAux, fun h => nomatch h⟩

theorem gsupp_canonAuTruncC_clampPhase1 {α β : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface [α] β) (hc : needsClamp α = true)
    (x : α.denote) {v : β.denote}
    (hv : v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
      (wireEval (canonAuTruncC tightWidths (clampPhase1 c)) (.cons x .nil))) :
    v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
      (wireEval (canonAuTruncC tightWidths c)
        (.cons ((clampFixedE α (.var .zero)).eval (.cons x .nil)) .nil)) := by
  unfold clampPhase1 at hv
  rw [hc] at hv
  dsimp only [↓reduceIte, canonAuTruncC, mapQueryComp, wireEval] at hv
  obtain ⟨y, hy, hv1⟩ := mem_gsupp_bind hv
  obtain rfl := mem_gsupp_pure hy
  change v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
    (wireEval (canonAuTruncC tightWidths (compRename renClamp1 c))
      (.cons ((clampFixedE α (.var .zero)).eval (.cons x .nil)) (.cons x .nil))) at hv1
  rw [canonAuTruncC_compRename,
    wireEval_compRename _ renClamp1
      (.cons ((clampFixedE α (.var .zero)).eval (.cons x .nil)) .nil) _
      (fun wv => by cases wv with | zero => rfl | succ wv => nomatch wv)] at hv1
  exact hv1

theorem gsupp_canonAuTruncC_bind {Γ : List (Ty pqAtomicSig)} {α β : Ty pqAtomicSig}
    (c1 : Comp pqAtomicOps pqAuthSigAndDdhIface Γ α)
    (c2 : Comp pqAtomicOps pqAuthSigAndDdhIface (α :: Γ) β)
    (ρ : Env Γ) {v : β.denote}
    (hv : v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
      (wireEval (canonAuTruncC tightWidths (.bind c1 c2)) ρ)) :
    ∃ x, x ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns (wireEval (canonAuTruncC tightWidths c1) ρ) ∧
      v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns (wireEval (canonAuTruncC tightWidths c2) (.cons x ρ)) :=
  mem_gsupp_bind hv

theorem gsupp_canonAuTruncC_ret {Γ : List (Ty pqAtomicSig)} {α : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ α) (ρ : Env Γ) {v : α.denote}
    (hv : v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
      (wireEval (canonAuTruncC tightWidths (.ret e)) ρ)) :
    v = e.eval ρ :=
  mem_gsupp_pure hv

theorem auTGdh_posCanon32_init (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (uv : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).init (.cons uv .nil)),
      AuTGdhPosCanon32 v.2 := by
  intro (v : Unit × a1g2ShadowStTy.denote) hv
  unfold canonAuTGdhR at hv
  dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampR,
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT.canonAuTruncR,
    Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampIn1] at hv
  rw [gsupp_reSampC_sigDdh hw0] at hv
  change v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
    (wireEval (canonAuTruncC tightWidths (clampPhase1 (a1g2KindInit S b))) (.cons uv .nil)) at hv
  have hv1 := gsupp_canonAuTruncC_clampPhase1 (a1g2KindInit S b) rfl uv hv
  have hu32 : ((clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons uv .nil)).1.length ≤ 32 := by
    simp [clampFixedE, Expr.eval, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.eval]
  have hv32 : ((clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons uv .nil)).2.length ≤ 32 := by
    simp [clampFixedE, Expr.eval, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
      _root_.ReductionDsl.AtomicPureOp.eval]
  set uv1 := (clampFixedE (.prod (PB 32) (PB 32)) (.var .zero)).eval (.cons uv .nil)
  unfold a1g2KindInit at hv1
  obtain ⟨r1, hr1, hv2⟩ := gsupp_canonAuTruncC_bind _ _ _ hv1
  have hvEq := gsupp_canonAuTruncC_ret _ _ hv2
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV at hr1
  dsimp only [mapComp] at hr1
  obtain ⟨g0, hg0, hr2⟩ := gsupp_canonAuTruncC_bind _ _ _ hr1
  have hrEq := gsupp_canonAuTruncC_ret _ _ hr2
  unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV at hg0
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.liftGdhComp, mapComp] at hg0
  obtain ⟨role, _, hg1⟩ := gsupp_canonAuTruncC_bind _ _ _ hg0
  obtain ⟨spk, _, hg2⟩ := gsupp_canonAuTruncC_bind _ _ _ hg1
  obtain ⟨secb, _, hg3⟩ := gsupp_canonAuTruncC_bind _ _ _ hg2
  have hgEq := gsupp_canonAuTruncC_ret _ _ hg3
  have hv2Eq : v.2 = ((((uv1.1, (uv1.2, (role, spk))),
      (mapExpr (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptySimE
        (.var .vz : Expr _root_.SignalPqxdh.LegacyCosted.pqxdhOps
          [.bool, .opt (.prod .nat .nat), _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1gRole2Ty,
           .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)] .bool))).eval
        (.cons secb (.cons spk (.cons role (.cons uv1 .nil))))),
      min b.q_total (min S.N_spk_tot S.N_recv)),
      (emptyFgAuthShadowAuxE (Γ := [])).eval .nil) := by
    rw [hvEq, hrEq, hgEq]; rfl
  rw [hv2Eq]
  exact gdhStShp_mk hu32 hv32 (cShpOK_emptySim_mapExpr _ _) cShpOK_emptyAux

/-! ## §2. `finish` Cost `≤ gdhXF` -/

theorem auTGdh_costXFin_of_stOK (S : Setup) (b : QueryBudget) {w : ℕ} (n : ℕ)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (s : (a1g2KindProgH S b).σ.denote) (bv : Bool) (hP : AuTGdhPosCanon32 s) :
    exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTGdhR S b w hw0).finish (.cons s (.cons bv .nil)) ≤
      (canonAuthHeadlineFuels S b n).gdhXF := by
  let F := AuthKindFuels.ofBudget S b
  have hOps : CompOps (fun o => pqAuthMFOpB o = true) (canonAuTGdhR S b w hw0).finish :=
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ (by
      rw [canonAuTGdhR, redOpsB_reSampR, redOpsB_canonAuTruncR_pqAuthMFOpB, redOpsB_pqAuthMFOpB_clampIn1]
      exact a1g2H_pqAuthMFOpB S b)).2.2
  have hdh : F.M_dh ≤ F.K_on := by rw [AuthKindFuels.K_on_eq_M_on]; exact Nat.min_le_left _ _
  have hss : F.M_sess ≤ F.K_on := by rw [AuthKindFuels.K_on_eq_M_on]; exact Nat.min_le_left _ _
  have hmin : min F.K_on S.N_dh ≤ F.K_on := Nat.min_le_left _ _
  have hCaps : CapsOK F F.M_off (compLoopCaps (a1g2KindFinish S b))
      [.kDh, .kDh, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kDh, .kDh, .kOn, .kOn, .kOn] := by
    rw [cGFin.cert S b]
    exact ⟨le_rfl, le_rfl, hdh, hdh, hmin, le_rfl, le_rfl, hss, hmin, le_rfl, le_rfl, hdh, hss, hmin, trivial⟩
  have hEv := (auSigDdh_exactX_and_shp_of_eval hw64 hw192 hw0 F F.M_off 0 (a1g2KindFinish S b)
    hOps (gFin.cert S b) hCaps (ρ := .cons s (.cons bv .nil)) ⟨hP, trivial, trivial⟩).1
  have hX : (canonAuthHeadlineFuels S b n).gdhXF =
      1000000000 + 500000000 * (F.M_on * (F.M_on + 1)) + 50000000 * F.M_off := rfl
  have hK : F.K_on = F.M_on := AuthKindFuels.K_on_eq_M_on S b
  refine hEv.trans ?_
  rw [hX, ← hK]
  dsimp only [FuelPoly.eval]
  have h1 : F.K_on * F.K_on ≤ F.K_on * (F.K_on + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have h2 : F.K_on ≤ F.K_on * (F.K_on + 1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! ## §3. Joint `handle` `exactX` + `AuTGdhPosCanon32` Closer Across All 12 Arms -/

private abbrev gdhFpSmall (fp : FuelPoly) : Prop :=
  (fp.c ≤ 4000000000 ∧ fp.kOn + fp.kDh + fp.kRo ≤ 4000000000) ∧ fp.kRo ≤ 8820 * 1800 ∧
  fp.kOn2 = 0 ∧ fp.kDh2 = 0 ∧ fp.kH = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0

private abbrev gdhFpSend (fp : FuelPoly) : Prop :=
  (fp.c ≤ 4500000000 ∧ fp.kOn + fp.kDh + fp.kRo ≤ 3500000000) ∧ fp.kRo ≤ 8820 * 1800 ∧
  fp.kOn2 = 0 ∧ fp.kDh2 = 0 ∧ fp.kH = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0

private abbrev gdhFpK1 (fp : FuelPoly) : Prop :=
  (fp.c ≤ 60000000 ∧ fp.kOn ≤ 300000 ∧ fp.kH ≤ 15000000) ∧
  fp.kOn2 = 0 ∧ fp.kDh = 0 ∧ fp.kDh2 = 0 ∧ fp.kRo = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0

private theorem gShp_initPrin (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gInitPrin.r F).2.1.2.1 gdhStShp = true ∧ gdhFpSmall (gInitPrin.r F).1 := by
  dsimp only [gInitPrin.r]; decide
private theorem gShp_corrupt (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gCorrupt.r F).2.1.2.1 gdhStShp = true ∧ gdhFpSmall (gCorrupt.r F).1 := by
  dsimp only [gCorrupt.r]; decide
private theorem gShp_genSPK (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gGenSPK.r F).2.1.2.1 gdhStShp = true ∧ gdhFpSmall (gGenSPK.r F).1 := by
  dsimp only [gGenSPK.r]; decide
private theorem gShp_genOPK (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gGenOPK.r F).2.1.2.1 gdhStShp = true ∧ gdhFpSmall (gGenOPK.r F).1 := by
  dsimp only [gGenOPK.r]; decide
private theorem gShp_sendT (S : Setup) (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gSendT.r S F).2.1.2.1 gdhStShp = true ∧ gdhFpSend (gSendT.r S F).1 := by
  dsimp only [gSendT.r]; decide
private theorem gShp_sendF (S : Setup) (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gSendF.r S F).2.1.2.1 gdhStShp = true ∧ gdhFpSend (gSendF.r S F).1 := by
  dsimp only [gSendF.r]; decide
private theorem gShp_recvT (S : Setup) (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gRecvT.r S F).2.1.2.1 gdhStShp = true ∧ gdhFpSmall (gRecvT.r S F).1 := by
  dsimp only [gRecvT.r]; decide
private theorem gShp_recvF (S : Setup) (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gRecvF.r S F).2.1.2.1 gdhStShp = true ∧ gdhFpSmall (gRecvF.r S F).1 := by
  dsimp only [gRecvF.r]; decide
private theorem gShp_roQ (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gRoQ.r F).2.1.2.1 gdhStShp = true ∧ gdhFpK1 (gRoQ.r F).1 := by
  dsimp only [gRoQ.r]; decide
private theorem gShp_roRoot (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gRoRoot.r F).2.1.2.1 gdhStShp = true ∧ gdhFpK1 (gRoRoot.r F).1 := by
  dsimp only [gRoRoot.r]; decide
private theorem gShp_reveal (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gReveal.r F).2.1.2.1 gdhStShp = true ∧ gdhFpSmall (gReveal.r F).1 := by
  dsimp only [gReveal.r]; decide
private theorem gShp_reg (F : AuthKindFuels) :
    CShp.le a1g2ShadowStTy (gReg.r F).2.1.2.1 gdhStShp = true ∧ gdhFpSmall (gReg.r F).1 := by
  dsimp only [gReg.r]; decide

private theorem len_le_116508 {n L : ℕ} (hn : n ≤ ramWireMax) (hL : 9 * L ≤ n) : L ≤ 116508 := by
  have hn' : n ≤ 1048576 := hn; omega

private theorem len2_le_116508 {n L1 L2 : ℕ} (hn : n ≤ ramWireMax) (hL : 9 * (L1 + L2) ≤ n) :
    L1 ≤ 116508 ∧ L2 ≤ 116508 := by
  have hn' : n ≤ 1048576 := hn; omega

private theorem bits_kcap_le (S : Setup) (b : QueryBudget) :
    bits (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 2 := by
  have hKcap : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    dsimp only [AuthKindFuels.ofBudget]
    have := Nat.min_le_right b.q_on b.q_total
    have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
    omega
  exact (bits_le_succ _).trans (by omega)

private theorem gdh_fp_k0_le (F : AuthKindFuels) (mDh q m0 cOn n : ℕ) (fp : FuelPoly)
    (hKonQ : F.K_on ≤ q) (hKonM : F.K_on ≤ m0) (hDh : mDh ≤ F.K_on)
    (hKroQ : F.K_ro ≤ q) (hcOn : 1800 * F.K_ro ≤ cOn)
    (hSmall : (fp.c ≤ 4000000000 ∧ fp.kOn + fp.kDh + fp.kRo ≤ 4000000000) ∨
      (1 ≤ q ∧ 1 ≤ m0 ∧ fp.c ≤ 4500000000 ∧ fp.kOn + fp.kDh + fp.kRo ≤ 3500000000))
    (hRo : fp.kRo ≤ 8820 * 1800)
    (hZero : fp.kOn2 = 0 ∧ fp.kDh2 = 0 ∧ fp.kH = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0) :
    fp.eval F mDh 0 ≤
      min (4000000000 * (q + 1) + 150 * (n + 1))
        (8820 * cOn + 4000000000 * (m0 + 1) + 150 * (n + 1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hZero
  dsimp only [FuelPoly.eval]
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
  have hA : fp.kOn * F.K_on + fp.kDh * mDh + fp.kRo * F.K_ro ≤
      (fp.kOn + fp.kDh + fp.kRo) * q := by
    have hA1 : fp.kOn * F.K_on ≤ fp.kOn * q := Nat.mul_le_mul_left _ hKonQ
    have hA2 : fp.kDh * mDh ≤ fp.kDh * q := Nat.mul_le_mul_left _ (hDh.trans hKonQ)
    have hA3 : fp.kRo * F.K_ro ≤ fp.kRo * q := Nat.mul_le_mul_left _ hKroQ
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hB : fp.kOn * F.K_on + fp.kDh * mDh ≤ (fp.kOn + fp.kDh + fp.kRo) * m0 := by
    have hB1 : fp.kOn * F.K_on ≤ fp.kOn * m0 := Nat.mul_le_mul_left _ hKonM
    have hB2 : fp.kDh * mDh ≤ fp.kDh * m0 := Nat.mul_le_mul_left _ (hDh.trans hKonM)
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hC : fp.kRo * F.K_ro ≤ 8820 * cOn := by
    calc fp.kRo * F.K_ro ≤ (8820 * 1800) * F.K_ro := Nat.mul_le_mul_right _ hRo
      _ = 8820 * (1800 * F.K_ro) := Nat.mul_assoc _ _ _
      _ ≤ 8820 * cOn := Nat.mul_le_mul_left _ hcOn
  rcases hSmall with ⟨hc, hs⟩ | ⟨hq1, hm0, hc, hs⟩
  · have hqB : (fp.kOn + fp.kDh + fp.kRo) * q ≤ 4000000000 * q := Nat.mul_le_mul_right _ hs
    have hmB : (fp.kOn + fp.kDh + fp.kRo) * m0 ≤ 4000000000 * m0 := Nat.mul_le_mul_right _ hs
    exact le_min (by omega) (by omega)
  · have hqB : (fp.kOn + fp.kDh + fp.kRo) * q ≤ 3500000000 * q := Nat.mul_le_mul_right _ hs
    have hmB : (fp.kOn + fp.kDh + fp.kRo) * m0 ≤ 3500000000 * m0 := Nat.mul_le_mul_right _ hs
    exact le_min (by omega) (by omega)

private theorem gdh_fp_k1_le (F : AuthKindFuels) (mDh q m0 cOff n : ℕ) (fp : FuelPoly)
    (hKonQ : F.K_on ≤ q) (hbCap : bits F.K_cap ≤ 3 * q + 2)
    (hcOff : cOff = 4500 * bits F.K_cap + 1375 * F.K_on + 6026)
    (hBnd : fp.c ≤ 60000000 ∧ fp.kOn ≤ 300000 ∧ fp.kH ≤ 15000000)
    (hZero : fp.kOn2 = 0 ∧ fp.kDh = 0 ∧ fp.kDh2 = 0 ∧ fp.kRo = 0 ∧ fp.kL = 0 ∧ fp.kHL = 0 ∧ fp.kOnL = 0 ∧ fp.kDhL = 0) :
    fp.eval F mDh 0 ≤
      min (4000000000 * (q + 1) + 150 * (n + 1))
        (8820 * cOff + 160000000 * m0 + 400000000 + 30 * (n + 1)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hZero
  obtain ⟨hc, hon, hh⟩ := hBnd
  dsimp only [FuelPoly.eval]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
  have havl : avlHeightCap F.K_cap = 2 * bits F.K_cap := rfl
  rw [havl]
  have h1' : fp.kOn * F.K_on ≤ 300000 * F.K_on := Nat.mul_le_mul_right _ hon
  have h2' : fp.kH * (2 * bits F.K_cap) ≤ 15000000 * (2 * bits F.K_cap) := Nat.mul_le_mul_right _ hh
  exact le_min (by omega) (by omega)

private abbrev ArmRes {α σ out : Ty pqAtomicSig} (w : ℕ) (F : AuthKindFuels) (mDh : ℕ)
    (stShp : CShp σ) (arm : Comp pqAtomicOps pqAuthSigAndDdhIface [α, σ, authQueryAtomicTy] (.prod out σ))
    (fp : FuelPoly) (x : α.denote) (s : σ.denote) (q : authQueryAtomicTy.denote) : Prop :=
  dynX auSigDdhRawAns (auSigDdhRawSiteD w) (canonAuTruncC tightWidths arm) (.cons x (.cons s (.cons q .nil))) ≤
    fp.eval F mDh 0 ∧
  ∀ v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
      (wireEval (canonAuTruncC tightWidths arm) (.cons x (.cons s (.cons q .nil)))),
    CShpOK 0 σ stShp v.2

private theorem gArm_initPrin {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (u : ℕ) {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh gdhStShp (a1gArm_initPrin F) (gInitPrin.r F).1 u s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh gdhStShp (a1gArm_initPrin F)
    (gInitPrin.cert F) (by rw [cGInitPrin.cert F]; exact ⟨le_rfl, le_rfl, trivial⟩)
    (gShp_initPrin F).1 (x := u) trivial hP hQ

private theorem gArm_corrupt {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (u : ℕ) {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh gdhStShp (a1gArm_corrupt F) (gCorrupt.r F).1 u s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh gdhStShp (a1gArm_corrupt F)
    (gCorrupt.cert F) (by rw [cGCorrupt.cert F]; exact ⟨le_rfl, le_rfl, le_rfl, trivial⟩)
    (gShp_corrupt F).1 (x := u) trivial hP hQ

private theorem gArm_genSPK {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (u j : ℕ) {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh gdhStShp (a1gArm_genSPKH F) (gGenSPK.r F).1 (u, j) s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh gdhStShp (a1gArm_genSPKH F)
    (gGenSPK.cert F) (by rw [cGGenSPK.cert F]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (gShp_genSPK F).1 (x := (u, j)) ⟨trivial, trivial, fun h => nomatch h⟩ hP hQ

private theorem gArm_genOPK {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (u j o : ℕ) {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh gdhStShp (a1gArm_genOPK F) (gGenOPK.r F).1 (u, (j, o)) s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh gdhStShp (a1gArm_genOPK F)
    (gGenOPK.cert F) (by rw [cGGenOPK.cert F]; exact ⟨le_rfl, le_rfl, trivial⟩)
    (gShp_genOPK F).1 (x := (u, (j, o)))
    ⟨trivial, ⟨trivial, trivial, fun h => nomatch h⟩, fun h => nomatch h⟩ hP hQ

private theorem gArm_sendT (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {x : authSendQAtomicTy.denote} (hx : CShpOK 0 authSendQAtomicTy (AutoPqAuthWalk.cW _) x)
    {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh gdhStShp
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) true) (gSendT.r S (AuthKindFuels.ofBudget S b)).1 x s q :=
  auSigDdh_arm_of_cert hw64 hw192 (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
    gdhStShp (a1gArm_sendH S (AuthKindFuels.ofBudget S b) true)
    (gSendT.cert S (AuthKindFuels.ofBudget S b))
    (by rw [cGSendT.cert S _, AuthKindFuels.min_K_on_N_dh S b]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (gShp_sendT S (AuthKindFuels.ofBudget S b)).1 hx hP hQ

private theorem gArm_sendF (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {x : authSendQAtomicTy.denote} (hx : CShpOK 0 authSendQAtomicTy (AutoPqAuthWalk.cW _) x)
    {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh gdhStShp
      (a1gArm_sendH S (AuthKindFuels.ofBudget S b) false) (gSendF.r S (AuthKindFuels.ofBudget S b)).1 x s q :=
  auSigDdh_arm_of_cert hw64 hw192 (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
    gdhStShp (a1gArm_sendH S (AuthKindFuels.ofBudget S b) false)
    (gSendF.cert S (AuthKindFuels.ofBudget S b))
    (by rw [cGSendF.cert S _, AuthKindFuels.min_K_on_N_dh S b]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (gShp_sendF S (AuthKindFuels.ofBudget S b)).1 hx hP hQ

private theorem gArm_recvT (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {x : authRecvQAtomicTy.denote} (hx : CShpOK 0 authRecvQAtomicTy (AutoPqAuthWalk.cW _) x)
    {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh gdhStShp
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) true) (gRecvT.r S (AuthKindFuels.ofBudget S b)).1 x s q :=
  auSigDdh_arm_of_cert hw64 hw192 (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
    gdhStShp (a1gArm_recv S (AuthKindFuels.ofBudget S b) true)
    (gRecvT.cert S (AuthKindFuels.ofBudget S b))
    (by rw [cGRecvT.cert S _, AuthKindFuels.min_K_on_N_dh S b]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl,
          le_rfl, le_rfl, trivial⟩)
    (gShp_recvT S (AuthKindFuels.ofBudget S b)).1 hx hP hQ

private theorem gArm_recvF (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {x : authRecvQAtomicTy.denote} (hx : CShpOK 0 authRecvQAtomicTy (AutoPqAuthWalk.cW _) x)
    {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh gdhStShp
      (a1gArm_recv S (AuthKindFuels.ofBudget S b) false) (gRecvF.r S (AuthKindFuels.ofBudget S b)).1 x s q :=
  auSigDdh_arm_of_cert hw64 hw192 (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh
    gdhStShp (a1gArm_recv S (AuthKindFuels.ofBudget S b) false)
    (gRecvF.cert S (AuthKindFuels.ofBudget S b))
    (by rw [cGRecvF.cert S _, AuthKindFuels.min_K_on_N_dh S b]
        exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (gShp_recvF S (AuthKindFuels.ofBudget S b)).1 hx hP hQ

private theorem gArm_roQ {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (sec : Bytes) (hL : sec.length ≤ 116508) {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh gdhStShp (a1gArm_roQuery F) (gRoQ.r F).1 sec s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh gdhStShp (a1gArm_roQuery F)
    (gRoQ.cert F) (by rw [cGRoQ.cert F]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (gShp_roQ F).1 (x := sec) (cShpOK_cW_bytes hL) hP hQ

private theorem gArm_roRoot {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (rk dh : Bytes) (hL1 : rk.length ≤ 116508) (hL2 : dh.length ≤ 116508)
    {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh gdhStShp (a1gArm_roRootQueryH F) (gRoRoot.r F).1 (rk, dh) s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh gdhStShp (a1gArm_roRootQueryH F)
    (gRoRoot.cert F) (by rw [cGRoRoot.cert F]; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, trivial⟩)
    (gShp_roRoot F).1 (x := (rk, dh))
    ⟨cShpOK_cW_bytes hL1, cShpOK_cW_bytes hL2, fun h => nomatch h⟩ hP hQ

private theorem gArm_reveal {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh gdhStShp (a1gArm_revealDh F) (gReveal.r F).1 () s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh gdhStShp (a1gArm_revealDh F)
    (gReveal.cert F) (by rw [cGReveal.cert F]; exact ⟨le_rfl, trivial⟩)
    (gShp_reveal F).1 (x := ()) trivial hP hQ

private theorem gArm_reg {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (F : AuthKindFuels)
    (sk : Bytes) (hL : sk.length ≤ 116508) {s : a1g2ShadowStTy.denote} {q : authQueryAtomicTy.denote}
    (hP : AuTGdhPosCanon32 s) (hQ : CShpOK 0 authQueryAtomicTy (AutoPqAuthWalk.cW _) q) :
    ArmRes w F F.M_dh gdhStShp (a1gArm_registerKey F) (gReg.r F).1 sk s q :=
  auSigDdh_arm_of_cert hw64 hw192 F F.M_dh gdhStShp (a1gArm_registerKey F)
    (gReg.cert F) (by rw [cGReg.cert F]; exact ⟨le_rfl, trivial⟩)
    (gShp_reg F).1 (x := sk) (cShpOK_cW_bytes hL) hP hQ

private theorem gsupp_eq_mp {β : Ty pqAtomicSig}
    {oc1 oc2 : _root_.OracleComp (_root_.unifSpec + Computational.Proofs.WordRAM.Compile.Interface.wireSpec pqAuthSigAndDdhIface) β.denote}
    (heq : oc1 = oc2) {v : β.denote}
    (hv : v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns oc1) :
    v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns oc2 :=
  heq ▸ hv

private theorem gdh_handle_core (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (hn : n ≤ ramWireMax)
    (hq1 : 1 ≤ b.q_total)
    {s : a1g2ShadowStTy.denote} (hP : AuTGdhPosCanon32 s)
    (t : AuthQuery S) (hWire : ((authGame S).encQ t).length ≤ n)
    (hm0 : (authGame S).kind t = 0 → 1 ≤ authKindCounts b 0) :
    exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      (if (authGame S).kind t = 0 then
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8820 * (canonAuthSplitNums S b).gdh.cOn +
            4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8820 * (canonAuthSplitNums S b).gdh.cOff +
            160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1))) ∧
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhPosCanon32 v.2 := by
  let F := AuthKindFuels.ofBudget S b
  have hOps : CompOps (fun o => pqAuthMFOpB o = true) (canonAuTGdhR S b w hw0).handle :=
    (redOps_of_redOpsB (O := pqAtomicOps) pqAuthMFOpB _ (by
      rw [canonAuTGdhR, redOpsB_reSampR, redOpsB_canonAuTruncR_pqAuthMFOpB, redOpsB_pqAuthMFOpB_clampIn1]
      exact a1g2H_pqAuthMFOpB S b)).2.1
  have hExLe : exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      dynX auSigDdhRawAns (auSigDdhRawSiteD w)
        (canonAuTruncC tightWidths (a1g2KindHandleH S b)) (.cons s (.cons ((authCodec S).qenc t) .nil)) :=
    (auSigDdh_exactX_le_dynX hw0 _ hOps _).trans (dynX_reSampC_eq_sigDdh hw0 _ _).le
  have hGs : ∀ v, v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))) →
      v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
        (wireEval (canonAuTruncC tightWidths (a1g2KindHandleH S b)) (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
    intro v hv
    unfold canonAuTGdhR at hv
    dsimp only [Computational.Proofs.WordRAM.Compile.ReSamp.reSampR,
      Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT.canonAuTruncR,
      Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.clampIn1] at hv
    rwa [gsupp_reSampC_sigDdh hw0] at hv
  have hDisp := dynX_and_wireEval_dispatch (S := S) (w := w)
    (a1gArm_initPrin F) (a1gArm_corrupt F) (a1gArm_genSPKH F) (a1gArm_genOPK F)
    (a1gArm_sendH S F true) (a1gArm_sendH S F false) (a1gArm_recv S F true) (a1gArm_recv S F false)
    (a1gArm_roQuery F) (a1gArm_roRootQueryH F) (a1gArm_revealDh F) (a1gArm_registerKey F) s
  have hHnd : a1g2KindHandleH S b = dispatchAuthQ .v1
      (a1gArm_initPrin F) (a1gArm_corrupt F) (a1gArm_genSPKH F) (a1gArm_genOPK F)
      (a1gArm_sendH S F true) (a1gArm_sendH S F false) (a1gArm_recv S F true) (a1gArm_recv S F false)
      (a1gArm_roQuery F) (a1gArm_roRootQueryH F) (a1gArm_revealDh F) (a1gArm_registerKey F) := rfl
  rw [hHnd] at hExLe hGs
  generalize canonAuTruncC tightWidths (dispatchAuthQ .v1
    (a1gArm_initPrin F) (a1gArm_corrupt F) (a1gArm_genSPKH F) (a1gArm_genOPK F)
    (a1gArm_sendH S F true) (a1gArm_sendH S F false) (a1gArm_recv S F true) (a1gArm_recv S F false)
    (a1gArm_roQuery F) (a1gArm_roRootQueryH F) (a1gArm_revealDh F) (a1gArm_registerKey F)) = D at hExLe hGs hDisp
  suffices hD :
      dynX auSigDdhRawAns (auSigDdhRawSiteD w) D (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
        (if (authGame S).kind t = 0 then
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (8820 * (canonAuthSplitNums S b).gdh.cOn +
              4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
        else
          min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
            (8820 * (canonAuthSplitNums S b).gdh.cOff +
              160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1))) ∧
      ∀ v ∈ gsupp pqAuthSigAndDdhIface auSigDdhRawAns
          (wireEval D (.cons s (.cons ((authCodec S).qenc t) .nil))),
        AuTGdhPosCanon32 v.2 by
    exact ⟨hExLe.trans hD.1, fun v hv => hD.2 v (hGs v hv)⟩
  clear hExLe hGs hHnd hOps
  dsimp only at hDisp
  have hQ := cShpOK_cW_qenc hn t hWire
  have hwB := authQuery_wire_bytes_le (S := S) (n := n)
  have hKonQ : F.K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKonM0 : F.K_on ≤ authKindCounts b 0 := (AuthKindFuels.K_on_eq_M_on S b).le
  have hKroQ : F.K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hDhKon : F.M_dh ≤ F.K_on := by rw [AuthKindFuels.K_on_eq_M_on]; exact Nat.min_le_left _ _
  have hcOn : 1800 * F.K_ro ≤ (canonAuthSplitNums S b).gdh.cOn := gdh_cOn_ge_Kro S b
  have hcOff : (canonAuthSplitNums S b).gdh.cOff =
      4500 * bits F.K_cap + 1375 * F.K_on + 6026 := a1g2KindProgH_splitCert_cOff S b
  have hbCap : bits F.K_cap ≤ 3 * b.q_total + 2 := bits_kcap_le S b
  cases t with
  | initPrin u =>
      have ⟨hdx, hst⟩ := gArm_initPrin hw64 hw192 F u.val hP hQ
      have ⟨hd1, hd2⟩ := hDisp.1 u
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.initPrin u) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_initPrin F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gInitPrin.r F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inl hC.1) hC.2.1 hC.2.2
  | corruptIK u =>
      have ⟨hdx, hst⟩ := gArm_corrupt hw64 hw192 F u.val hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.1 u
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.corruptIK u) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_corrupt F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gCorrupt.r F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inl hC.1) hC.2.1 hC.2.2
  | genSPK u j =>
      have ⟨hdx, hst⟩ := gArm_genSPK hw64 hw192 F u.val j.val hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.1 u j
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.genSPK u j) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_genSPK F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gGenSPK.r F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inl hC.1) hC.2.1 hC.2.2
  | genOPK u j o =>
      have ⟨hdx, hst⟩ := gArm_genOPK hw64 hw192 F u.val j.val o.val hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.1 u j o
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.genOPK u j o) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_genOPK F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gGenOPK.r F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inl hC.1) hC.2.1 hC.2.2
  | sendOPK u i bu m0 m1 =>
      have hM0 : 1 ≤ authKindCounts b 0 := hm0 rfl
      have ⟨hdx, hst⟩ := gArm_sendT S b hw64 hw192
        (cShpOK_cW_send hn u.val i.val bu m0 m1 (hwB.1 u i bu m0 m1 hWire)) hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.1 u i bu m0 m1
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.sendOPK u i bu m0 m1) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_sendT S F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gSendT.r S F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inr ⟨hq1, hM0, hC.1⟩) hC.2.1 hC.2.2
  | sendNoOPK u i bu m0 m1 =>
      have hM0 : 1 ≤ authKindCounts b 0 := hm0 rfl
      have ⟨hdx, hst⟩ := gArm_sendF S b hw64 hw192
        (cShpOK_cW_send hn u.val i.val bu m0 m1 (hwB.2.1 u i bu m0 m1 hWire)) hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.1 u i bu m0 m1
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.sendNoOPK u i bu m0 m1) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_sendF S F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gSendF.r S F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inr ⟨hq1, hM0, hC.1⟩) hC.2.1 hC.2.2
  | recvOPK k j o m =>
      have ⟨hdx, hst⟩ := gArm_recvT S b hw64 hw192
        (cShpOK_cW_recv hn k.val j.val o.val m (hwB.2.2.1 k j o m hWire)) hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.1 k j o m
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.recvOPK k j o m) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_recvT S F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gRecvT.r S F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inl hC.1) hC.2.1 hC.2.2
  | recvNoOPK k j l m =>
      have ⟨hdx, hst⟩ := gArm_recvF S b hw64 hw192
        (cShpOK_cW_recv hn k.val j.val l.val m (hwB.2.2.2.1 k j l m hWire)) hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.1 k j l m
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.recvNoOPK k j l m) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_recvF S F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gRecvF.r S F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inl hC.1) hC.2.1 hC.2.2
  | roQuery sec =>
      have ⟨hdx, hst⟩ := gArm_roQ hw64 hw192 F sec (len_le_116508 hn (hwB.2.2.2.2.1 sec hWire)) hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.2.1 sec
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.roQuery sec) = 1 := rfl; simp only [hk, Nat.one_ne_zero, ↓reduceIte]
      have hC := (gShp_roQ F).2
      exact gdh_fp_k1_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOff n
        (gRoQ.r F).1 hKonQ hbCap hcOff hC.1 hC.2
  | roRootQuery rk dh =>
      have ⟨hL1, hL2⟩ := len2_le_116508 hn (hwB.2.2.2.2.2.1 rk dh hWire)
      have ⟨hdx, hst⟩ := gArm_roRoot hw64 hw192 F rk dh hL1 hL2 hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.2.2.1 rk dh
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.roRootQuery rk dh) = 1 := rfl; simp only [hk, Nat.one_ne_zero, ↓reduceIte]
      have hC := (gShp_roRoot F).2
      exact gdh_fp_k1_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOff n
        (gRoRoot.r F).1 hKonQ hbCap hcOff hC.1 hC.2
  | revealDhSecrets =>
      have ⟨hdx, hst⟩ := gArm_reveal hw64 hw192 F hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.2.2.2.1
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind .revealDhSecrets = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_reveal F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gReveal.r F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inl hC.1) hC.2.1 hC.2.2
  | registerKey sk =>
      have ⟨hdx, hst⟩ := gArm_reg hw64 hw192 F sk (len_le_116508 hn (hwB.2.2.2.2.2.2 sk hWire)) hP hQ
      have ⟨hd1, hd2⟩ := hDisp.2.2.2.2.2.2.2.2.2.2.2 sk
      refine ⟨(hd1.le.trans hdx).trans ?_, fun v hv => hst v (gsupp_eq_mp hd2 hv)⟩
      have hk : (authGame S).kind (.registerKey sk) = 0 := rfl; simp only [hk, ↓reduceIte]
      have hC := (gShp_reg F).2
      exact gdh_fp_k0_le F F.M_dh b.q_total (authKindCounts b 0) (canonAuthSplitNums S b).gdh.cOn n
        (gReg.r F).1 hKonQ hKonM0 hDhKon hKroQ hcOn (Or.inl hC.1) hC.2.1 hC.2.2

/-- `AuTGdhPosCanon32` preservation across every `canonAuTGdhR.handle` step (`n ≤ ramWireMax`). -/
theorem auTGdh_posCanon32_step (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (hn : n ≤ ramWireMax)
    {s : a1g2ShadowStTy.denote} (hP : AuTGdhPosCanon32 s)
    (t : AuthQuery S) (hWire : ((authGame S).encQ t).length ≤ n)
    (hq1 : 1 ≤ b.q_total) (hm0 : (authGame S).kind t = 0 → 1 ≤ authKindCounts b 0) :
    ∀ v ∈ gsupp (kiSdJ w hw0) (auTGdhAns w hw0)
        (wireEval (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil))),
      AuTGdhPosCanon32 v.2 :=
  (gdh_handle_core S b hw64 hw192 hw0 hn hq1 hP t hWire hm0).2

/-- Full `exactX` step bound across all 12 `AuthQuery S` constructors for `canonAuTGdhR.handle`. -/
theorem auTGdh_handle_exactX_le (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w) (hn : n ≤ ramWireMax)
    (hq1 : 1 ≤ b.q_total)
    {s : a1g2ShadowStTy.denote} (hP : AuTGdhPosCanon32 s)
    (t : AuthQuery S) (hWire : ((authGame S).encQ t).length ≤ n)
    (hm0 : (authGame S).kind t = 0 → 1 ≤ authKindCounts b 0) :
    exactX (auTGdhAns w hw0) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w hw0 authAnsCap)
        (canonAuTGdhR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      if (authGame S).kind t = 0 then
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8820 * (canonAuthSplitNums S b).gdh.cOn +
            4000000000 * (authKindCounts b 0 + 1) + 150 * (n + 1))
      else
        min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
          (8820 * (canonAuthSplitNums S b).gdh.cOff +
            160000000 * authKindCounts b 0 + 400000000 + 30 * (n + 1)) :=
  (gdh_handle_core S b hw64 hw192 hw0 hn hq1 hP t hWire hm0).1

end Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqAuthGdhDX
