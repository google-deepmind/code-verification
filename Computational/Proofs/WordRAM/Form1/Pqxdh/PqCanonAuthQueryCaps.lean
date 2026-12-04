/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAISound
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertSig
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertGdh
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr1
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertCpa1
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertCpa2
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH

/-!
# `Res1ForAbstract.queryCaps` & `Res2ForAbstract.queryCaps` Closers for `Auth.{sig, gdh, shcr, cpa}` (`PqCanonAuthQueryCaps`)

Untrusted proof module (`std3` axioms only). Discharges the answer-bounded
`restrictAnsAt pqChalAnsBudget` / `restrictAnsAt pqPrimAnsBudget` challenger query-cap obligations
for `Auth.{sig, gdh, shcr, cpa}`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCaps

open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit RAMMacros TwoStageRAMTransducer restrictAnsAt)
open _root_.ReductionDsl (Comp GameCodec TwoStageCostedReduction Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes PrimBaseSpec QueryBudget Setup authSpec
  primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.Security (authKindCounts authPrimIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame cpaWire shcrWire)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.TwoStage (wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR reSampR2 totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  SigInHonest UnboundedAuthSide authNIO pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths canonAuthPTag canonAuthPrimC
  canonAuthPrimC_queries canonAuthPrimR2 canonAuthSigDdhR pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1g2H_inRange a1s2H_inRange
  cpaH_inRange shcrAH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampIn2
  redQueriesIn2_clampIn2 redQueriesIn_clampIn1 totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG auAuthSigDdhCapG
  nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (AuthShcrQC canonAuthHeadlineReds)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
  (shcrAuth1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindPrfCpaPrimBoundsH
  (aeadCpa1KeyKindProgH_q_prim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsBase (ImplAnsOK PrimMid2
  auPrimRestrictImpl auSigDdhRestrictImpl authMinAnsCap authMinAnsCap_le_authAnsCap
  auSide_w_pos reSampAns res2_prim_queryCaps_along)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAIDefs (BLen BaseValLev ValLev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsAISound
  (oneStage_sigDdh_implAnsOK_cap twoStage_prim_implAnsOK_cap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertSig
  (sig_fin_ok sig_handle_ok sig_init_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertGdh
  (gdh_fin_ok gdh_handle_ok gdh_init_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr1
  (shcr_cd_ok shcr_init_ok shcr_pre_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertShcr2
  (shcr_fin_ok shcr_post_ok shcr_res_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertCpa1
  (cpa_cd_ok cpa_init_ok cpa_pre_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCapsCertCpa2
  (cpa_fin_ok cpa_post_ok cpa_res_ok)

/-! ## 1. `Auth.{sig, gdh}` Parametric-`cap` `ImplAnsOK` Dischargers -/

section AuthSigGdhQueryCaps

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface
  _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface

theorem au_sig_implAnsOK_cap (S : Setup) (b : QueryBudget) {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap) (pk : Bytes) (hpk : SigInHonest pk)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    ImplAnsOK (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (auSigDdhRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)))
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b))))
        (fun _ => oa) pk) := by
  have hInR := redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b)
  exact oneStage_sigDdh_implAnsOK_cap hw hcap (clampIn1 (a1s2KindProgH S b))
    hInR.init hInR.handle hInR.finish (BLen.const 32)
    (sig_init_ok S b) (sig_handle_ok S b) (sig_fin_ok S b) pk
    (by simpa [ValLev, BaseValLev, BLen.const, BLen.eval, SigInHonest] using hpk) hFit

theorem au_gdh_implAnsOK_cap (S : Setup) (b : QueryBudget) {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap) (x : Bytes × Bytes) (hx : GdhInHonest x)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    ImplAnsOK (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw))
      (auSigDdhRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG cap)))
      (wireRedR (reSampR (pqBaseSampFn w hw)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b))))
        (fun _ => oa) x) := by
  have hInR := redQueriesIn_clampIn1 _ _ (a1g2H_inRange S b)
  exact oneStage_sigDdh_implAnsOK_cap hw hcap (clampIn1 (a1g2KindProgH S b))
    hInR.init hInR.handle hInR.finish (BLen.const 32, BLen.const 32)
    (gdh_init_ok S b) (gdh_handle_ok S b) (gdh_fin_ok S b) x
    ⟨by simpa [ValLev, BaseValLev, BLen.const, BLen.eval] using hx.1,
     by simpa [ValLev, BaseValLev, BLen.const, BLen.eval] using hx.2⟩ hFit

end AuthSigGdhQueryCaps

/-! ## 2. `Auth.shcr` (`#6`, `AuthShcrQC`) & `Auth.cpa` (`#9`, `AuthCpaQC`) 2-Stage Closers -/

section AuthShcrCpaQueryCaps

theorem au_shcr_implAnsOK_cap (S : Setup) (b : QueryBudget) {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap) (x₁ x₂ : Bytes × Bytes)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    ImplAnsOK (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (auPrimRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap)))
      (wireEval1 (reSampR2 (pqBaseSampFn w hw)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))))
        (fun _ => oa) x₁ b.q_total (shcrWire (authGame S)).cAOut.defaultVal) ∧
    (∀ (cm : PrimMid2 S w hw (clampIn2 (shcrAuth1KeyKindProgH S b))),
      cm ∈ support (simulateQ (auPrimRestrictImpl w hw)
        (wireEval1 (reSampR2 (pqBaseSampFn w hw)
          (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))))
          (fun _ => oa) x₁ b.q_total (shcrWire (authGame S)).cAOut.defaultVal)) →
      ImplAnsOK (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
        (auPrimRestrictImpl w hw)
        (reSampAns (pqBaseSampFn w hw)
          (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap)))
        (wireEval2 (reSampR2 (pqBaseSampFn w hw)
          (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))))
          cm.2 x₂ b.q_total (shcrWire (authGame S)).cAOut.defaultVal)) := by
  let M := max (max x₁.1.length x₁.2.length) (max x₂.1.length x₂.2.length)
  exact twoStage_prim_implAnsOK_cap (M := M) hw hcap (clampIn2 (shcrAuth1KeyKindProgH S b))
    (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b))
    ((⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen), (⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen))
    ((⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen), (⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen))
    (shcr_init_ok S b) (shcr_pre_ok S b) (shcr_cd_ok S b)
    (shcr_res_ok S b) (shcr_post_ok S b) (shcr_fin_ok S b)
    x₁ ⟨by dsimp [ValLev, BaseValLev, BLen.eval, M]; have := le_trans (le_max_left x₁.1.length x₁.2.length) (le_max_left _ (max x₂.1.length x₂.2.length)); omega,
        by dsimp [ValLev, BaseValLev, BLen.eval, M]; have := le_trans (le_max_right x₁.1.length x₁.2.length) (le_max_left _ (max x₂.1.length x₂.2.length)); omega⟩
    x₂ ⟨by dsimp [ValLev, BaseValLev, BLen.eval, M]; have := le_trans (le_max_left x₂.1.length x₂.2.length) (le_max_right (max x₁.1.length x₁.2.length) _); omega,
        by dsimp [ValLev, BaseValLev, BLen.eval, M]; have := le_trans (le_max_right x₂.1.length x₂.2.length) (le_max_right (max x₁.1.length x₁.2.length) _); omega⟩
    (shcrWire (authGame S)).cAOut.defaultVal hFit

theorem au_cpa_implAnsOK_cap (S : Setup) (b : QueryBudget) {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap) (x₁ : Unit) (x₂ : Option Bytes)
    {oa : OracleComp (unifSpec + authSpec S) Bool} (hFit : AllGameQueriesFit n oa) :
    ImplAnsOK (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (auPrimRestrictImpl w hw)
      (reSampAns (pqBaseSampFn w hw)
        (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap)))
      (wireEval1 (reSampR2 (pqBaseSampFn w hw)
        (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b)))
        (fun _ => oa) x₁ b.q_total (cpaWire (authGame S)).cAOut.defaultVal) ∧
    (∀ (cm : PrimMid2 S w hw (aeadCpa1KeyKindProgH S b)),
      cm ∈ support (simulateQ (auPrimRestrictImpl w hw)
        (wireEval1 (reSampR2 (pqBaseSampFn w hw)
          (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b)))
          (fun _ => oa) x₁ b.q_total (cpaWire (authGame S)).cAOut.defaultVal)) →
      ImplAnsOK (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
        (auPrimRestrictImpl w hw)
        (reSampAns (pqBaseSampFn w hw)
          (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap)))
        (wireEval2 (reSampR2 (pqBaseSampFn w hw)
          (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b)))
          cm.2 x₂ b.q_total (cpaWire (authGame S)).cAOut.defaultVal)) := by
  cases x₁
  let M := (x₂.getD []).length
  exact twoStage_prim_implAnsOK_cap (M := M) hw hcap (aeadCpa1KeyKindProgH S b) (cpaH_inRange S b)
    () (⟨0, 0, 1, 0, 0, 0, 0⟩ : BLen)
    (cpa_init_ok S b) (cpa_pre_ok S b) (cpa_cd_ok S b)
    (cpa_res_ok S b) (cpa_post_ok S b) (cpa_fin_ok S b)
    () trivial x₂
    (by rcases x₂ with _ | ct
        · trivial
        · dsimp [ValLev, BaseValLev, BLen.eval, M]; omega)
    (cpaWire (authGame S)).cAOut.defaultVal hFit

private theorem au_prim2_queryCaps_along {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 0 < w)
    (Ans : AnsPred pqAuthPrimIface)
    {rIn ch rIn2 out : Ty pqAtomicSig}
    (R0 : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      rIn .unit .bool ch rIn2 out)
    (hQ0 : R0.totalQueries authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b)
    {YOK : rIn2.denote → Prop} {Rram : TwoStageRAMTransducer}
    (wire : _root_.MainSecurity.TwoStageWireSpec (authSpec S) primSpec primSpec
      PrimBaseSpec rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    {x₁ : rIn.denote} {x₂ : rIn2.denote} (hx₂ : YOK x₂)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded wire.game b.q_total (authKindCounts b) n oa)
    (hSim : KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) Ans
      (canonAuthPrimR2 tightWidths R0) YOK wire Rram w b.q_total oa x₁)
    (hOK₁ : ImplAnsOK (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
      (auPrimRestrictImpl w hw) (reSampAns (pqBaseSampFn w hw) Ans)
      (wireEval1 (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0))
        (fun _ => oa) x₁ b.q_total wire.cAOut.defaultVal))
    (hOK₂ : ∀ (cm : PrimMid2 S w hw R0),
      cm ∈ support (simulateQ (auPrimRestrictImpl w hw)
        (wireEval1 (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0))
          (fun _ => oa) x₁ b.q_total wire.cAOut.defaultVal)) →
      ImplAnsOK (reSampI pqAuthPrimIface (pqBaseSampFn w hw))
        (auPrimRestrictImpl w hw) (reSampAns (pqBaseSampFn w hw) Ans)
        (wireEval2 (reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths R0))
          cm.2 x₂ b.q_total wire.cAOut.defaultVal)) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← Rram.eval1Kernel w RAMMacros.none wire (fun _ => oa) x₁ b.q_total
        Rram.eval2Kernel w RAMMacros.none wire mid x₂ b.q_total)
      (fun q => q.isRight = true) (primQueryBudget S b) := by
  dsimp only [PrimMid2] at hOK₂
  unfold auPrimRestrictImpl at hOK₁ hOK₂
  let fp := pqBaseSampFn w hw
  have hTot : (reSampR2 fp (canonAuthPrimR2 tightWidths R0)).totalQueries
      (I := reSampI pqAuthPrimIface fp)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b :=
    (totalQueries_reSampR2 (f := fp) (canonAuthPrimR2 tightWidths R0)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total).le.trans
      ((CanonComp.canonAuthPrimR2_totalQueries tightWidths
        (wt := authPrimIfacePrimQueryWeight) (ws := samplerZeroQueryWeight)
        (fun _ => rfl) R0 b.q_total).le.trans hQ0)
  exact res2_prim_queryCaps_along (pqAuthPrimWireSecW tightWidths) fp Ans
    (canonAuthPrimR2 tightWidths R0) wire Rram w b.q_total
    (primQueryBudget S b) hTot oa hAdv.1 x₁ x₂ hx₂ hSim hOK₁ hOK₂

theorem au_shcr_queryCaps_cap {S : Setup} {b : QueryBudget} {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap)
    {YOK : (Bytes × Bytes) → Prop} {Rshcr : TwoStageRAMTransducer}
    {x₁ x₂ : Bytes × Bytes} (hx₂ : YOK x₂)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (shcrWire (authGame S)).game b.q_total (authKindCounts b) n oa)
    (hSim : KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap))
      (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) YOK
      (shcrWire (authGame S)) Rshcr w b.q_total oa x₁) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← Rshcr.eval1Kernel w RAMMacros.none (shcrWire (authGame S))
          (fun _ => oa) x₁ b.q_total
        Rshcr.eval2Kernel w RAMMacros.none (shcrWire (authGame S)) mid x₂ b.q_total)
      (fun q => q.isRight = true)
      (primQueryBudget S b) :=
  let ⟨hOK₁, hOK₂⟩ := au_shcr_implAnsOK_cap S b hw hcap x₁ x₂ hAdv.2.2
  au_prim2_queryCaps_along hw _ (clampIn2 (shcrAuth1KeyKindProgH S b))
    ((totalQueries_clampIn2 _ _ _ _).le.trans (shcrAuth1KeyKindProgH_q_prim S b))
    (shcrWire (authGame S)) hx₂ hAdv hSim hOK₁ hOK₂

theorem au_cpa_queryCaps_cap {S : Setup} {b : QueryBudget} {w n cap : ℕ} (hw : 0 < w)
    (hcap : authMinAnsCap n ≤ cap)
    {YOK : Option Bytes → Prop} {Rcpa : TwoStageRAMTransducer}
    {x₁ : Unit} {x₂ : Option Bytes} (hx₂ : YOK x₂)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hAdv : AdvGameBounded (cpaWire (authGame S)).game b.q_total (authKindCounts b) n oa)
    (hSim : KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG cap))
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b)) YOK
      (cpaWire (authGame S)) Rcpa w b.q_total oa x₁) :
    IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget) do
        let (_, mid) ← Rcpa.eval1Kernel w RAMMacros.none (cpaWire (authGame S))
          (fun _ => oa) x₁ b.q_total
        Rcpa.eval2Kernel w RAMMacros.none (cpaWire (authGame S)) mid x₂ b.q_total)
      (fun q => q.isRight = true)
      (primQueryBudget S b) :=
  let ⟨hOK₁, hOK₂⟩ := au_cpa_implAnsOK_cap S b hw hcap x₁ x₂ hAdv.2.2
  au_prim2_queryCaps_along hw _ (aeadCpa1KeyKindProgH S b)
    (aeadCpa1KeyKindProgH_q_prim S b) (cpaWire (authGame S)) hx₂ hAdv hSim hOK₁ hOK₂

theorem authShcrQC_of_kernelSim2 (S : Setup)
    (hShcr : ∀ b w n (hs : UnboundedAuthSide S b w n) (A : BoundedAdv (AuthAdversary S) b),
      AllGameQueriesFit n A.1.run →
      ∀ (x₁ : Bytes × Bytes),
        ((shcrWire (authGame S)).cIn₁.encode x₁).length ≤ authNIO n →
        KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w (auSide_w_pos hs))
          (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
          (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b)))
          (fun y => ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
          (shcrWire (authGame S)) (canonAuthHeadlineReds S b w n).shcr w b.q_total A.1.run x₁) :
    AuthShcrQC S where
  ok b w n hs :=
    ⟨fun x₁ _x₂ hx₁ hx₂ oa hAGB hAdvOK =>
      au_shcr_queryCaps_cap
        (YOK := fun y => ((shcrWire (authGame S)).cIn₂.encode y).length ≤ authNIO n)
        (auSide_w_pos hs) (authMinAnsCap_le_authAnsCap hs.2.2.1) hx₂ hAGB
        (hShcr b w n hs ⟨⟨oa⟩, hAdvOK⟩ hAGB.2.2 x₁ hx₁)⟩

end AuthShcrCpaQueryCaps

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonAuthQueryCaps
