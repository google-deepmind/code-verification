/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnSendT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnSendF -- proof-setup: allow-public-import

/-!
# Internal Recv-Arm `dynX` Polynomial Contract for `#18 PQ-AU-SIM-mk` (`AuthMkRecvBound`)

Untrusted proof-side glue (`Computational/Proofs/`, `std3` axioms only).

Defines the internal `Prop` bundle `MkRecvArmBound` (and coefficient check `RecvPolySmall`) targeted
by the hand-cut `armRecv` certificates (H5 / H3) and consumed internally by `PqCanonAuthMkSimBase` /
`PqCanonAuthMkSim`. `MkRecvArmBound` is strictly internal and is discharged within the
simulation proof (never exposed in any headline statement).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkRecvBound

open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (canonAuMkR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (MkStTy auMkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (FuelPoly compLoopCaps evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (MkDynStInv)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOn (ArmLe IsSendRecvAuthQ armRecv
  armSend canonAuMk_handle_exactX_le_onArmsT onEnvShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs (armLe_of_cert armSend_caps
  basePoly base_armLe recvCaps recvCaps_ok recvTagsF recvTagsT sendCaps_ok sendPoly sendTags)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnSendF (armSend_cert_false)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnSendT (armSend_cert_true)

/-- Coefficient envelope for `recvPolyT` / `recvPolyF` fitting inside both uniform `xOn` and
kind-split `mkKs[0]` at `q_cap ≤ 2 ^ 20` (`Lq = q_cap / 9 ≤ 116508`). -/
@[expose] def RecvPolySmall (p : FuelPoly) : Bool :=
  decide (p.c + 116508 * p.kL ≤ 7000000000 ∧
    p.kOn + p.kDh + 116508 * (p.kOnL + p.kDhL) ≤ 3950000000 ∧
    p.kOn2 = 0 ∧ p.kDh2 = 0 ∧ p.kRo ≤ 500000 ∧ p.kH ≤ 40000000 ∧ p.kHL ≤ 200)

theorem sendPoly_recvPolySmall : RecvPolySmall sendPoly = true := by decide

/-- Internal existential `Prop` interface for the `armRecv` (`opk = true` / `false`) `ArmLe`
bounds. Accepts hand-cut `bind`-split `ArmLe` proofs directly (as well as monolithic `evalCompDXG`
certificates via `mkRecvArmBound_of_certs`). -/
@[expose] def MkRecvArmBound : Prop :=
  ∃ recvPolyT recvPolyF : FuelPoly,
    RecvPolySmall recvPolyT = true ∧
    RecvPolySmall recvPolyF = true ∧
    ∀ (S : Setup) (w : ℕ), 64 ≤ w → w ≤ 192 → ∀ (F : AuthKindFuels) (Lq : ℕ) (opk : Bool),
      ArmLe S w Lq ((if opk then recvPolyT else recvPolyF).eval F F.M_dh Lq)
        (armRecv S F opk)

/-- Constructor for hand-cut `armRecv` `ArmLe` proofs (`opk = true` and `opk = false`). -/
theorem mkRecvArmBound_of_armLe (recvPolyT recvPolyF : FuelPoly)
    (hSmallT : RecvPolySmall recvPolyT = true)
    (hSmallF : RecvPolySmall recvPolyF = true)
    (hArmT : ∀ (S : Setup) (w : ℕ), 64 ≤ w → w ≤ 192 → ∀ (F : AuthKindFuels) (Lq : ℕ),
      ArmLe S w Lq (recvPolyT.eval F F.M_dh Lq) (armRecv S F true))
    (hArmF : ∀ (S : Setup) (w : ℕ), 64 ≤ w → w ≤ 192 → ∀ (F : AuthKindFuels) (Lq : ℕ),
      ArmLe S w Lq (recvPolyF.eval F F.M_dh Lq) (armRecv S F false)) :
    MkRecvArmBound :=
  ⟨recvPolyT, recvPolyF, hSmallT, hSmallF, fun S w hw hw2 F Lq opk => by
    cases opk
    · exact hArmF S w hw hw2 F Lq
    · exact hArmT S w hw hw2 F Lq⟩

/-- Constructor from monolithic `evalCompDXG` certificates. -/
theorem mkRecvArmBound_of_certs (recvPolyT recvPolyF : FuelPoly)
    (hSmallT : RecvPolySmall recvPolyT = true)
    (hSmallF : RecvPolySmall recvPolyF = true)
    (armRecv_caps : ∀ (S : Setup) (F : AuthKindFuels) (opk : Bool),
      compLoopCaps (canonPrfMkC tightWidths (armRecv S F opk)) = recvCaps S F opk)
    (armRecv_cert_true : ∀ (S : Setup) (F : AuthKindFuels),
      (evalCompDXG auMkOpH auMkRawCH recvTagsT (onEnvShp S _)
        (canonPrfMkC tightWidths (armRecv S F true))).map (·.1) = some recvPolyT)
    (armRecv_cert_false : ∀ (S : Setup) (F : AuthKindFuels),
      (evalCompDXG auMkOpH auMkRawCH recvTagsF (onEnvShp S _)
        (canonPrfMkC tightWidths (armRecv S F false))).map (·.1) = some recvPolyF) :
    MkRecvArmBound :=
  mkRecvArmBound_of_armLe recvPolyT recvPolyF hSmallT hSmallF
    (fun S _ hw hw2 F Lq => armLe_of_cert S hw hw2 F Lq _ recvTagsT recvPolyT
      (armRecv_cert_true S F) (by rw [armRecv_caps S F]; exact recvCaps_ok S F _ true))
    (fun S _ hw hw2 F Lq => armLe_of_cert S hw hw2 F Lq _ recvTagsF recvPolyF
      (armRecv_cert_false S F) (by rw [armRecv_caps S F]; exact recvCaps_ok S F _ false))

/-- Kind-`0` per-step `exactX` bound from `MkRecvArmBound`: on non-send/recv arms `≤ basePoly.eval`,
and on send/recv arms (`IsSendRecvAuthQ t`) `≤ max sendPoly (max recvPolyT recvPolyF)` (avoiding
cross-term inflation between `sendPoly.c` and `recvPoly.kL`). -/
theorem canonAuMk_handle_exactX_le_kindOn_of_mkRecv (hRecv : MkRecvArmBound) :
    ∃ recvPolyT recvPolyF : FuelPoly,
      RecvPolySmall recvPolyT = true ∧
      RecvPolySmall recvPolyF = true ∧
      ∀ (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw2 : w ≤ 192)
        {Lq : ℕ} {s : MkStTy.denote} (t : AuthQuery S),
        (authGame S).kind t = 0 → MkDynStInv Lq s → ((authGame S).encQ t).length / 9 ≤ Lq →
        exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w (by omega) authAnsCap)
            (canonAuMkR S b w (by omega)).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
          if IsSendRecvAuthQ t then
            max (sendPoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq)
              (max (recvPolyT.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq)
                (recvPolyF.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq))
          else
            basePoly.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh Lq := by
  obtain ⟨recvPolyT, recvPolyF, hST, hSF, hArm⟩ := hRecv
  refine ⟨recvPolyT, recvPolyF, hST, hSF, fun S b {w} hw hw2 {Lq} {s} t hk hs hq => ?_⟩
  set F := AuthKindFuels.ofBudget S b
  have hB := base_armLe S hw hw2 F Lq
  have hS : ∀ opk, ArmLe S w Lq
      (max (sendPoly.eval F F.M_dh Lq) (max (recvPolyT.eval F F.M_dh Lq) (recvPolyF.eval F F.M_dh Lq)))
      (armSend S F opk) := by
    intro opk ρ hρ
    refine (armLe_of_cert S hw hw2 F Lq _ sendTags sendPoly ?_
      (by rw [armSend_caps]; exact sendCaps_ok S F _) ρ hρ).trans (Nat.le_max_left _ _)
    cases opk
    · exact armSend_cert_false S F
    · exact armSend_cert_true S F
  have hR : ∀ opk, ArmLe S w Lq
      (max (sendPoly.eval F F.M_dh Lq) (max (recvPolyT.eval F F.M_dh Lq) (recvPolyF.eval F F.M_dh Lq)))
      (armRecv S F opk) := by
    intro opk ρ hρ
    cases opk
    · exact (hArm S w hw hw2 F Lq false ρ hρ).trans
        ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
    · exact (hArm S w hw hw2 F Lq true ρ hρ).trans
        ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  exact canonAuMk_handle_exactX_le_onArmsT S b (by omega) hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1
    hB.2.2.2.2.1 hB.2.2.2.2.2 hS hR t hk hs hq

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkRecvBound
