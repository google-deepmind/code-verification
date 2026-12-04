/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RangeSOKB2`, `PqResid2SzW` in the statements)
public import Computational.Proofs.WordRAM.Compile.PqResid2S
-- proof-setup: allow-public-import (`AuthArmHyp` in the statements)
public import Computational.Proofs.WordRAM.Compile.AuthArmPrelude
-- proof-setup: allow-public-import (`shcrAuth1KeyKindProgH` in the statements)
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm
import Computational.Proofs.WordRAM.Compile.NatRangeDispatchAuthS
import Computational.Proofs.WordRAM.Compile.ShcrPreSmallAH
import Computational.Proofs.WordRAM.Compile.ShcrPreSessAH
import Computational.Proofs.WordRAM.Compile.ShcrPostSmallAH
import Computational.Proofs.WordRAM.Compile.ShcrPostSessAH
import Computational.Proofs.WordRAM.Compile.ShcrBoundsAH
import Computational.Proofs.WordRAM.Compile.ShcrSyncAH

/-!
# Complete `RangeSOKB2` and `PqResid2SzW` assembly for `shcrAuth1KeyKindProgH` (`ShcrAssemblyH`)

Untrusted. Assembles `RangeSOKB2` and `PqResid2SzW` for `shcrAuth1KeyKindProgH S b`, discharging
all seven two-stage value-range obligations (`init`, all 12 `handlePre` arms, `chDone`, `cdLe`,
`resume`, all 12 `handlePost` arms, and `finish`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ShcrAssemblyH

open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Ty Env Expr Comp pqAtomicSig pqAtomicOps)
open _root_.SignalPqxdh (Setup QueryBudget authSpec)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface authCodec PB)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy pauseTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrAuth1KeyKindProgH shcrKindChDoneC shcrKindFinishC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.Phase (WidthOK InOK)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_cons_le sok_out_le)
open Computational.Proofs.WordRAM.Compile.NatRangeDispatchAuthS (sok_dispatchAuthQ)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif caps_of_le unif_mono)
open Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire2PP (PqResid2SzW)
open Computational.Proofs.WordRAM.Compile.PqResid2S (RangeSOKB2 reach1S reach2S reachPS
  PqResid2SzW.of_rangeSOKB2)
open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm (arm_stepLe arm_stepEq)
open Computational.Proofs.WordRAM.Compile.ShcrPreSmallAH (preCkC1 preCkC2 preCkC3 preCkC4 preCkC9
  preCkC10 preCkC11 preCkC12)
open Computational.Proofs.WordRAM.Compile.ShcrPreSessAH (preCkC5 preCkC6 preCkC7 preCkC8)
open Computational.Proofs.WordRAM.Compile.ShcrPostSmallAH (postC1 postC2 postC3 postC4 postC9
  postC10 postC11 postC12)
open Computational.Proofs.WordRAM.Compile.ShcrPostSessAH (postC5 postC6 postC7 postC8 resumeArmSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrBoundsAH (initSOKA chDoneLegSOKA finishLegSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrSyncAH (AuthArmHyp.shift sok_dropShadow1)

/-- Atomic state type of `shcrAuth1KeyKindProgH`. -/
abbrev shcrStTyA : Ty pqAtomicSig := .prod (embedTy shcrStTy) roBothAvlTy

/-- The hoisted two-stage shcr Auth kind reduction. -/
abbrev shcrRH (S : Setup) (b : QueryBudget) := shcrAuth1KeyKindProgH S b

/-- Stage-1 state shape after `k` `handlePre` steps. -/
abbrev shcrσ1A (cap : pqAtomicSig.Base → Nat → Nat) (Bk0 Nk0 δ k : Nat) : Shp shcrStTyA :=
  Shp.unif cap (Bk0 + k * δ) (Nk0 + k * δ) shcrStTyA

/-- Stage-2 state shape after `j` `handlePost` steps (starting at `q₁ + 1` steps after `Bk0`). -/
abbrev shcrσ2A (cap : pqAtomicSig.Base → Nat → Nat) (Bk0 Nk0 δ q₁ j : Nat) : Shp shcrStTyA :=
  Shp.unif cap (Bk0 + (q₁ + 1 + j) * δ) (Nk0 + (q₁ + 1 + j) * δ) shcrStTyA

/-- Paused state shape (bounded by `q₁` stage-1 steps). -/
abbrev shcrσPA (cap : pqAtomicSig.Base → Nat → Nat) (Bk0 Nk0 δ q₁ : Nat) : Shp shcrStTyA :=
  Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) shcrStTyA

/-- Paused payload shape. -/
abbrev shcrπA (cap : pqAtomicSig.Base → Nat → Nat) (Bk0 Nk0 δ q₁ : Nat) : Shp (embedTy pauseTy) :=
  Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (embedTy pauseTy)

private theorem sok_cons3_le {w : Nat}
    {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {A : AnsPred pqAuthPrimIface}
    {t1 t2 t3 r : Ty pqAtomicSig} {s1 : Shp t1} {s2 : Shp t2} {s3 s3' : Shp t3} {U : Shp r}
    {C : Comp pqAtomicOps pqAuthPrimIface [t1, t2, t3] r}
    (h3 : Shp.Le t3 s3 s3') (h : SOK w enc A (.cons s1 (.cons s2 (.cons s3' .nil))) C U) :
    SOK w enc A (.cons s1 (.cons s2 (.cons s3 .nil))) C U := by
  intro ρ hρ; rcases ρ with (_ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩)
  exact h (.cons x1 (.cons x2 (.cons x3 .nil))) ⟨hρ.1, hρ.2.1, sat_mono enc t3 s3 s3' x3 h3 hρ.2.2.1, trivial⟩

/-- Derive step-indexed `AuthArmHyp` at every `k ≤ M` from a single `AuthArmHyp` with headroom `(M + 1) * δ`. -/
theorem authArmHyp_of_total {w : Nat} {cap : pqAtomicSig.Base → Nat → Nat} {B_A : Nat}
    {S : Setup} {b : QueryBudget} {Bp Np Bk0 Nk0 δ M Bm Nm Kio : Nat}
    (hδ : 536870912 ≤ δ) (h0 : AuthArmHyp w cap B_A S b Bp Np Bk0 Nk0 ((M + 1) * δ) Bm Nm Kio)
    {k : Nat} (hk : k ≤ M) :
    AuthArmHyp w cap B_A S b Bp Np (Bk0 + k * δ) (Nk0 + k * δ) δ Bm Nm Kio :=
  AuthArmHyp.shift h0 hδ (by have := Nat.mul_le_mul_right δ (Nat.succ_le_succ hk); rw [Nat.succ_mul] at this; omega)

/-- Pre-arm output glue: `unif (Bk0 + k * δ + δ)` sits below `((U1, σ1 (k + 1)), (Uch, (πA, σP)))`. -/
theorem shcr_preOutLe (cap : pqAtomicSig.Base → Nat → Nat)
    (hm : ∀ x B B', B ≤ B' → cap x B ≤ cap x B') (S : Setup) (Bk0 Nk0 δ q₁ k : Nat) (hk : k < q₁) :
    Shp.Le
      (.sum (.prod (authCodec S).R shcrStTyA) (.prod (PB 1568) (.prod (embedTy pauseTy) shcrStTyA)))
      (Shp.unif cap (Bk0 + k * δ + δ) (Nk0 + k * δ + δ) _)
      ((Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (authCodec S).R, shcrσ1A cap Bk0 Nk0 δ (k + 1)),
       (Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (PB 1568),
        (shcrπA cap Bk0 Nk0 δ q₁, shcrσPA cap Bk0 Nk0 δ q₁))) :=
  ⟨⟨unif_mono cap hm (arm_stepLe k q₁ δ hk Bk0) (arm_stepLe k q₁ δ hk Nk0) _,
    unif_mono cap hm (arm_stepEq k δ Bk0) (arm_stepEq k δ Nk0) _⟩,
   ⟨unif_mono cap hm (arm_stepLe k q₁ δ hk Bk0) (arm_stepLe k q₁ δ hk Nk0) _,
    ⟨unif_mono cap hm (arm_stepLe k q₁ δ hk Bk0) (arm_stepLe k q₁ δ hk Nk0) _,
     unif_mono cap hm (arm_stepLe k q₁ δ hk Bk0) (arm_stepLe k q₁ δ hk Nk0) _⟩⟩⟩

/-- Post-arm output glue: `unif (Bk + δ)` at `k = q₁ + 1 + j` (`j < q₂`) sits below `(U2, σ2 (j + 1))`. -/
theorem shcr_postOutLe (cap : pqAtomicSig.Base → Nat → Nat)
    (hm : ∀ x B B', B ≤ B' → cap x B ≤ cap x B') (S : Setup) (Bk0 Nk0 δ q₁ q₂ j : Nat) (hj : j < q₂) :
    Shp.Le (.prod (authCodec S).R shcrStTyA)
      (Shp.unif cap (Bk0 + (q₁ + 1 + j) * δ + δ) (Nk0 + (q₁ + 1 + j) * δ + δ) _)
      (Shp.unif cap (Bk0 + (q₁ + 1 + q₂) * δ) (Nk0 + (q₁ + 1 + q₂) * δ) (authCodec S).R,
       shcrσ2A cap Bk0 Nk0 δ q₁ (j + 1)) := by
  have heq : q₁ + 1 + (j + 1) = (q₁ + 1 + j) + 1 := by omega
  exact ⟨unif_mono cap hm (arm_stepLe _ _ δ (by omega) Bk0) (arm_stepLe _ _ δ (by omega) Nk0) _,
    unif_mono cap hm (heq ▸ arm_stepEq (q₁ + 1 + j) δ Bk0) (heq ▸ arm_stepEq (q₁ + 1 + j) δ Nk0) _⟩

/-- `SOK` of `shcrKindChDoneC` at stage-1 step `k ≤ q₁`. -/
theorem shcr_chDoneSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk0 Nk0 δ Bm Nm Kio q₁ k : Nat)
    (A : AnsPred pqAuthPrimIface) (hk : k ≤ q₁)
    (h : AuthArmHyp w cap B_A S b Bp Np (Bk0 + k * δ) (Nk0 + k * δ) δ Bm Nm Kio)
    (hH : (pqOpHooks cap).Sound sEnc) (bA : Shp .bool) :
    SOK w sEnc A (.cons (shcrσ1A cap Bk0 Nk0 δ k) (.cons bA .nil))
      (shcrKindChDoneC S (AuthKindFuels.ofBudget S b))
      (Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (PB 1568)) := by
  have hle : k * δ ≤ q₁ * δ := Nat.mul_le_mul_right δ hk
  refine sok_out_le (unif_mono cap h.hm (by omega) (by omega) (PB 1568)) <|
    sok_dropShadow1 (pqOpHooks cap) hH
      (caps_of_le w _ _ _ (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _) (h.hCM _ (by decide)))
      (chDoneLegSOKA w cap S b (Bk0 + k * δ) (Nk0 + k * δ) sEnc A hH bA)

/-- `SOK` of `shcrKindFinishC` at stage-2 step `j ≤ q₂`. -/
theorem shcr_finishSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk0 Nk0 δ Bm Nm Kio q₁ q₂ j : Nat)
    (A : AnsPred pqAuthPrimIface) (hj : j ≤ q₂)
    (h : AuthArmHyp w cap B_A S b Bp Np (Bk0 + (q₁ + 1 + j) * δ) (Nk0 + (q₁ + 1 + j) * δ) δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound sEnc A)
    (bA : Shp .bool) {yA : Shp (.prod (PB 32) (PB 1568))}
    (hyA : Shp.Le _ yA (Shp.unif cap Bp Np (.prod (PB 32) (PB 1568)))) :
    SOK w sEnc A (.cons (shcrσ2A cap Bk0 Nk0 δ q₁ j) (.cons bA (.cons yA .nil)))
      (shcrKindFinishC S (AuthKindFuels.ofBudget S b))
      (Shp.unif cap (Bk0 + (q₁ + q₂ + 2) * δ) (Nk0 + (q₁ + q₂ + 2) * δ) (PB 1568)) :=
  sok_cons3_le hyA <| sok_out_le
    (unif_mono cap h.hm (arm_stepLe _ _ δ (by omega) Bk0) (arm_stepLe _ _ δ (by omega) Nk0) _) <|
    sok_dropShadow1 (pqOpHooks cap) hH
      (caps_of_le w _ _ _ (unif_mono cap h.hm (by have := h.hBk; omega) (by have := h.hNk; omega) _) (h.hCM _ (by decide)))
      (finishLegSOKA w cap B_A S b Bp Np (Bk0 + (q₁ + 1 + j) * δ) (Nk0 + (q₁ + 1 + j) * δ)
        δ Bm Nm Kio sEnc A h E hE hEδ hH hS hA bA)

/-- **`RangeSOKB2` for `shcrAuth1KeyKindProgH S b`**, with all 7 obligations completely discharged. -/
theorem shcr_rangeSOKB2H (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk0 Nk0 δ Bm Nm Kio q₁ q₂ : Nat)
    (A : AnsPred pqAuthPrimIface) (E : Nat) (hE : 16384 ≤ E) (hEδ : 131072 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound sEnc A)
    (hSendTot : min b.q_total S.N_send_tot ≤ Nk0)
    (hArm : ∀ k, k ≤ q₁ + q₂ + 1 →
      AuthArmHyp w cap B_A S b Bp Np (Bk0 + k * δ) (Nk0 + k * δ) δ Bm Nm Kio)
    {Bq Nq : Nat} (hBq : Bq ≤ Bp) (hNq : Nq ≤ Np)
    {xA : Shp (.prod (PB 1568) (PB 3168))}
    (hxA : Shp.Le _ xA (Shp.unif cap Bp Np (.prod (PB 1568) (PB 3168))))
    (bA : Shp .bool) {yA : Shp (.prod (PB 32) (PB 1568))}
    (hyA : Shp.Le _ yA (Shp.unif cap Bp Np (.prod (PB 32) (PB 1568)))) :
    RangeSOKB2 w A (shcrAuth1KeyKindProgH S b) q₁ q₂
      (shcrσ1A cap Bk0 Nk0 δ) (shcrσ2A cap Bk0 Nk0 δ q₁)
      (shcrσPA cap Bk0 Nk0 δ q₁) (shcrπA cap Bk0 Nk0 δ q₁)
      xA (Shp.unif cap Bq Nq (authCodec S).Q) bA yA
      (Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (authCodec S).R)
      (Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (PB 1568))
      (Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (PB 1568))
      (Shp.unif cap (Bk0 + (q₁ + 1 + q₂) * δ) (Nk0 + (q₁ + 1 + q₂) * δ) (authCodec S).R)
      (Shp.unif cap (Bk0 + (q₁ + q₂ + 2) * δ) (Nk0 + (q₁ + q₂ + 2) * δ) (PB 1568)) := by
  have hm := (hArm 0 (Nat.zero_le _)).hm
  have hE1 : 65536 * E ≤ δ := by omega
  have hQle : ∀ t, Shp.Le t (Shp.unif cap Bq Nq t) (Shp.unif cap Bp Np t) :=
    fun t => unif_mono cap hm hBq hNq t
  exact
    { init :=
        ⟨Shp.unif cap Bk0 Nk0 (.prod .unit shcrStTyA),
         sok_cons_le hxA (initSOKA w cap B_A S b Bp Np Bk0 Nk0 δ Bm Nm Kio sEnc A
           (by simpa only [Nat.zero_mul, Nat.add_zero] using hArm 0 (Nat.zero_le _)) hSendTot hH),
         unif_mono cap hm (by omega) (by omega) _⟩
      pre := fun k hk => by
        have hkArm := hArm k (by omega)
        have hOut := shcr_preOutLe cap hm S Bk0 Nk0 δ q₁ k hk
        exact sok_dispatchAuthQ (pqOpHooks cap) hH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trivial
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC1 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC2 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC3 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC4 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC5 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hEδ hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC6 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hEδ hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC7 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hEδ hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC8 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hEδ hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC9 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC10 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC11 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (preCkC12 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hkArm E hE hE1 hH hS hA _)))
      cd := fun k hk => shcr_chDoneSOKA w cap B_A S b Bp Np Bk0 Nk0 δ Bm Nm Kio q₁ k A hk (hArm k (by omega)) hH bA
      cdLe := fun k hk => by
        have : k * δ ≤ (q₁ + 1 + 0) * δ := Nat.mul_le_mul_right δ (by omega)
        exact unif_mono cap hm (by omega) (by omega) _
      res := sok_out_le
        ⟨unif_mono cap hm (arm_stepLe _ _ δ (by omega) Bk0) (arm_stepLe _ _ δ (by omega) Nk0) _,
         unif_mono cap hm (by simpa only [Nat.add_zero] using arm_stepEq q₁ δ Bk0)
           (by simpa only [Nat.add_zero] using arm_stepEq q₁ δ Nk0) _⟩
        (sok_cons3_le hyA (resumeArmSOKA w cap B_A S b Bp Np (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) δ Bm Nm Kio sEnc A
          (hArm q₁ (by omega)) E hE hEδ hH hS hA))
      post := fun j hj => by
        have hjArm := hArm (q₁ + 1 + j) (by omega)
        have hOut := shcr_postOutLe cap hm S Bk0 Nk0 δ q₁ q₂ j hj
        exact sok_dispatchAuthQ (pqOpHooks cap) hH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trivial
          (sok_out_le hOut (sok_cons_le (hQle _) (postC1 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC2 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC3 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC4 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC5 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hEδ hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC6 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hEδ hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC7 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hEδ hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC8 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hEδ hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC9 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC10 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC11 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hE1 hH hS hA _)))
          (sok_out_le hOut (sok_cons_le (hQle _) (postC12 w cap B_A S b Bp Np _ _ δ Bm Nm Kio sEnc A hjArm E hE hE1 hH hS hA _)))
      fin := fun j hj => shcr_finishSOKA w cap B_A S b Bp Np Bk0 Nk0 δ Bm Nm Kio q₁ q₂ j A hj
        (hArm (q₁ + 1 + j) (by omega)) E hE hE1 hH hS hA bA hyA }

/-- **`PqResid2SzW` for `shcrAuth1KeyKindProgH S b`**, assembled from `shcr_rangeSOKB2H`. -/
theorem shcr_pqResid2H (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat)
    (S : Setup) (b : QueryBudget) (Bp Np Bk0 Nk0 δ Bm Nm Kio q₁ q₂ Wb Kb : Nat)
    (A : AnsPred pqAuthPrimIface) (E : Nat) (hE : 16384 ≤ E) (hEδ : 131072 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound sEnc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound sEnc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound sEnc A)
    (hSendTot : min b.q_total S.N_send_tot ≤ Nk0)
    (hArm : ∀ k, k ≤ q₁ + q₂ + 1 →
      AuthArmHyp w cap B_A S b Bp Np (Bk0 + k * δ) (Nk0 + k * δ) δ Bm Nm Kio)
    {Bq Nq : Nat} (hBq : Bq ≤ Bp) (hNq : Nq ≤ Np)
    {M : RAMMacros} {Q_in : (authSpec S).Domain → Prop}
    {YOK : (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).denote → Prop}
    {EX : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps pqAuthPrimIface}
    {ccI ccP ccC ccR ccO ccF : CodecCode pqAtomicSig} {HB xI xP xC xR xO xF Δ : Nat}
    {x : (Ty.prod (PB 1568) (PB 3168) : Ty pqAtomicSig).denote}
    {xA : Shp (.prod (PB 1568) (PB 3168))}
    (hxA : Shp.Le _ xA (Shp.unif cap Bp Np (.prod (PB 1568) (PB 3168))))
    (bA : Shp (Ty.bool : Ty pqAtomicSig))
    {yA : Shp (.prod (PB 32) (PB 1568))}
    (hyA : Shp.Le _ yA (Shp.unif cap Bp Np (.prod (PB 32) (PB 1568))))
    (hx : Sat sEnc (.prod (PB 1568) (PB 3168)) xA x)
    (hQ : ∀ t, Q_in t → Sat sEnc (authCodec S).Q (Shp.unif cap Bq Nq (authCodec S).Q) ((authCodec S).qenc t))
    (hb : ∀ b' : (Ty.bool : Ty pqAtomicSig).denote, Sat sEnc .bool bA b')
    (hY : ∀ y, YOK y → Sat sEnc (.prod (PB 32) (PB 1568)) yA y)
    (envInit : ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons x .nil))
    (envPre : ∀ k (s : shcrStTyA.denote) t, k < q₁ → Sat sEnc shcrStTyA (shcrσ1A cap Bk0 Nk0 δ k) s → Q_in t →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (envCD : ∀ k (s : shcrStTyA.denote) (b' : (Ty.bool : Ty pqAtomicSig).denote), k ≤ q₁ → Sat sEnc shcrStTyA (shcrσ1A cap Bk0 Nk0 δ k) s →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons b' .nil)))
    (envRes : ∀ (pv : (embedTy pauseTy).denote) (s : shcrStTyA.denote) (y : (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).denote),
      YOK y → Sat sEnc (embedTy pauseTy) (shcrπA cap Bk0 Nk0 δ q₁) pv →
      Sat sEnc shcrStTyA (shcrσPA cap Bk0 Nk0 δ q₁) s →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons pv (.cons y .nil))))
    (envPost : ∀ j (s : shcrStTyA.denote) t, j < q₂ → Sat sEnc shcrStTyA (shcrσ2A cap Bk0 Nk0 δ q₁ j) s → Q_in t →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (envFin : ∀ j (s : shcrStTyA.denote) (b' : (Ty.bool : Ty pqAtomicSig).denote) (y : (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).denote),
      YOK y → j ≤ q₂ → Sat sEnc shcrStTyA (shcrσ2A cap Bk0 Nk0 δ q₁ j) s →
      ∃ W0, W0 ≤ Wb ∧ Env.Fits W0 (.cons s (.cons b' (.cons y .nil))))
    (blobInit : (Ty.prod (PB 1568) (PB 3168) : Ty pqAtomicSig).BaseFits Kb x)
    (blobPre : ∀ k (s : shcrStTyA.denote) t, k < q₁ → Sat sEnc shcrStTyA (shcrσ1A cap Bk0 Nk0 δ k) s → Q_in t →
      shcrStTyA.BaseFits Kb s ∧ (authCodec S).Q.BaseFits Kb ((authCodec S).qenc t))
    (blobCD : ∀ k (s : shcrStTyA.denote) (b' : (Ty.bool : Ty pqAtomicSig).denote), k ≤ q₁ → Sat sEnc shcrStTyA (shcrσ1A cap Bk0 Nk0 δ k) s →
      shcrStTyA.BaseFits Kb s ∧ (Ty.bool : Ty pqAtomicSig).BaseFits Kb b')
    (blobRes : ∀ (pv : (embedTy pauseTy).denote) (s : shcrStTyA.denote) (y : (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).denote),
      YOK y → Sat sEnc (embedTy pauseTy) (shcrπA cap Bk0 Nk0 δ q₁) pv →
      Sat sEnc shcrStTyA (shcrσPA cap Bk0 Nk0 δ q₁) s →
      shcrStTyA.BaseFits Kb s ∧ (embedTy pauseTy).BaseFits Kb pv ∧ (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).BaseFits Kb y)
    (blobPost : ∀ j (s : shcrStTyA.denote) t, j < q₂ → Sat sEnc shcrStTyA (shcrσ2A cap Bk0 Nk0 δ q₁ j) s → Q_in t →
      shcrStTyA.BaseFits Kb s ∧ (authCodec S).Q.BaseFits Kb ((authCodec S).qenc t))
    (blobFin : ∀ j (s : shcrStTyA.denote) (b' : (Ty.bool : Ty pqAtomicSig).denote) (y : (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).denote),
      YOK y → j ≤ q₂ → Sat sEnc shcrStTyA (shcrσ2A cap Bk0 Nk0 δ q₁ j) s →
      shcrStTyA.BaseFits Kb s ∧ (Ty.bool : Ty pqAtomicSig).BaseFits Kb b' ∧ (Ty.prod (PB 32) (PB 1568) : Ty pqAtomicSig).BaseFits Kb y)
    (widthI : WidthOK w HB Δ (q₁ + q₂ + 1) ccI.tS)
    (widthP : WidthOK w HB Δ (q₁ + q₂ + 1) ccP.tS)
    (widthC : WidthOK w HB Δ (q₁ + q₂ + 1) ccC.tS)
    (widthR : WidthOK w HB Δ (q₁ + q₂ + 1) ccR.tS)
    (widthO : WidthOK w HB Δ (q₁ + q₂ + 1) ccO.tS)
    (widthF : WidthOK w HB Δ (q₁ + q₂ + 1) ccF.tS)
    (ΔInit : ccI.tD + (35 * (shcrRH S b).init.cost + xI) ≤ Δ)
    (ΔPre : ccP.tD + (35 * (shcrRH S b).handlePre.cost + xP) + 2 ≤ Δ)
    (ΔCD : ccC.tD + (35 * (shcrRH S b).chDone.cost + xC) ≤ Δ)
    (ΔRes : ccR.tD + (35 * (shcrRH S b).resume.cost + xR) ≤ Δ)
    (ΔPost : ccO.tD + (35 * (shcrRH S b).handlePost.cost + xO) ≤ Δ)
    (ΔFin : ccF.tD + (35 * (shcrRH S b).finish.cost + xF) ≤ Δ)
    (inX : ValFitsW w sEnc (.prod (PB 1568) (PB 3168)) x ∧
      InOK w HB (@BitCodec.encode _ ((Ty.prod (PB 1568) (PB 3168) : Ty pqAtomicSig).wordCodec w) x)) :
    PqResid2SzW w M A Q_in YOK EX EC (shcrRH S b) ccI ccP ccC ccR ccO ccF
      HB xI xP xC xR xO xF Δ
      (reach1S q₁ (shcrσ1A cap Bk0 Nk0 δ))
      (reach2S q₂ (shcrσ2A cap Bk0 Nk0 δ q₁))
      (reachPS (shcrσPA cap Bk0 Nk0 δ q₁) (shcrπA cap Bk0 Nk0 δ q₁))
      q₁ q₂ x Wb Kb :=
  PqResid2SzW.of_rangeSOKB2 (R := shcrRH S b)
    (shcrσ1A cap Bk0 Nk0 δ) (shcrσ2A cap Bk0 Nk0 δ q₁)
    (shcrσPA cap Bk0 Nk0 δ q₁) (shcrπA cap Bk0 Nk0 δ q₁)
    xA (Shp.unif cap Bq Nq (authCodec S).Q) bA yA
    (Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (authCodec S).R)
    (Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (PB 1568))
    (Shp.unif cap (Bk0 + q₁ * δ) (Nk0 + q₁ * δ) (PB 1568))
    (Shp.unif cap (Bk0 + (q₁ + 1 + q₂) * δ) (Nk0 + (q₁ + 1 + q₂) * δ) (authCodec S).R)
    (Shp.unif cap (Bk0 + (q₁ + q₂ + 2) * δ) (Nk0 + (q₁ + q₂ + 2) * δ) (PB 1568))
    (shcr_rangeSOKB2H w cap B_A S b Bp Np Bk0 Nk0 δ Bm Nm Kio q₁ q₂ A E hE hEδ hH hS hA
      hSendTot hArm hBq hNq hxA bA hyA)
    hx hQ hb hY envInit envPre envCD envRes envPost envFin
    blobInit blobPre blobCD blobRes blobPost blobFin
    widthI widthP widthC widthR widthO widthF ΔInit ΔPre ΔCD ΔRes ΔPost ΔFin inX

end Computational.Proofs.WordRAM.Compile.ShcrAssemblyH
