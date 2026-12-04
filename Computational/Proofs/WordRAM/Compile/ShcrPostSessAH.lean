/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AuthArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AuthGlueH
import Computational.Proofs.WordRAM.Compile.ShcrArmsSessAH
import Computational.Proofs.WordRAM.Compile.ShcrArmsSessSendFAH
import Computational.Proofs.WordRAM.Compile.ShcrArmsSessAccTAH
import Computational.Proofs.WordRAM.Compile.ShcrArmsSessAccFAH
import Computational.Proofs.WordRAM.Compile.ShcrResumeAH
import Computational.Proofs.WordRAM.Compile.ShcrSyncAH
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-!
# `NatRange` SOK session arms of `shcrKindHandlePostC` and `shcrKindResumeC` (`ShcrPostSessAH`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ShcrPostSessAH

open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp)
open Computational.Proofs.WordRAM.Compile.AuthGlueH (sok_liftAuthPrim1_bind)
open Computational.Proofs.WordRAM.Compile.ShcrArmsSessAH (sendOpkSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrArmsSessSendFAH (sendNoOpkSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrArmsSessAccTAH (acceptOpkSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrArmsSessAccFAH (acceptNoOpkSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrResumeAH (resumeSOKA)
open Computational.Proofs.WordRAM.Compile.ShcrSyncAH (AuthArmHyp.shift sok_syncShcrShadowResp)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm (shcr_postSess_unif auth_caps_unif)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif unif_mono)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK sok_out_le)
open _root_.ReductionDsl (Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface PB authCodec)
open _root_.SignalPqxdh.LegacyCosted (B)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy sendQTy recvQTy pauseTy SCS letV)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels roBothAvlTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (liftAuthPrim1 syncShcrShadowRespC shcrSendKC shcrAcceptKB shcrKindResumeC)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy)

shcr_post_sess_arm postC5 sendQTy
  (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
    shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x)
  sendOpkSOKA

shcr_post_sess_arm postC6 sendQTy
  (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
    shcrSendKC S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x)
  sendNoOpkSOKA

shcr_post_sess_arm postC7 recvQTy
  (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
    shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro true s x)
  acceptOpkSOKA

shcr_post_sess_arm postC8 recvQTy
  (letV (.fst (.var .zero)) fun s => letV (.snd (.var (.succ .zero))) fun x =>
    shcrAcceptKB S (AuthKindFuels.ofBudget S b).K_on (AuthKindFuels.ofBudget S b).K_ro false s x)
  acceptNoOpkSOKA

/-- `SOK` of `shcrKindResumeC` from `(σP, πA)` at `(Bk, Nk)` and `yA` at `(Bp, Np)`. -/
theorem resumeArmSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup)
    (b : QueryBudget) (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 131072 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A) :
    SOK w enc A
      (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy))
        (.cons (Shp.unif cap Bk Nk (embedTy pauseTy))
          (.cons (Shp.unif cap Bp Np (.prod (PB 32) (PB 1568))) .nil)))
      (shcrKindResumeC S (AuthKindFuels.ofBudget S b))
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.prod (authCodec S).R (.prod (embedTy shcrStTy) roBothAvlTy))) := by
  let δ₁ := 65536 * E; let δ₂ := δ - δ₁
  have h1 : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ₁ Bm Nm Kio := by
    simpa only [Nat.add_zero] using AuthArmHyp.shift h (d := 0) (δ' := δ₁) (by omega) (by omega)
  have h2 : AuthArmHyp w cap B_A S b Bp Np (Bk + δ₁) (Nk + δ₁) δ₂ Bm Nm Kio :=
    AuthArmHyp.shift h (d := δ₁) (δ' := δ₂) (by omega) (by omega)
  unfold shcrKindResumeC
  refine sok_out_le (unif_mono cap h.hm (show Bk + δ₁ + δ₂ ≤ Bk + δ by omega)
    (show Nk + δ₁ + δ₂ ≤ Nk + δ by omega) _) ?_
  refine sok_liftAuthPrim1_bind (pqOpHooks cap) hH
    (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy (.prod pauseTy (.prod (B 32) (B 1568))))))
    (Shp.unif cap (Bk + δ₁) (Nk + δ₁) (embedTy SCS))
    ⟨trivial, ⟨trivial, trivial⟩⟩
    ⟨le_refl _ _, ⟨le_refl _ _, unif_mono cap h.hm h.hBp h.hNp (embedTy (.prod (B 32) (B 1568)))⟩⟩
    (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega))
    (resumeSOKA w cap B_A S b Bp Np Bk Nk δ₁ Bm Nm Kio enc A h1 E hE (Nat.le_refl _) hH hS hA)
    (auth_caps_unif h _ (by decide) (by have := h.hBk; omega) (by have := h.hNk; omega)) ?_
  exact sok_syncShcrShadowResp w cap B_A S b Bp Np (Bk + δ₁) (Nk + δ₁) δ₂ Bm Nm Kio enc A h2
    E hE (by omega) hH hS hA .v0 (.snd .v1) ⟨trivial, trivial⟩
    ⟨le_refl _ _, unif_mono cap h.hm (by omega) (by omega) roBothAvlTy⟩

end Computational.Proofs.WordRAM.Compile.ShcrPostSessAH
