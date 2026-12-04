/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AuthArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ShcrPostSmallAH
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-!
# `NatRange` SOK arms of the hoisted shcr pre handler, in dispatch context (`ShcrPreSmallAH`)
-/

public section

namespace Computational.Proofs.WordRAM.Compile.ShcrPreSmallAH

open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp)
open Computational.Proofs.WordRAM.Compile.ShcrPostSmallAH
  (postC1 postC2 postC3 postC4 postC9 postC10 postC12)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm (shcr_preWrapInl_unif)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
open _root_.ReductionDsl (Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface PB authCodec)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy pauseTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels initPrin1KeyKB corruptKB genOpkKB registerKB roBothAvlTy roBaseShadowArmC
   roRootBaseShadowArmC aNoneAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrBaseArmC liftAuthPrim1)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy aiAuthPrim)

shcr_pre_inl_arm preCkC1 .nat 65536
  (shcrBaseArmC (S := S) (fun st u => initPrin1KeyKB (AuthKindFuels.ofBudget S b) st u)) postC1

shcr_pre_inl_arm preCkC2 .nat 65536
  (shcrBaseArmC (S := S) (fun st u => corruptKB (AuthKindFuels.ofBudget S b) st u)) postC2

shcr_pre_inl_arm preCkC3 (.prod .nat .nat) 65536
  (.bind (liftAuthPrim1
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
     _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
     _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S (AuthKindFuels.ofBudget S b).K_on s x)
    (.pair (.fst .v1) .v0))
  (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))) postC3

shcr_pre_inl_arm preCkC4 (.prod .nat (.prod .nat .nat)) 65536
  (shcrBaseArmC (S := S) (fun st x => genOpkKB (AuthKindFuels.ofBudget S b) st x)) postC4

shcr_pre_inl_arm preCkC9 (PB 192) 65536
  (.bind (roBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))) postC9

shcr_pre_inl_arm preCkC10 (.prod (PB 32) (PB 32)) 65536
  (.bind (roRootBaseShadowArmC aiAuthPrim (AuthKindFuels.ofBudget S b).K_cap (.pair (.fst (.fst .v1)) (.snd .v1)) .v0)
    (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.snd (.fst .v2))) (.snd (.snd .v0)))))) postC10

theorem preCkC11 (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (_hE : 16384 ≤ E) (_hEδ : 65536 * E ≤ δ)
    (_hH : (pqOpHooks cap).Sound enc)
    (_hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (_hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
    (q : Shp (authCodec S).Q) :
    SOK w enc A
      (.cons (Shp.unif cap Bp Np .unit) (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
      ((.ret (.inl (.pair aNoneAtomicE .v1))) :
        Comp pqAtomicOps pqAuthPrimIface [.unit, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
          (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
            (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy)))))
      (Shp.unif cap (Bk + δ) (Nk + δ)
        (.sum (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))
          (.prod (PB 1568) (.prod (embedTy pauseTy) (.prod (embedTy shcrStTy) roBothAvlTy))))) := by
  have h' := h; cases h'; try ck_clearLitLB δ; auth_wleaf h cap Bm Nm

shcr_pre_inl_arm preCkC12 (PB 32) 65536
  (shcrBaseArmC (S := S) (fun st sk => registerKB st sk)) postC12

end Computational.Proofs.WordRAM.Compile.ShcrPreSmallAH
