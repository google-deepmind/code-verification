/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AuthArmPrelude  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm

/-!
# `NatRange` SOK arms of the hoisted shcr post handler, in dispatch context (`ShcrPostSmallAH`)
-/

public section

namespace Computational.Proofs.WordRAM.Compile.ShcrPostSmallAH

open Computational.Proofs.WordRAM.Compile.AuthArmPrelude (AuthArmHyp)
open Computational.Proofs.WordRAM.Compile.AutoCompileMiscArm (shcr_postBase_unif shcr_postGenSpk_unif)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genIfHooks)
open Computational.Proofs.WordRAM.Compile.NatRangePq (pqOpHooks)
open Computational.Proofs.WordRAM.Compile.NatRangeUnif (Shp.unif)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (SOK)
open _root_.ReductionDsl (Comp pqAtomicSig)
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Costed (pqAtomicOps pqAuthPrimIface PB authCodec)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (shcrStTy RS SCS letV)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels initPrin1KeyKB corruptKB genOpkKB registerKB roBothAvlTy roBaseShadowArmC
   roRootBaseShadowArmC aNoneAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (shcrBaseArmC liftAuthPrim1)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy mapComp tlAuthPrim aiAuthPrim)

auth_sok_base_arm initPrinSOKA (.prod authStateTy .nat) RS
  (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x =>
    initPrin1KeyKB (AuthKindFuels.ofBudget S b) st x)
auth_sok_base_arm corruptSOKA (.prod authStateTy .nat) RS
  (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x =>
    corruptKB (AuthKindFuels.ofBudget S b) st x)
auth_sok_base_arm genOpkSOKA (.prod authStateTy (.prod .nat (.prod .nat .nat))) RS
  (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x =>
    genOpkKB (AuthKindFuels.ofBudget S b) st x)
auth_sok_base_arm registerSOKA (.prod authStateTy (B 32)) RS
  (letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x => registerKB st x)

sok_split_sel genSpkSOKA (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A) :
    SOK w enc A
      (.cons (Shp.unif cap Bk Nk (embedTy (.prod shcrStTy (.prod .nat .nat)))) .nil)
      (mapComp tlAuthPrim
        ((letV (.fst (.var .zero)) fun st => letV (.snd (.var (.succ .zero))) fun x =>
          _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S (AuthKindFuels.ofBudget S b).K_on st x) :
          Comp pqxdhOps pqPrimIface [.prod shcrStTy (.prod .nat .nat)] SCS) :
        Comp pqAtomicOps pqAuthPrimIface [embedTy (.prod shcrStTy (.prod .nat .nat))] _)
      (Shp.unif cap (Bk + δ) (Nk + δ) (embedTy SCS))
  sok_pre (have h' := h; cases h'; try ck_clearLitLB δ; try natr_unfold_local [])
  sok_with (pqOpHooks cap) hH cap Bk Nk E
    using auth_wleafB h cap Bm Nm E ; auth_sexprB h cap Bm Nm E ; auth_ucloseB h cap Bm Nm E sok_depth 1000 let_split

shcr_post_base_arm postC1 .nat (fun st u => initPrin1KeyKB (AuthKindFuels.ofBudget S b) st u) initPrinSOKA
shcr_post_base_arm postC2 .nat (fun st u => corruptKB (AuthKindFuels.ofBudget S b) st u) corruptSOKA

theorem postC3 (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
    (Bp Np Bk Nk δ Bm Nm Kio : Nat)
    (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (A : Computational.Proofs.WordRAM.Compile.Interface.AnsPred pqAuthPrimIface)
    (h : AuthArmHyp w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio)
    (E : Nat) (hE : 16384 ≤ E) (hEδ : 65536 * E ≤ δ)
    (hH : (pqOpHooks cap).Sound enc)
    (hS : (genIfHooks pqAuthPrimIface cap B_A).SmpSound enc)
    (hA : (genIfHooks pqAuthPrimIface cap B_A).AnsSound enc A)
    (q : Shp (authCodec S).Q) :
    SOK w enc A
      (.cons (Shp.unif cap Bp Np (.prod .nat .nat)) (.cons (Shp.unif cap Bk Nk (.prod (embedTy shcrStTy) roBothAvlTy)) (.cons q .nil)))
      ((.bind (liftAuthPrim1
        (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.fst (.var .zero)) fun s =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.letV (.snd (.var (.succ .zero))) fun x =>
         _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrGenSpkB S (AuthKindFuels.ofBudget S b).K_on s x)
        (.pair (.fst .v1) .v0))
      (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))))) :
        Comp pqAtomicOps pqAuthPrimIface [(.prod .nat .nat), .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
          (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))) :=
  shcr_postGenSpk_unif w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio enc A h hH
    (genSpkSOKA w cap B_A S b Bp Np Bk Nk δ Bm Nm Kio enc A h E hE hEδ hH hS hA) q

shcr_post_base_arm postC4 (.prod .nat (.prod .nat .nat)) (fun st x => genOpkKB (AuthKindFuels.ofBudget S b) st x) genOpkSOKA
shcr_post_ro_arm postC9 (PB 192) roBaseShadowArmC
shcr_post_ro_arm postC10 (.prod (PB 32) (PB 32)) roRootBaseShadowArmC

theorem postC11 (w : Nat) (cap : pqAtomicSig.Base → Nat → Nat) (B_A : Nat) (S : Setup) (b : QueryBudget)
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
      ((.ret (.pair aNoneAtomicE .v1)) :
        Comp pqAtomicOps pqAuthPrimIface [.unit, .prod (embedTy shcrStTy) roBothAvlTy, (authCodec S).Q]
          (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy)))
      (Shp.unif cap (Bk + δ) (Nk + δ) (.prod _root_.SignalPqxdh.Costed.authRT (.prod (embedTy shcrStTy) roBothAvlTy))) := by
  have h' := h; cases h'; try ck_clearLitLB δ; auth_wleaf h cap Bm Nm

shcr_post_base_arm postC12 (B 32) (fun st sk => registerKB st sk) registerSOKA

end Computational.Proofs.WordRAM.Compile.ShcrPostSmallAH
