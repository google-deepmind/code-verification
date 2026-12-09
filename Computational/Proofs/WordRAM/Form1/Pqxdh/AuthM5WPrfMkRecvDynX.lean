/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfDynXBase  -- proof-setup: allow-public-import

/-!
# Per-Step `handle_exactX_{on,off}` for Audit-M5 `mkRecv` (`AuthM5WPrfMkRecvDynX`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Proves `m5MkRecv_handle_exactX_on` and `m5MkRecv_handle_exactX_off` matching `M5MkArmPack`,
descending past `.ite halted` via `dynX_canonMk_ite_halted` and across all 12 `dispatchAuthQ` arms.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfMkRecvDynX

open _root_.ReductionDsl (Comp PB Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT pqPrfMkIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (aiPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (m5CorruptB
  m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (slotBaseArmChalC
  slotRoArmC slotRoRootArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH (m5SlotShadowStHTy
  mkRecvArm_recvH mkRecvArm_sendH)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5MkRecvR m5MkRecvSplitNums
  m5MkRecvSplitNums_cOff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfDynXBase
  (canonM5MkRecv_handle_exactX_le_rawDynX dynX_canonMk_ite_halted m5MkRecvSplitNums_cOn_ge
   m5ReachOf_toBShpOK m5SendCaps m5SendCaps_ok m5SendTags m5SlotRecvCapsF m5SlotRecvCapsF_ok
   m5SlotRecvCapsT m5SlotRecvCapsT_ok m5SlotRecvTagsF m5SlotRecvTagsT m5SlotStBShp
   m5_mk_dispatch_exactX_off m5_mk_dispatch_exactX_on)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase (M5MkRecvReach ge6_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (EnvBShp FuelPoly compLoopCaps
  evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps (compLoopCaps_canonPrfMkC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (bshpBot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs (cert_of_polyB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonPrfMkC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)

private def mkRecvEnv (S : Setup) (a : Ty pqAtomicSig) :
    EnvBShp [a, m5SlotShadowStHTy, (authCodec S).Q] :=
  .cons (bshpBot ⟨0, 1⟩ _) (.cons m5SlotStBShp (.cons (bshpBot ⟨0, 1⟩ _) .nil))

private abbrev arm0 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.nat, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowArmC (sh := shA) (slotBaseArmChalC (fun mst u => m5InitPrin1KeyB false F.K_on mst u))
private abbrev arm1 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.nat, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowArmC (sh := shA) (slotBaseArmChalC (fun mst u => m5CorruptB false F.K_on mst u))
private abbrev arm2 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.prod .nat .nat, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowArmC (sh := shA) (slotBaseArmChalC (fun mst x => m5GenSpkB false F.K_on mst x))
private abbrev arm3 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.prod .nat (.prod .nat .nat), m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowArmC (sh := shA) (slotBaseArmChalC (fun mst x => m5GenOpkB false F.K_on mst x))
private abbrev arm8 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [PB 192, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowArmC (sh := shA) (slotRoArmC aiPrfMk F.K_cap)
private abbrev arm9 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqPrfMkIface [.prod (PB 32) (PB 32), m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowArmC (sh := shA) (slotRoRootArmC aiPrfMk F.K_cap)
private abbrev arm10 (S : Setup) :
    Comp pqAtomicOps pqPrfMkIface [.unit, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowArmC (sh := shA) (I := pqPrfMkIface) (.ret (.pair aNoneAtomicE .v1))
private abbrev arm11 (S : Setup) :
    Comp pqAtomicOps pqPrfMkIface [PB 32, m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy) :=
  shadowArmC (sh := shA) (slotBaseArmChalC (fun mst sk => m5RegisterB false mst sk))

private def pInit : FuelPoly := ⟨8943634, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def pSpk : FuelPoly := ⟨78515794, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def pReg : FuelPoly := ⟨24278456, 0, 0, 0, 0, 0, 0, 441, 0, 0, 0⟩
private def pRo : FuelPoly := ⟨4610, 0, 0, 0, 0, 0, 86, 3, 63, 0, 0⟩
private def pRoot : FuelPoly := ⟨3730, 0, 0, 0, 0, 0, 450, 6, 129, 0, 0⟩
private def pSend : FuelPoly := ⟨2957545658, 152349750, 0, 0, 0, 222122, 38234911, 13108, 192, 0, 0⟩
private def pRecvT : FuelPoly := ⟨3116429131, 568275399, 0, 0, 0, 190847, 38234911, 17416, 192, 4419, 0⟩
private def pRecvF : FuelPoly := ⟨3099971474, 449341960, 0, 0, 0, 159155, 38234911, 16975, 192, 3978, 0⟩

private theorem cert_arm0 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH [.kOn] (mkRecvEnv S _)
      (canonPrfMkC tightWidths (arm0 S F))).map (·.1) = some pInit :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm1 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH [.kOn, .kOn] (mkRecvEnv S _)
      (canonPrfMkC tightWidths (arm1 S F))).map (·.1) = some FuelPoly.zero :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm2 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH [.kOn, .kOn] (mkRecvEnv S _)
      (canonPrfMkC tightWidths (arm2 S F))).map (·.1) = some pSpk :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm3 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH [.kOn] (mkRecvEnv S _)
      (canonPrfMkC tightWidths (arm3 S F))).map (·.1) = some pInit :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm4 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH m5SendTags (mkRecvEnv S _)
      (canonPrfMkC tightWidths (mkRecvArm_sendH S F true))).map (·.1) = some pSend :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm5 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH m5SendTags (mkRecvEnv S _)
      (canonPrfMkC tightWidths (mkRecvArm_sendH S F false))).map (·.1) = some pSend :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm6 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH m5SlotRecvTagsT (mkRecvEnv S _)
      (canonPrfMkC tightWidths (mkRecvArm_recvH S F true))).map (·.1) = some pRecvT :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm7 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH m5SlotRecvTagsF (mkRecvEnv S _)
      (canonPrfMkC tightWidths (mkRecvArm_recvH S F false))).map (·.1) = some pRecvF :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm8 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH [.hCap, .hCap] (mkRecvEnv S _)
      (canonPrfMkC tightWidths (arm8 S F))).map (·.1) = some pRo :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm9 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auMkOpH auMkRawCH [.hCap, .hCap] (mkRecvEnv S _)
      (canonPrfMkC tightWidths (arm9 S F))).map (·.1) = some pRoot :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm10 (S : Setup) :
    (evalCompDXG auMkOpH auMkRawCH [] (mkRecvEnv S _)
      (canonPrfMkC tightWidths (arm10 S))).map (·.1) = some FuelPoly.zero :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm11 (S : Setup) :
    (evalCompDXG auMkOpH auMkRawCH [] (mkRecvEnv S _)
      (canonPrfMkC tightWidths (arm11 S))).map (·.1) = some pReg :=
  cert_of_polyB _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem caps_arm0 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (arm0 S F)) = [F.K_on] := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm1 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (arm1 S F)) = [F.K_on, F.K_on] := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm2 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (arm2 S F)) = [F.K_on, F.K_on] := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm3 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (arm3 S F)) = [F.K_on] := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm4 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (mkRecvArm_sendH S F true)) = m5SendCaps S F := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm5 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (mkRecvArm_sendH S F false)) = m5SendCaps S F := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm6 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (mkRecvArm_recvH S F true)) = m5SlotRecvCapsT S F := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm7 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (mkRecvArm_recvH S F false)) = m5SlotRecvCapsF S F := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm8 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (arm8 S F)) =
      [avlHeightCap F.K_cap, avlHeightCap F.K_cap] := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm9 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonPrfMkC tightWidths (arm9 S F)) =
      [avlHeightCap F.K_cap, avlHeightCap F.K_cap] := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

private theorem caps_arm10 (S : Setup) :
    compLoopCaps (canonPrfMkC tightWidths (arm10 S)) = [] := by
  rw [compLoopCaps_canonPrfMkC]; rfl

private theorem caps_arm11 (S : Setup) :
    compLoopCaps (canonPrfMkC tightWidths (arm11 S)) = [] := by
  rw [compLoopCaps_canonPrfMkC]; as_aux_lemma => kernel_rfl

theorem m5MkRecv_handle_exactX_on {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n)
    {s : (canonM5MkRecvR S b w (pos64 hs.1.1)).σ.denote}
    (hR : M5MkRecvReach S b n c s)
    (t : AuthQuery S) (h0 : (authGame S).kind t = 0)
    (ht : ((authGame S).encQ t).length ≤ n) :
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonM5MkRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
        (8800 * (m5MkRecvSplitNums S b).cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) := by
  intro hw0 hw6
  set F := AuthKindFuels.ofBudget S b
  exact m5_mk_dispatch_exactX_on hs (m5ReachOf_toBShpOK hR) (m5MkRecvSplitNums_cOn_ge S b) t h0 ht
    ((canonM5MkRecv_handle_exactX_le_rawDynX S b hw6 (.cons s (.cons ((authCodec S).qenc t) .nil))).trans
      (dynX_canonMk_ite_halted w _ (.cons s (.cons ((authCodec S).qenc t) .nil))))
    ⟨[.kOn], pInit, cert_arm0 S F, by rw [caps_arm0 S F]; exact ⟨le_refl _, trivial⟩, by decide⟩
    ⟨[.kOn, .kOn], FuelPoly.zero, cert_arm1 S F, by rw [caps_arm1 S F]; exact ⟨le_refl _, le_refl _, trivial⟩, by decide⟩
    ⟨[.kOn, .kOn], pSpk, cert_arm2 S F, by rw [caps_arm2 S F]; exact ⟨le_refl _, le_refl _, trivial⟩, by decide⟩
    ⟨[.kOn], pInit, cert_arm3 S F, by rw [caps_arm3 S F]; exact ⟨le_refl _, trivial⟩, by decide⟩
    ⟨m5SendTags, pSend, cert_arm4 S F, by rw [caps_arm4 S F]; exact m5SendCaps_ok S F F.M_dh, by decide⟩
    ⟨m5SendTags, pSend, cert_arm5 S F, by rw [caps_arm5 S F]; exact m5SendCaps_ok S F F.M_dh, by decide⟩
    ⟨m5SlotRecvTagsT, pRecvT, cert_arm6 S F, by rw [caps_arm6 S F]; exact m5SlotRecvCapsT_ok S F F.M_dh, by decide⟩
    ⟨m5SlotRecvTagsF, pRecvF, cert_arm7 S F, by rw [caps_arm7 S F]; exact m5SlotRecvCapsF_ok S F F.M_dh, by decide⟩
    ⟨[], FuelPoly.zero, cert_arm10 S, by rw [caps_arm10 S]; exact trivial, by decide⟩
    ⟨[], pReg, cert_arm11 S, by rw [caps_arm11 S]; exact trivial, by decide⟩

theorem m5MkRecv_handle_exactX_off {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n)
    {s : (canonM5MkRecvR S b w (pos64 hs.1.1)).σ.denote}
    (hR : M5MkRecvReach S b n c s)
    (t : AuthQuery S) (h0 : (authGame S).kind t ≠ 0)
    (ht : ((authGame S).encQ t).length ≤ n) :
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonM5MkRecvR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10800 * (m5MkRecvSplitNums S b).cOff + 30 * (n + 1) + 400000000) := by
  intro hw0 hw6
  rw [m5MkRecvSplitNums_cOff]
  set F := AuthKindFuels.ofBudget S b
  exact m5_mk_dispatch_exactX_off hs (m5ReachOf_toBShpOK hR) t h0 ht
    ((canonM5MkRecv_handle_exactX_le_rawDynX S b hw6 (.cons s (.cons ((authCodec S).qenc t) .nil))).trans
      (dynX_canonMk_ite_halted w _ (.cons s (.cons ((authCodec S).qenc t) .nil))))
    ⟨[.hCap, .hCap], pRo, cert_arm8 S F, by rw [caps_arm8 S F]; exact ⟨le_refl _, le_refl _, trivial⟩, by decide⟩
    ⟨[.hCap, .hCap], pRoot, cert_arm9 S F, by rw [caps_arm9 S F]; exact ⟨le_refl _, le_refl _, trivial⟩, by decide⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfMkRecvDynX
