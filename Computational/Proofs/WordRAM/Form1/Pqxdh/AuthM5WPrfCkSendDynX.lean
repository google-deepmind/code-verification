/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfDynXBase  -- proof-setup: allow-public-import

/-!
# Per-Step `handle_exactX_{on,off}` for Audit-M5 `ckSend` (`AuthM5WPrfCkSendDynX`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides all 12 arm loop-cap & `evalCompDXG` certificates for `ckSendKindHandleCH` and
closes `m5CkSend_handle_exactX_on` and `m5CkSend_handle_exactX_off` matching `M5CkArmPack`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCkSendDynX

open _root_.ReductionDsl (Comp PB Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec authRT pqAuthPrimIface)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authRecvQAtomicTy authSendQAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (m5CorruptB
  m5GenOpkB m5GenSpkB m5InitPrin1KeyB m5RegisterB)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (shA)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckSendArm_roQuery
  ckSendArm_roRootQuery ckSendBaseArmC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH (ckSendArm_recvH
  ckSendArm_sendH ckSendShadowStHTy)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5CkSendR m5CkSendSplitNums
  m5CkSendSplitNums_cOff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (pos64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (auCkOpH auCkRawCH)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff (compLoopCaps_canonAuthPrimC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfDynXBase
  (canonM5CkSend_handle_exactX_le_rawDynX cert_of_polyB_ck m5CkSendSplitNums_cOn_ge m5CkSendStBShp
   m5ReachOf_toBShpOK m5SendCaps m5SendCaps_ok m5SendTags m5_ck_dispatch_exactX_off
   m5_ck_dispatch_exactX_on)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase (M5CkSendReach)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (EnvBShp FuelPoly LoopCapTag
  compLoopCaps evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (bshpBot)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)

/-! ## §1. `ckSend` Arm Environment Shape, Loop Caps, & `evalCompDXG` Certificates -/

private def ckSendEnv (S : Setup) (a : Ty pqAtomicSig) :
    EnvBShp [a, ckSendShadowStHTy, (authCodec S).Q] :=
  .cons (bshpBot ⟨0, 1⟩ _) (.cons m5CkSendStBShp (.cons (bshpBot ⟨0, 1⟩ _) .nil))

private abbrev arm0 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.nat, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowArmC (sh := shA) (ckSendBaseArmC S (fun mst u => m5InitPrin1KeyB true F.K_on mst u))
private abbrev arm1 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.nat, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowArmC (sh := shA) (ckSendBaseArmC S (fun mst u => m5CorruptB true F.K_on mst u))
private abbrev arm2 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowArmC (sh := shA) (ckSendBaseArmC S (fun mst x => m5GenSpkB true F.K_on mst x))
private abbrev arm3 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowArmC (sh := shA) (ckSendBaseArmC S (fun mst x => m5GenOpkB true F.K_on mst x))
private abbrev arm4 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  ckSendArm_sendH S F true
private abbrev arm5 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  ckSendArm_sendH S F false
private abbrev arm6 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  ckSendArm_recvH S F true
private abbrev arm7 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  ckSendArm_recvH S F false
private abbrev arm8 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [PB 192, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowArmC (sh := shA) (ckSendArm_roQuery S F)
private abbrev arm9 (S : Setup) (F : AuthKindFuels) :
    Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowArmC (sh := shA) (ckSendArm_roRootQuery S F)
private abbrev arm10 (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface [.unit, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowArmC (sh := shA) (I := pqAuthPrimIface) (.ret (.pair aNoneAtomicE .v1))
private abbrev arm11 (S : Setup) :
    Comp pqAtomicOps pqAuthPrimIface [PB 32, ckSendShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R ckSendShadowStHTy) :=
  shadowArmC (sh := shA) (ckSendBaseArmC S (fun mst sk => m5RegisterB true mst sk))

private def pInit : FuelPoly := ⟨8943585, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def pSpk : FuelPoly := ⟨78515598, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def pReg : FuelPoly := ⟨24278358, 0, 0, 0, 0, 0, 0, 441, 0, 0, 0⟩
private def pRo : FuelPoly := ⟨4610, 0, 0, 0, 0, 0, 86, 3, 63, 0, 0⟩
private def pRoot : FuelPoly := ⟨3452, 0, 0, 0, 0, 0, 450, 6, 129, 0, 0⟩
private def pSend : FuelPoly := ⟨2957543916, 152349309, 0, 0, 0, 222122, 38234911, 13108, 192, 0, 0⟩
private def pRecvT : FuelPoly := ⟨1869643169, 569832323, 0, 0, 0, 190569, 38234911, 14329, 192, 4416, 0⟩
private def pRecvF : FuelPoly := ⟨1853185561, 450898982, 0, 0, 0, 158877, 38234911, 13888, 192, 3975, 0⟩

private def recvCapsT (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_ro, F.K_ro, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, min F.K_on S.N_dh, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1,
   avlHeightCap F.K_cap, avlHeightCap F.K_cap]

private def recvTagsT : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kOn, .const 1, .hCap, .hCap, .const 1, .hCap, .hCap]

private def recvCapsF (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   F.K_ro, F.K_ro, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh,
   min F.K_on S.N_dh, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1, avlHeightCap F.K_cap,
   avlHeightCap F.K_cap]

private def recvTagsF : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .const 1, .hCap, .hCap, .const 1, .hCap, .hCap]

private theorem cert_arm0 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH [.kOn] (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm0 S F))).map (·.1) = some pInit :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm1 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH [.kOn, .kOn] (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm1 S F))).map (·.1) = some FuelPoly.zero :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm2 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH [.kOn, .kOn] (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm2 S F))).map (·.1) = some pSpk :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm3 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH [.kOn] (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm3 S F))).map (·.1) = some pInit :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm4 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH m5SendTags (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm4 S F))).map (·.1) = some pSend :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm5 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH m5SendTags (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm5 S F))).map (·.1) = some pSend :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm6 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH recvTagsT (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm6 S F))).map (·.1) = some pRecvT :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm7 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH recvTagsF (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm7 S F))).map (·.1) = some pRecvF :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm8 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH [.hCap, .hCap] (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm8 S F))).map (·.1) = some pRo :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm9 (S : Setup) (F : AuthKindFuels) :
    (evalCompDXG auCkOpH auCkRawCH [.hCap, .hCap] (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm9 S F))).map (·.1) = some pRoot :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm10 (S : Setup) :
    (evalCompDXG auCkOpH auCkRawCH [] (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm10 S))).map (·.1) = some FuelPoly.zero :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem cert_arm11 (S : Setup) :
    (evalCompDXG auCkOpH auCkRawCH [] (ckSendEnv S _)
      (canonAuthPrimC tightWidths (arm11 S))).map (·.1) = some pReg :=
  cert_of_polyB_ck _ _ _ _ (by as_aux_lemma => kernel_rfl)

private theorem caps_arm0 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm0 S F)) = [F.K_on] := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm1 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm1 S F)) = [F.K_on, F.K_on] := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm2 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm2 S F)) = [F.K_on, F.K_on] := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm3 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm3 S F)) = [F.K_on] := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm4 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm4 S F)) = m5SendCaps S F := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm5 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm5 S F)) = m5SendCaps S F := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm6 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm6 S F)) = recvCapsT S F := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm7 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm7 S F)) = recvCapsF S F := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm8 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm8 S F)) =
      [avlHeightCap F.K_cap, avlHeightCap F.K_cap] := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm9 (S : Setup) (F : AuthKindFuels) :
    compLoopCaps (canonAuthPrimC tightWidths (arm9 S F)) =
      [avlHeightCap F.K_cap, avlHeightCap F.K_cap] := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem caps_arm10 (S : Setup) :
    compLoopCaps (canonAuthPrimC tightWidths (arm10 S)) = [] := by
  rw [compLoopCaps_canonAuthPrimC]; rfl

private theorem caps_arm11 (S : Setup) :
    compLoopCaps (canonAuthPrimC tightWidths (arm11 S)) = [] := by
  rw [compLoopCaps_canonAuthPrimC]; as_aux_lemma => kernel_rfl

private theorem recvCapsT_ok (S : Setup) (F : AuthKindFuels) (M : ℕ) :
    CapsOK F M (recvCapsT S F ++ []) recvTagsT := by
  simp only [recvCapsT, recvTagsT, List.append_nil, CapsOK, LoopCapTag.ok, le_refl,
    Nat.min_le_left, and_self]

private theorem recvCapsF_ok (S : Setup) (F : AuthKindFuels) (M : ℕ) :
    CapsOK F M (recvCapsF S F ++ []) recvTagsF := by
  simp only [recvCapsF, recvTagsF, List.append_nil, CapsOK, LoopCapTag.ok, le_refl,
    Nat.min_le_left, and_self]

/-! ## §2. Exported `m5CkSend_handle_exactX_on` & `m5CkSend_handle_exactX_off` -/

theorem m5CkSend_handle_exactX_on {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n)
    {s : (canonM5CkSendR S b w (pos64 hs.1.1)).σ.denote}
    (hR : M5CkSendReach S b n c s)
    (t : AuthQuery S) (h0 : (authGame S).kind t = 0)
    (ht : ((authGame S).encQ t).length ≤ n) :
    let hw0 := pos64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonM5CkSendR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
        (8800 * (m5CkSendSplitNums S b).cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) := by
  intro hw0
  set F := AuthKindFuels.ofBudget S b
  exact m5_ck_dispatch_exactX_on hs (m5ReachOf_toBShpOK hR) (m5CkSendSplitNums_cOn_ge S b) t h0 ht
    (canonM5CkSend_handle_exactX_le_rawDynX S b hw0 (.cons s (.cons ((authCodec S).qenc t) .nil)))
    ⟨[.kOn], pInit, cert_arm0 S F, by rw [caps_arm0 S F]; exact ⟨le_refl _, trivial⟩, by decide⟩
    ⟨[.kOn, .kOn], FuelPoly.zero, cert_arm1 S F, by rw [caps_arm1 S F]; exact ⟨le_refl _, le_refl _, trivial⟩, by decide⟩
    ⟨[.kOn, .kOn], pSpk, cert_arm2 S F, by rw [caps_arm2 S F]; exact ⟨le_refl _, le_refl _, trivial⟩, by decide⟩
    ⟨[.kOn], pInit, cert_arm3 S F, by rw [caps_arm3 S F]; exact ⟨le_refl _, trivial⟩, by decide⟩
    ⟨m5SendTags, pSend, cert_arm4 S F, by rw [caps_arm4 S F]; exact m5SendCaps_ok S F F.M_dh, by decide⟩
    ⟨m5SendTags, pSend, cert_arm5 S F, by rw [caps_arm5 S F]; exact m5SendCaps_ok S F F.M_dh, by decide⟩
    ⟨recvTagsT, pRecvT, cert_arm6 S F, by rw [caps_arm6 S F]; exact recvCapsT_ok S F F.M_dh, by decide⟩
    ⟨recvTagsF, pRecvF, cert_arm7 S F, by rw [caps_arm7 S F]; exact recvCapsF_ok S F F.M_dh, by decide⟩
    ⟨[], FuelPoly.zero, cert_arm10 S, by rw [caps_arm10 S]; exact trivial, by decide⟩
    ⟨[], pReg, cert_arm11 S, by rw [caps_arm11 S]; exact trivial, by decide⟩

theorem m5CkSend_handle_exactX_off {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n)
    {s : (canonM5CkSendR S b w (pos64 hs.1.1)).σ.denote}
    (hR : M5CkSendReach S b n c s)
    (t : AuthQuery S) (h0 : (authGame S).kind t ≠ 0)
    (ht : ((authGame S).encQ t).length ≤ n) :
    let hw0 := pos64 hs.1.1
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonM5CkSendR S b w hw0).handle (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤
      min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
        (10800 * (m5CkSendSplitNums S b).cOff + 30 * (n + 1) + 400000000) := by
  intro hw0
  rw [m5CkSendSplitNums_cOff]
  set F := AuthKindFuels.ofBudget S b
  exact m5_ck_dispatch_exactX_off hs (m5ReachOf_toBShpOK hR) t h0 ht
    (canonM5CkSend_handle_exactX_le_rawDynX S b hw0 (.cons s (.cons ((authCodec S).qenc t) .nil)))
    ⟨[.hCap, .hCap], pRo, cert_arm8 S F, by rw [caps_arm8 S F]; exact ⟨le_refl _, le_refl _, trivial⟩, by decide⟩
    ⟨[.hCap, .hCap], pRoot, cert_arm9 S F, by rw [caps_arm9 S F]; exact ⟨le_refl _, le_refl _, trivial⟩, by decide⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfCkSendDynX
