/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXOff  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinClose  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimInv  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimLoopCaps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqQueriesInLift
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.SokS

/-!
# Shared `dynX` Infrastructure, `init_exactX`, & `finish_exactX` for All 4 Audit-M5 PRF Arms (`AuthM5WPrfDynXBase`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Provides:
1. `BShp` state shapes (`m5CkSendStBShp`, `m5MkSendStBShp`, `m5SlotStBShp`) and the 1-line
   `M5ReachOf → BShpOK` bridge (`m5ReachOf_toBShpOK`) + `MkFinShort` extraction.
2. `exactX → raw dynX` bridges for all 4 Audit-M5 PRF handles.
3. Polymorphic `dynX` dispatch descents for `pqPrfMkIface` (`dynX_mk_dispatch_0`–`11`) and
   `.ite halted` descents for both `pqAuthPrimIface` and `pqPrfMkIface`.
4. All 4 closed `init_exactX` and all 4 closed `finish_exactX` theorems matching `M5CkArmPack`
   and `M5MkArmPack`.
5. Shared `FuelPoly.eval → min (...) (...)` arithmetic closers for `handle_exactX_on` and
   `handle_exactX_off`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfDynXBase

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Env Expr PB Ty Var bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery Bytes QueryBudget Setup)
open _root_.SignalPqxdh.Costed (authCodec pqAuthPrimIface pqPrfMkIface)
open _root_.SignalPqxdh.LegacyCosted (B)
open _root_.SignalPqxdh.Security (authKindCounts)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedCtx embedTy mapComp tlAuthPrim
  tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  aNoneAtomicE authQueryAtomicTy authRecvQAtomicTy authSendQAtomicTy dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowFstC
  shadowInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (authM5StateTy
  finalizeAuthM5BodyKC finalizeAuthM5ClosedKC finalizeAuthM5HybKC liftM5Comp1 liftM5PrimChal1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSend (ckSendInitDslK
  ckSendKindFinishC ckSendKindInitC mkSendInitDslK mkSendKindFinishC mkSendKindInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSendH
  (ckSendKindFinishCH ckSendKindInitCH ckSendShadowStHTy mkSendKindFinishCH mkSendKindInitCH
   mkSendShadowStHTy prfCkSend1KeyKindProgH prfMkSend1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlot (emptyM5SlotMetaE
  m5SlotShadowStTy prfCkRecvInitLegC prfCkRecvKindFinishC prfCkRecvKindInitC prfMkRecvInitLegC
  prfMkRecvKindFinishC prfMkRecvKindInitC slotForgedAtomE slotHaltedAtomE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KSlotH
  (m5SlotShadowStHTy prfCkRecv1KeyKindProgH prfCkRecvKindFinishCH prfCkRecvKindInitCH
   prfMkRecv1KeyKindProgH prfMkRecvKindFinishCH prfMkRecvKindInitCH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOps_of_compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfDefs (canonM5CkRecvR canonM5CkSendR
  canonM5MkRecvR canonM5MkSendR m5CkRecvSplitNums m5CkRecvSplitNums_cOn m5CkSendSplitNums
  m5CkSendSplitNums_cOn m5MkRecvSplitNums m5MkRecvSplitNums_cOn m5MkSendSplitNums
  m5MkSendSplitNums_cOn)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSend (ckSendH_pqAuthMFOpB
  mkSendH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFAuthM5PrfStatsSlot (ckRecvH_pqAuthMFOpB
  mkRecvH_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimBase1 (TyCk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinClose (CkFinTag canonAuthPrimC_eq_self
  canonAuthPrimC_eq_self_noQ ckX_finalize_le exprExtra_clampPair_eq exprExtra_emptyRoBothAvlE_le
  pos64 pqAuthEMF_opX_le_of_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimFinX (auCkAns ckX ckX_bind_le
  ckX_bind_ret_le ckX_ret ckX_sampleBool ckX_sampleIndex)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimInv (ckToBShp valCkShift_toBShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXArms (dynX_dispatch_0
  dynX_dispatch_1 dynX_dispatch_10 dynX_dispatch_11 dynX_dispatch_2 dynX_dispatch_3 dynX_dispatch_4
  dynX_dispatch_5 dynX_dispatch_6 dynX_dispatch_7 dynX_dispatch_8 dynX_dispatch_9)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (auCkOpH auCkOpH_ok auCkRawAns
  auCkRawCH auCkRawCH_ok auCkRawTightSiteD auCk_exactX_le_dynX dynX_reSampC_eq_ck)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase (auMkAns auMk_exactX_le_dynXT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShp BShpOK EnvBShp FuelPoly
  FuelPoly.eval LoopCapTag auMkRawAns auMkRawTightSiteD compLoopCaps dynX_reSampC_eq evalCompDXG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkOpH_ok auMkRawCH
  auMkRawCH_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinClose (MkFinShort mkX_bind_ret_le
  mkX_finalize_le qX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinDynX (eqC finCondX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinTop (FinTag canonPrfMkC_eq_self
  mapQueryComp_eq_self)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimFinX (mkX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynX (BShpOK.mono authQ_bshpOK bshpBot
  canonPrfMkC_compRename dynX_canon_caseSum_v0_inl dynX_canon_caseSum_v0_inr
  dynX_canon_caseSum_v1_inr dynX_le_of_certPoly)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimStepDynXOnDefs (polyB polyB_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC canonAuthPrimR canonPrfMkC
  canonPrfMkR mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompWidenX (canonAuthPTagQueryG
  canonAuthPrimC_eq_X wdX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (exactX_bind_le exactX_bind_ret
  exactX_compRename exprExtra_eq_zero_of_noOp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn1 clampPhase1
  compRename_queriesIn reSampC_clampPhase1 reSampC_compRename redOpsB_pqAuthMFOpB_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (redOpsB_canonAuthPrimR_pqAuthMFOpB
  redOpsB_canonPrfMkR_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (pqECNatAuthPrimG pqECNatPrfMkG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfShapeBase (M5CkRecvReach M5CkSendReach
  M5MkRecvReach M5MkSendReach M5ReachOf ge6_of_ge64 m5CkSendStShp m5MkSendStShp m5SlotStShp
  m5StShp)

/-! ## §1. State `BShp` Shapes, `M5ReachOf → BShpOK`, & `MkFinShort` Extraction -/

@[expose] def m5CkSendStBShp : BShp ckSendShadowStHTy :=
  ckToBShp 0 0 0 0 ckSendShadowStHTy m5CkSendStShp

@[expose] def m5MkSendStBShp : BShp mkSendShadowStHTy :=
  ckToBShp 0 0 0 0 mkSendShadowStHTy m5MkSendStShp

@[expose] def m5SlotStBShp : BShp m5SlotShadowStHTy :=
  ckToBShp 0 0 0 0 m5SlotShadowStHTy m5SlotStShp

theorem m5ReachOf_toBShpOK {σ : Ty pqAtomicSig} {stShp : TyCk σ}
    {S : Setup} {b : QueryBudget} {n c : ℕ} {s : σ.denote}
    (hR : M5ReachOf stShp S b n c s) :
    BShpOK (n / 9) σ (ckToBShp 0 0 0 0 σ stShp) s :=
  valCkShift_toBShp 0 0 0 0 _ _ _ (n / 9) 0 σ stShp s hR.2

private theorem len_le_30000_loc {α : Type} {xs : List α} {c L : ℕ} (h : xs.length ≤ c + 0 * L)
    (hc : c ≤ 30000) : xs.length ≤ 30000 := by
  omega

private theorem m5StBShp_mkFinShort {Lq : ℕ} {mst : (embedTy authM5StateTy).denote}
    (hm : BShpOK Lq (embedTy authM5StateTy) (ckToBShp 0 0 0 0 (embedTy authM5StateTy) m5StShp) mst) :
    MkFinShort mst.1 where
  prin p hp := len_le_30000_loc (c := 14564) (L := Lq) ((hm.1.1.2.2.1 p hp).2.2.1) (by decide)
  spk e he := len_le_30000_loc (c := 30000) (L := Lq) ((hm.1.1.2.2.2.1 e he).2.2.1) (by decide)
  pqspk e he := len_le_30000_loc (c := 30000) (L := Lq)
    ((hm.1.1.2.2.2.1 e he).2.2.2.2.2.1) (by decide)
  opk o ho := len_le_30000_loc (c := 14564) (L := Lq)
    ((hm.1.1.2.2.2.2.1 o ho).2.2.1) (by decide)
  sess x hx := len_le_30000_loc (c := 32) (L := Lq)
    ((hm.1.1.2.2.2.2.2.1 x hx).2.2.2.2.2.2.2.2.1) (by decide)
  initK r hr := ⟨len_le_30000_loc (c := 30000) (L := Lq) ((hm.1.2.1 r hr).2.2.1) (by decide),
    len_le_30000_loc (c := 30000) (L := Lq) ((hm.1.2.1 r hr).2.2.2) (by decide)⟩
  recvK r hr := len_le_30000_loc (c := 30000) (L := Lq) ((hm.1.2.2.1 r hr).2.2.1) (by decide)

theorem m5CkSendReach_mkFinShort {S : Setup} {b : QueryBudget} {n c : ℕ}
    {s : ckSendShadowStHTy.denote} (hR : M5CkSendReach S b n c s) :
    MkFinShort s.1.1.2.2.2.2.1 :=
  m5StBShp_mkFinShort (m5ReachOf_toBShpOK hR).1.1.2.2.2.2

theorem m5MkSendReach_mkFinShort {S : Setup} {b : QueryBudget} {n c : ℕ}
    {s : mkSendShadowStHTy.denote} (hR : M5MkSendReach S b n c s) :
    MkFinShort s.1.1.2.2.2.2.1 :=
  m5StBShp_mkFinShort (m5ReachOf_toBShpOK hR).1.1.2.2.2.2

/-! ## §2. `exactX → raw dynX` Bridges for All 4 Handles -/

theorem canonM5CkSend_redOpsB (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    redOpsB pqAuthMFOpB (canonM5CkSendR S b w hw0) = true := by
  dsimp only [canonM5CkSendR]
  rw [redOpsB_reSampR, redOpsB_canonAuthPrimR_pqAuthMFOpB, redOpsB_pqAuthMFOpB_clampIn1]
  exact ckSendH_pqAuthMFOpB S b

theorem canonM5CkRecv_redOpsB (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    redOpsB pqAuthMFOpB (canonM5CkRecvR S b w hw0) = true := by
  dsimp only [canonM5CkRecvR]
  rw [redOpsB_reSampR, redOpsB_canonAuthPrimR_pqAuthMFOpB, redOpsB_pqAuthMFOpB_clampIn1]
  exact ckRecvH_pqAuthMFOpB S b

theorem canonM5MkSend_redOpsB (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    redOpsB pqAuthMFOpB (canonM5MkSendR S b w hw0) = true := by
  dsimp only [canonM5MkSendR]
  rw [redOpsB_reSampR, redOpsB_canonPrfMkR_pqAuthMFOpB]
  exact mkSendH_pqAuthMFOpB S b

theorem canonM5MkRecv_redOpsB (S : Setup) (b : QueryBudget) (w : ℕ) (hw0 : 0 < w) :
    redOpsB pqAuthMFOpB (canonM5MkRecvR S b w hw0) = true := by
  dsimp only [canonM5MkRecvR]
  rw [redOpsB_reSampR, redOpsB_canonPrfMkR_pqAuthMFOpB]
  exact mkRecvH_pqAuthMFOpB S b

theorem canonM5CkSend_handle_exactX_le_rawDynX (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (ρ : Env [ckSendShadowStHTy, (authCodec S).Q]) :
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonM5CkSendR S b w hw0).handle ρ ≤
      dynX auCkRawAns (auCkRawTightSiteD w)
        (canonAuthPrimC tightWidths (prfCkSend1KeyKindProgH S b).handle) ρ := by
  have h := canonM5CkSend_redOpsB S b w hw0
  simp only [redOpsB, Bool.and_eq_true] at h
  exact (auCk_exactX_le_dynX hw0 _ (compOps_of_compOpsB _ _ h.2.1) ρ).trans
    (dynX_reSampC_eq_ck hw0 _ ρ).le

theorem canonM5CkRecv_handle_exactX_le_rawDynX (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (ρ : Env [m5SlotShadowStHTy, (authCodec S).Q]) :
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
        (canonM5CkRecvR S b w hw0).handle ρ ≤
      dynX auCkRawAns (auCkRawTightSiteD w)
        (canonAuthPrimC tightWidths (prfCkRecv1KeyKindProgH S b).handle) ρ := by
  have h := canonM5CkRecv_redOpsB S b w hw0
  simp only [redOpsB, Bool.and_eq_true] at h
  exact (auCk_exactX_le_dynX hw0 _ (compOps_of_compOpsB _ _ h.2.1) ρ).trans
    (dynX_reSampC_eq_ck hw0 _ ρ).le

theorem canonM5MkSend_handle_exactX_le_rawDynX (S : Setup) (b : QueryBudget) {w : ℕ} (hw6 : 6 ≤ w)
    (ρ : Env [mkSendShadowStHTy, (authCodec S).Q]) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (canonM5MkSendR S b w (by omega)).handle ρ ≤
      dynX auMkRawAns (auMkRawTightSiteD w)
        (canonPrfMkC tightWidths (prfMkSend1KeyKindProgH S b).handle) ρ := by
  have h := canonM5MkSend_redOpsB S b w (by omega)
  simp only [redOpsB, Bool.and_eq_true] at h
  exact (auMk_exactX_le_dynXT hw6 _ (compOps_of_compOpsB _ _ h.2.1) ρ).trans
    (dynX_reSampC_eq (by omega) _ ρ).le

theorem canonM5MkRecv_handle_exactX_le_rawDynX (S : Setup) (b : QueryBudget) {w : ℕ} (hw6 : 6 ≤ w)
    (ρ : Env [m5SlotShadowStHTy, (authCodec S).Q]) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
        (canonM5MkRecvR S b w (by omega)).handle ρ ≤
      dynX auMkRawAns (auMkRawTightSiteD w)
        (canonPrfMkC tightWidths (prfMkRecv1KeyKindProgH S b).handle) ρ := by
  have h := canonM5MkRecv_redOpsB S b w (by omega)
  simp only [redOpsB, Bool.and_eq_true] at h
  exact (auMk_exactX_le_dynXT hw6 _ (compOps_of_compOpsB _ _ h.2.1) ρ).trans
    (dynX_reSampC_eq (by omega) _ ρ).le

/-! ## §3. Polymorphic `dynX` Dispatch Descents (`pqPrfMkIface` & `.ite halted`) -/

section MkDispatch

variable (A : AnsPred pqPrfMkIface) (W : SiteD pqAtomicOps pqPrfMkIface)

theorem dynX_canonMk_caseSum_v1_inl {Γ : List (Ty pqAtomicSig)} {a c d t : Ty pqAtomicSig}
    (l : Comp pqAtomicOps pqPrfMkIface (a :: d :: .sum a c :: Γ) t)
    (r : Comp pqAtomicOps pqPrfMkIface (c :: d :: .sum a c :: Γ) t) (y : d.denote) (x : a.denote)
    (ρ : Env Γ) :
    dynX A W (canonPrfMkC tightWidths (.caseSum (.var (.succ .zero)) l r))
        (.cons y (.cons (Sum.inl x) ρ)) =
      dynX A W (canonPrfMkC tightWidths l) (.cons x (.cons y (.cons (Sum.inl x) ρ))) :=
  Nat.zero_add _

variable {σ : Ty pqAtomicSig} {Γ0 : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
  (a0 a1 : Comp pqAtomicOps pqPrfMkIface (.nat :: σ :: authQueryAtomicTy :: Γ0) out)
  (a2 : Comp pqAtomicOps pqPrfMkIface (.prod .nat .nat :: σ :: authQueryAtomicTy :: Γ0) out)
  (a3 : Comp pqAtomicOps pqPrfMkIface
    (.prod .nat (.prod .nat .nat) :: σ :: authQueryAtomicTy :: Γ0) out)
  (a4 a5 : Comp pqAtomicOps pqPrfMkIface (authSendQAtomicTy :: σ :: authQueryAtomicTy :: Γ0) out)
  (a6 a7 : Comp pqAtomicOps pqPrfMkIface (authRecvQAtomicTy :: σ :: authQueryAtomicTy :: Γ0) out)
  (a8 : Comp pqAtomicOps pqPrfMkIface (PB 192 :: σ :: authQueryAtomicTy :: Γ0) out)
  (a9 : Comp pqAtomicOps pqPrfMkIface (.prod (PB 32) (PB 32) :: σ :: authQueryAtomicTy :: Γ0) out)
  (a10 : Comp pqAtomicOps pqPrfMkIface (.unit :: σ :: authQueryAtomicTy :: Γ0) out)
  (a11 : Comp pqAtomicOps pqPrfMkIface (PB 32 :: σ :: authQueryAtomicTy :: Γ0) out)
  (s : σ.denote) (ρ : Env Γ0)

local notation "MKDISP" => dispatchAuthQ (I := pqPrfMkIface) (Γ := σ :: authQueryAtomicTy :: Γ0)
  (Expr.var (Var.succ Var.zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11

theorem dynX_mk_dispatch_0 (x : ℕ) :
    dynX A W (canonPrfMkC tightWidths MKDISP) (.cons s (.cons (Sum.inl x) ρ)) =
      dynX A W (canonPrfMkC tightWidths a0) (.cons x (.cons s (.cons (Sum.inl x) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  exact dynX_canonMk_caseSum_v1_inl A W _ _ _ _ _

theorem dynX_mk_dispatch_1 (x : ℕ) :
    dynX A W (canonPrfMkC tightWidths MKDISP) (.cons s (.cons (Sum.inr (Sum.inl x)) ρ)) =
      dynX A W (canonPrfMkC tightWidths a1)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inl x)) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_2 (x : (Ty.prod .nat .nat).denote) :
    dynX A W (canonPrfMkC tightWidths MKDISP) (.cons s (.cons (Sum.inr (Sum.inr (Sum.inl x))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a2)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inl x))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 1 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_3 (x : (Ty.prod .nat (.prod .nat .nat)).denote) :
    dynX A W (canonPrfMkC tightWidths MKDISP)
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a3)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 2 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_4 (x : authSendQAtomicTy.denote) :
    dynX A W (canonPrfMkC tightWidths MKDISP)
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a4)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 3 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_5 (x : authSendQAtomicTy.denote) :
    dynX A W (canonPrfMkC tightWidths MKDISP)
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a5)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 4 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_6 (x : authRecvQAtomicTy.denote) :
    dynX A W (canonPrfMkC tightWidths MKDISP)
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a6)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 5 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_7 (x : authRecvQAtomicTy.denote) :
    dynX A W (canonPrfMkC tightWidths MKDISP)
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a7)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 6 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_8 (x : (PB 192).denote) :
    dynX A W (canonPrfMkC tightWidths MKDISP)
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a8)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 7 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_9 (x : (Ty.prod (PB 32) (PB 32)).denote) :
    dynX A W (canonPrfMkC tightWidths MKDISP)
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a9)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 8 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_10 (x : Unit) :
    dynX A W (canonPrfMkC tightWidths MKDISP)
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a10)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 9 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  refine (dynX_canon_caseSum_v0_inl A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

theorem dynX_mk_dispatch_11 (x : (PB 32).denote) :
    dynX A W (canonPrfMkC tightWidths MKDISP)
        (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))))))))) ρ)) =
      dynX A W (canonPrfMkC tightWidths a11)
        (.cons x (.cons s (.cons (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))))))))) ρ))) := by
  unfold dispatchAuthQ; dsimp only
  refine (dynX_canon_caseSum_v1_inr A W _ _ _ _ _).trans ?_
  iterate 10 refine (dynX_canon_caseSum_v0_inr A W _ _ _ _).trans ?_
  rw [canonPrfMkC_compRename]; exact dynX_rename A W _ _ _ _ (fun v => by cases v <;> rfl)

end MkDispatch

theorem dynX_canonP_ite_halted (w : ℕ) {S : Setup}
    (body : Comp pqAtomicOps pqAuthPrimIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy))
    (ρ : Env [m5SlotShadowStHTy, (authCodec S).Q]) :
    dynX auCkRawAns (auCkRawTightSiteD w)
        (canonAuthPrimC tightWidths
          (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) body)) ρ ≤
      dynX auCkRawAns (auCkRawTightSiteD w) (canonAuthPrimC tightWidths body) ρ := by
  dsimp only [canonAuthPrimC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, dynX]
  change 0 + (if _ then 0 else _) ≤ _
  split_ifs
  · exact Nat.zero_le _
  · exact (Nat.zero_add _).le

theorem dynX_canonMk_ite_halted (w : ℕ) {S : Setup}
    (body : Comp pqAtomicOps pqPrfMkIface [m5SlotShadowStHTy, (authCodec S).Q]
      (.prod (authCodec S).R m5SlotShadowStHTy))
    (ρ : Env [m5SlotShadowStHTy, (authCodec S).Q]) :
    dynX auMkRawAns (auMkRawTightSiteD w)
        (canonPrfMkC tightWidths
          (.ite (slotHaltedAtomE (.fst .v0)) (.ret (.pair aNoneAtomicE .v0)) body)) ρ ≤
      dynX auMkRawAns (auMkRawTightSiteD w) (canonPrfMkC tightWidths body) ρ := by
  dsimp only [canonPrfMkC, Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, dynX]
  change 0 + (if _ then 0 else _) ≤ _
  split_ifs
  · exact Nat.zero_le _
  · exact (Nat.zero_add _).le

/-! ## §4. All 4 Closed `init_exactX` Bounds (`≤ 10^9`) -/

private theorem canonPrfMkC_eq_self_noQ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) (h : QueriesIn (fun _ => False) c) :
    canonPrfMkC tightWidths c = c :=
  mapQueryComp_eq_self _ (fun _ => False) (fun _ _ hg => hg.elim) c h

private theorem m5CkSend_init_noQ (S : Setup) (b : QueryBudget) :
    QueriesIn (fun _ => False) (clampPhase1 (prfCkSend1KeyKindProgH S b).init) := by
  simp only [clampPhase1, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.needsClamp,
    Bool.or_self, ite_true]
  refine ⟨trivial, (compRename_queriesIn _ _ _).2 ?_⟩
  simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH, shadowInitC, ckSendKindInitC]
  refine ⟨⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp tlAuthPrim ?_, trivial⟩,
    trivial⟩
  simp [ckSendInitDslK, QueriesIn, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim]

private theorem m5CkRecv_init_noQ (S : Setup) (b : QueryBudget) :
    QueriesIn (fun _ => False) (clampPhase1 (prfCkRecv1KeyKindProgH S b).init) := by
  simp only [clampPhase1, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.needsClamp,
    Bool.or_self, ite_true]
  refine ⟨trivial, (compRename_queriesIn _ _ _).2 ?_⟩
  simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH, shadowInitC, prfCkRecvKindInitC]
  refine ⟨⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp tlAuthPrim ?_, trivial⟩,
    trivial⟩
  simp [prfCkRecvInitLegC, QueriesIn, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim]

private theorem m5MkSend_init_noQ (S : Setup) (b : QueryBudget) :
    QueriesIn (fun _ => False) (prfMkSend1KeyKindProgH S b).init := by
  simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH, shadowInitC, mkSendKindInitC]
  refine ⟨⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp tlPrfMk ?_, trivial⟩,
    trivial⟩
  simp [mkSendInitDslK, QueriesIn, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal]

private theorem m5MkRecv_init_noQ (S : Setup) (b : QueryBudget) :
    QueriesIn (fun _ => False) (prfMkRecv1KeyKindProgH S b).init := by
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH, shadowInitC, prfMkRecvKindInitC]
  refine ⟨⟨Computational.Proofs.WordRAM.Compile.PqQueriesInLift.qin_mapComp tlPrfMk ?_, trivial⟩,
    trivial⟩
  simp [prfMkRecvInitLegC, QueriesIn, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal]

theorem m5CkSend_init_exactX {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (x : Bytes × Bytes)
    (hx : x.1.length ≤ 2 ^ 20 ∧ x.2.length ≤ 2 ^ 20) :
    let hw0 := pos64 hs.1.1
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonM5CkSendR S b w hw0).init (.cons x .nil) ≤ 1000000000 := by
  intro hw0
  have hw64 : 64 ≤ w := hs.1.1
  change exactX _ _ _ (reSampC (pqBaseSampFn w hw0)
    (canonAuthPrimC tightWidths (clampPhase1 (prfCkSend1KeyKindProgH S b).init))) _ ≤ _
  rw [canonAuthPrimC_eq_self_noQ _ (m5CkSend_init_noQ S b), reSampC_clampPhase1]
  simp only [clampPhase1, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.needsClamp,
    Bool.or_self, ite_true]
  rw [exactX_bind_ret, exactX_compRename _ _ _ _ _
    (.cons ((clampFixedE _ (.var .zero)).eval (.cons x .nil)) .nil) _
    (fun v => by cases v with | zero => rfl | succ v => nomatch v),
    exprExtra_clampPair_eq hw64 x]
  have hCore : exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (prfCkSend1KeyKindProgH S b).init)
      (.cons ((clampFixedE _ (.var .zero)).eval (.cons x .nil)) .nil) ≤ 12 + 1000000 := by
    simp only [prfCkSend1KeyKindProgH, ckSendKindInitCH, shadowInitC, ckSendKindInitC, reSampC]
    refine (exactX_bind_le _ _ _ _ _ _ (B₁ := 12 + 1000000) (B₂ := 0) ?_ ?_).trans
      (Nat.add_zero _).le
    · refine exactX_bind_le _ _ _ _ _ _ (B₁ := 12) (B₂ := 1000000) ?_ (fun _ _ => ?_)
      · show ckX hw0 (ckSendInitDslK S b.q_total) _ ≤ 12
        unfold ckSendInitDslK
        refine (ckX_bind_le hw0 _ _ _ (le_of_eq (ckX_sampleIndex hw0 _ _)) (fun _ _ =>
          ckX_bind_le hw0 _ _ _ (le_of_eq (ckX_sampleBool hw0 _)) (fun _ _ => by
            rw [ckX_ret, exprExtra_eq_zero_of_noOp _ _ rfl]))).trans (by norm_num)
      · show exprExtra _ _ _ ≤ _
        simp only [Expr.v0, exprExtra, Nat.zero_add]
        exact exprExtra_emptyRoBothAvlE_le hw64 _
    · intro _ _; exact (exprExtra_eq_zero_of_noOp _ _ rfl _).le
  omega

theorem m5CkRecv_init_exactX {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (x : Bytes × Bytes)
    (hx : x.1.length ≤ 2 ^ 20 ∧ x.2.length ≤ 2 ^ 20) :
    let hw0 := pos64 hs.1.1
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonM5CkRecvR S b w hw0).init (.cons x .nil) ≤ 1000000000 := by
  intro hw0
  have hw64 : 64 ≤ w := hs.1.1
  change exactX _ _ _ (reSampC (pqBaseSampFn w hw0)
    (canonAuthPrimC tightWidths (clampPhase1 (prfCkRecv1KeyKindProgH S b).init))) _ ≤ _
  rw [canonAuthPrimC_eq_self_noQ _ (m5CkRecv_init_noQ S b), reSampC_clampPhase1]
  simp only [clampPhase1, Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn.needsClamp,
    Bool.or_self, ite_true]
  rw [exactX_bind_ret, exactX_compRename _ _ _ _ _
    (.cons ((clampFixedE _ (.var .zero)).eval (.cons x .nil)) .nil) _
    (fun v => by cases v with | zero => rfl | succ v => nomatch v),
    exprExtra_clampPair_eq hw64 x]
  have hCore : exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (reSampC (pqBaseSampFn w hw0) (prfCkRecv1KeyKindProgH S b).init)
      (.cons ((clampFixedE _ (.var .zero)).eval (.cons x .nil)) .nil) ≤ 12 + 1000000 := by
    simp only [prfCkRecv1KeyKindProgH, prfCkRecvKindInitCH, shadowInitC, prfCkRecvKindInitC, reSampC]
    refine (exactX_bind_le _ _ _ _ _ _ (B₁ := 12 + 1000000) (B₂ := 0) ?_ ?_).trans
      (Nat.add_zero _).le
    · refine exactX_bind_le _ _ _ _ _ _ (B₁ := 12) (B₂ := 1000000) ?_ (fun _ _ => ?_)
      · show ckX hw0 (prfCkRecvInitLegC S b) _ ≤ 12
        unfold prfCkRecvInitLegC
        refine (ckX_bind_le hw0 _ _ _ (le_of_eq (ckX_sampleIndex hw0 _ _)) (fun _ _ =>
          ckX_bind_le hw0 _ _ _ (le_of_eq (ckX_sampleBool hw0 _)) (fun _ _ => by
            rw [ckX_ret, exprExtra_eq_zero_of_noOp _ _ rfl]))).trans (by norm_num)
      · show exprExtra _ _ _ ≤ _
        simp only [Expr.v0, exprExtra, Nat.zero_add, Nat.add_zero]
        exact exprExtra_emptyRoBothAvlE_le hw64 _
    · intro _ _; exact (exprExtra_eq_zero_of_noOp _ _ rfl _).le
  omega

private theorem mk_sampleIndex_exactX {w : ℕ} (hw6 : 6 ≤ w) {Γ : List (Ty pqAtomicSig)} (N : ℕ)
    (ρ : Env Γ) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (reSampC (pqBaseSampFn w (by omega))
        (Comp.sample (I := pqPrfMkIface) (.index N) .unit)) ρ = 6 := by
  change 0 + (pqECNatPrfMkG w hw6 authAnsCap).sampX _ _ = 6
  exact (Nat.zero_add _).trans
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase.pqECNatPrfMkG_sampX_eq hw6 _ _)

private theorem mk_sampleBool_exactX {w : ℕ} (hw6 : 6 ≤ w) {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) :
    exactX (auMkAns w (by omega)) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (reSampC (pqBaseSampFn w (by omega))
        (Comp.sample (I := pqPrfMkIface) .bool .unit)) ρ = 6 := by
  change 0 + (pqECNatPrfMkG w hw6 authAnsCap).sampX _ _ = 6
  exact (Nat.zero_add _).trans
    (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXBase.pqECNatPrfMkG_sampX_eq hw6 _ _)

theorem m5MkSend_init_exactX {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (u : Unit) :
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonM5MkSendR S b w hw0).init (.cons u .nil) ≤ 1000000000 := by
  intro hw0 hw6
  have hw64 : 64 ≤ w := hs.1.1
  change exactX _ _ _ (reSampC (pqBaseSampFn w hw0)
    (canonPrfMkC tightWidths (prfMkSend1KeyKindProgH S b).init)) _ ≤ _
  rw [canonPrfMkC_eq_self_noQ _ (m5MkSend_init_noQ S b)]
  simp only [prfMkSend1KeyKindProgH, mkSendKindInitCH, shadowInitC, mkSendKindInitC, reSampC]
  refine (exactX_bind_le _ _ _ _ _ _ (B₁ := 12 + 1000000) (B₂ := 0) ?_ ?_).trans (by omega)
  · refine exactX_bind_le _ _ _ _ _ _ (B₁ := 12) (B₂ := 1000000) ?_ (fun _ _ => ?_)
    · unfold mkSendInitDslK _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal
      dsimp only [mapComp, Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, reSampC]
      refine (exactX_bind_le _ _ _ _ _ _ (B₁ := 6) (B₂ := 6)
        (le_of_eq (mk_sampleIndex_exactX hw6 _ _)) fun _ _ =>
        (exactX_bind_le _ _ _ _ _ _ (B₁ := 6) (B₂ := 0)
          (le_of_eq (mk_sampleBool_exactX hw6 _)) fun _ _ => by
            show exprExtra (pqAuthEMF w) _ _ ≤ 0
            exact (exprExtra_eq_zero_of_noOp _ _ rfl _).le).trans (by omega)).trans (by omega)
    · show exprExtra _ _ _ ≤ _
      simp only [Expr.v0, exprExtra, Nat.zero_add]
      exact exprExtra_emptyRoBothAvlE_le hw64 _
  · intro _ _; exact (exprExtra_eq_zero_of_noOp _ _ rfl _).le

theorem m5MkRecv_init_exactX {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) (u : Unit) :
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonM5MkRecvR S b w hw0).init (.cons u .nil) ≤ 1000000000 := by
  intro hw0 hw6
  have hw64 : 64 ≤ w := hs.1.1
  change exactX _ _ _ (reSampC (pqBaseSampFn w hw0)
    (canonPrfMkC tightWidths (prfMkRecv1KeyKindProgH S b).init)) _ ≤ _
  rw [canonPrfMkC_eq_self_noQ _ (m5MkRecv_init_noQ S b)]
  simp only [prfMkRecv1KeyKindProgH, prfMkRecvKindInitCH, shadowInitC, prfMkRecvKindInitC, reSampC]
  refine (exactX_bind_le _ _ _ _ _ _ (B₁ := 60012 + 1000000) (B₂ := 0) ?_ ?_).trans (by omega)
  · refine exactX_bind_le _ _ _ _ _ _ (B₁ := 60012) (B₂ := 1000000) ?_ (fun _ _ => ?_)
    · unfold prfMkRecvInitLegC _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.sampleChal
      dsimp only [mapComp, Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp, reSampC]
      refine (exactX_bind_le _ _ _ _ _ _ (B₁ := 6) (B₂ := 60006)
        (le_of_eq (mk_sampleIndex_exactX hw6 _ _)) fun _ _ =>
        (exactX_bind_le _ _ _ _ _ _ (B₁ := 6) (B₂ := 60000)
          (le_of_eq (mk_sampleBool_exactX hw6 _)) fun _ _ => ?_).trans (by omega)).trans (by omega)
      show exprExtra (pqAuthEMF w) _ _ ≤ 60000
      have hb32 := pqAuthEMF_opX_le_of_pqMFOpB hw64 (.pbytesLit 32 []) rfl () (B := 60000)
        (Nat.le_of_ble_eq_true rfl)
      simp only [Computational.Proofs.SignalPqxdh.AtomicLift.mapExpr, emptyM5SlotMetaE,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.litB,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.v,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Ext.wk,
        exprExtra, Nat.zero_add, Nat.add_zero]
      rw [exprExtra_eq_zero_of_noOp (pqAuthEMF w) _ rfl _, Nat.zero_add]
      change 0 + (pqAuthEMF w).opX (.pbytesLit 32 []) () ≤ 60000
      rw [Nat.zero_add]; exact hb32
    · show exprExtra _ _ _ ≤ _
      simp only [Expr.v0, exprExtra, Nat.zero_add, Nat.add_zero]
      exact exprExtra_emptyRoBothAvlE_le hw64 _
  · intro _ _; exact (exprExtra_eq_zero_of_noOp _ _ rfl _).le

/-! ## §5. All 4 Closed `finish_exactX` Bounds -/

private theorem m5CkSend_finish_queriesIn (S : Setup) (b : QueryBudget) :
    QueriesIn CkFinTag (prfCkSend1KeyKindProgH S b).finish := by
  change QueriesIn CkFinTag (shadowFstC (ckSendKindFinishC S (AuthKindFuels.ofBudget S b)))
  unfold shadowFstC ckSendKindFinishC liftM5Comp1
  refine ⟨trivial, (compRename_queriesIn _ _ _).2 ⟨trivial, (compRename_queriesIn _ _ _).2 ?_⟩⟩
  simp [finalizeAuthM5ClosedKC, finalizeAuthM5HybKC, finalizeAuthM5BodyKC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.allHonestEcPksAuthDslK,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    mapComp, tlAuthPrim, Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSampCast,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSampH,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp,
    Computational.Proofs.SignalPqxdh.AtomicLift.castLegacySamp, QueriesIn, CkFinTag]
  change QueriesIn CkFinTag (Comp.sample (I := pqAuthPrimIface) .bool .unit)
  trivial

private theorem m5MkSend_finish_queriesIn (S : Setup) (b : QueryBudget) :
    QueriesIn FinTag (prfMkSend1KeyKindProgH S b).finish := by
  change QueriesIn FinTag (shadowFstC (mkSendKindFinishC S (AuthKindFuels.ofBudget S b)))
  unfold shadowFstC mkSendKindFinishC liftM5PrimChal1 liftM5Comp1
  refine ⟨trivial, (compRename_queriesIn _ _ _).2 ⟨trivial, (compRename_queriesIn _ _ _).2 ?_⟩⟩
  simp [finalizeAuthM5ClosedKC, finalizeAuthM5HybKC, finalizeAuthM5BodyKC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.allHonestEcPksAuthDslK,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.samplePrim,
    mapComp, tlPrfMk, Computational.Proofs.SignalPqxdh.AtomicLift.mapAuthPrimQuery,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSampCast,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSampH,
    Computational.Proofs.SignalPqxdh.AtomicLift.mapSamp,
    Computational.Proofs.SignalPqxdh.AtomicLift.castLegacySamp, QueriesIn, FinTag]
  change QueriesIn FinTag (Comp.sample (I := pqPrfMkIface) .bool .unit)
  trivial

theorem m5CkSend_finish_exactX {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) {s : ckSendShadowStHTy.denote}
    (hR : M5CkSendReach S b n c s) (bv : Bool) :
    let hw0 := pos64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonM5CkSendR S b w hw0).finish (.cons s (.cons bv .nil)) ≤
      1000000000 + 500000000 * (m0 * (m0 + 1)) := by
  intro hw0 m0
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  change exactX _ _ _ (reSampC (pqBaseSampFn w hw0)
    (canonAuthPrimC tightWidths (prfCkSend1KeyKindProgH S b).finish))
    (.cons (t := ckSendShadowStHTy) s (.cons bv .nil)) ≤ _
  rw [canonAuthPrimC_eq_self _ (m5CkSend_finish_queriesIn S b)]
  change exactX _ _ _ (reSampC _ (shadowFstC (ckSendKindFinishC S (AuthKindFuels.ofBudget S b))))
    (.cons (t := ckSendShadowStHTy) s (.cons bv .nil)) ≤ _
  simp only [shadowFstC, ckSendKindFinishC, liftM5Comp1, reSampC, reSampC_compRename]
  rw [exactX_bind_ret, exactX_compRename _ _ _ _ _ (.cons s.1 (.cons bv .nil)) _
    (fun v => by cases v <;> rfl)]
  rw [exactX_bind_ret, exactX_compRename _ _ _ _ _
    (.cons (s.1.1.2.2.2.2, (bv, s.1.1.1)) .nil) _
    (fun v => by cases v with | zero => rfl | succ v => nomatch v)]
  rw [exprExtra_eq_zero_of_noOp (pqAuthEMF w) _ rfl _,
      exprExtra_eq_zero_of_noOp (pqAuthEMF w) _ rfl _, Nat.zero_add, Nat.zero_add]
  set K := (AuthKindFuels.ofBudget S b).K_on
  change ckX hw0 (finalizeAuthM5ClosedKC true S K) (.cons (s.1.1.2.2.2.2, (bv, s.1.1.1)) .nil) ≤ _
  unfold finalizeAuthM5ClosedKC
  refine ckX_bind_ret_le hw0 _ _ _ rfl ?_
  refine ckX_bind_ret_le hw0 _ _ _ rfl ?_
  refine ckX_bind_ret_le hw0 _ _ _ rfl ?_
  refine (ckX_finalize_le hw0 hw64 hw192 S K s.1.1.2.2.2.2.1 _ (m5CkSendReach_mkFinShort hR)).trans ?_
  have hm : min K S.N_dh ≤ K := Nat.min_le_left _ _
  have hfc : finCondX S K 30000 ≤ 1303820 * (K * K) := by
    unfold finCondX
    have h1' : (4 * min K S.N_dh) * ((4 * min K S.N_dh) * eqC 30000) ≤
        (4 * K) * ((4 * K) * eqC 30000) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    have he : eqC 30000 = 65191 := rfl
    rw [he] at h1' ⊢; linarith [h1']
  have hq : 5 * (min K S.N_dh * qX) ≤ 110835000 * K := by
    have := Nat.mul_le_mul_right qX hm
    simp only [qX] at this ⊢; omega
  have hKeq : m0 = K := (AuthKindFuels.K_on_eq_M_on S b).symm
  rw [hKeq]
  have hkk : K * (K + 1) = K * K + K := by ring
  rw [hkk]
  generalize K * K = KK at hfc ⊢; omega

theorem m5MkSend_finish_exactX {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) {s : mkSendShadowStHTy.denote}
    (hR : M5MkSendReach S b n c s) (bv : Bool) :
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonM5MkSendR S b w hw0).finish (.cons s (.cons bv .nil)) ≤
      1000000000 + 500000000 * (m0 * (m0 + 1)) := by
  intro hw0 hw6 m0
  have hw64 : 64 ≤ w := hs.1.1
  have hw192 : w ≤ 192 := hs.1.2
  change exactX _ _ _ (reSampC (pqBaseSampFn w hw0)
    (canonPrfMkC tightWidths (prfMkSend1KeyKindProgH S b).finish))
    (.cons (t := mkSendShadowStHTy) s (.cons bv .nil)) ≤ _
  rw [canonPrfMkC_eq_self _ (m5MkSend_finish_queriesIn S b)]
  change exactX (I := reSampI pqPrfMkIface (pqBaseSampFn w hw0))
    (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
    (reSampC (I := pqPrfMkIface) (pqBaseSampFn w hw0)
      (shadowFstC (I := pqPrfMkIface) (mkSendKindFinishC S (AuthKindFuels.ofBudget S b))))
    (.cons (t := mkSendShadowStHTy) s (.cons (t := .bool) bv .nil)) ≤ _
  simp only [shadowFstC, mkSendKindFinishC, liftM5PrimChal1, liftM5Comp1, reSampC]
  rw [exactX_bind_ret]
  erw [reSampC_compRename (I := pqPrfMkIface) (pqBaseSampFn w hw0)]
  rw [exactX_compRename _ _ _ _ _ (.cons s.1 (.cons (t := .bool) bv .nil)) _
    (fun v => by cases v <;> rfl)]
  simp only [reSampC]
  rw [exactX_bind_ret]
  erw [reSampC_compRename (I := pqPrfMkIface) (pqBaseSampFn w hw0)]
  rw [exactX_compRename _ _ _ _ _
    (.cons (s.1.1.2.2.2.2, (bv, s.1.1.1)) .nil) _
    (fun v => by cases v with | zero => rfl | succ v => nomatch v)]
  rw [exprExtra_eq_zero_of_noOp (pqAuthEMF w) _ rfl _,
      exprExtra_eq_zero_of_noOp (pqAuthEMF w) _ rfl _, Nat.zero_add, Nat.zero_add]
  set K := (AuthKindFuels.ofBudget S b).K_on
  change mkX hw6 (finalizeAuthM5ClosedKC true S K) (.cons (s.1.1.2.2.2.2, (bv, s.1.1.1)) .nil) ≤ _
  unfold finalizeAuthM5ClosedKC
  refine mkX_bind_ret_le hw6 _ _ _ rfl ?_
  refine mkX_bind_ret_le hw6 _ _ _ rfl ?_
  refine mkX_bind_ret_le hw6 _ _ _ rfl ?_
  refine (mkX_finalize_le hw6 hw64 hw192 S K s.1.1.2.2.2.2.1 _ (m5MkSendReach_mkFinShort hR)).trans ?_
  have hm : min K S.N_dh ≤ K := Nat.min_le_left _ _
  have hfc : finCondX S K 30000 ≤ 1303820 * (K * K) := by
    unfold finCondX
    have h1' : (4 * min K S.N_dh) * ((4 * min K S.N_dh) * eqC 30000) ≤
        (4 * K) * ((4 * K) * eqC 30000) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
    have he : eqC 30000 = 65191 := rfl
    rw [he] at h1' ⊢; linarith [h1']
  have hq : 5 * (min K S.N_dh * qX) ≤ 110835000 * K := by
    have := Nat.mul_le_mul_right qX hm
    simp only [qX] at this ⊢; omega
  have hKeq : m0 = K := (AuthKindFuels.K_on_eq_M_on S b).symm
  rw [hKeq]
  have hkk : K * (K + 1) = K * K + K := by ring
  rw [hkk]
  generalize K * K = KK at hfc ⊢; omega

theorem m5CkRecv_finish_exactX {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) {s : m5SlotShadowStHTy.denote}
    (_hR : M5CkRecvReach S b n c s) (bv : Bool) :
    let hw0 := pos64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auCkAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap)
      (canonM5CkRecvR S b w hw0).finish (.cons s (.cons bv .nil)) ≤
      1000000000 + 500000000 * (m0 * (m0 + 1)) := by
  intro hw0 m0
  change exactX _ _ _ (reSampC (pqBaseSampFn w hw0)
    (canonAuthPrimC tightWidths (shadowFstC prfCkRecvKindFinishC)))
    (.cons (t := m5SlotShadowStHTy) s (.cons bv .nil)) ≤ _
  simp only [shadowFstC, prfCkRecvKindFinishC, canonAuthPrimC,
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC, compRename]
  rw [exactX_bind_ret]
  show exprExtra (pqAuthEMF w) _ _ + exprExtra (pqAuthEMF w) _ _ ≤ _
  rw [exprExtra_eq_zero_of_noOp (pqAuthEMF w) _ rfl _,
      exprExtra_eq_zero_of_noOp (pqAuthEMF w) _ rfl _]
  exact Nat.zero_le _

theorem m5MkRecv_finish_exactX {S : Setup} {b : QueryBudget} {w n c : ℕ}
    (hs : UnboundedAuthSide S b w n) {s : m5SlotShadowStHTy.denote}
    (_hR : M5MkRecvReach S b n c s) (bv : Bool) :
    let hw0 := pos64 hs.1.1
    let hw6 := ge6_of_ge64 hs.1.1
    let m0 := authKindCounts b 0
    exactX (auMkAns w hw0) (pqAuthEMF w) (pqECNatPrfMkG w hw6 authAnsCap)
      (canonM5MkRecvR S b w hw0).finish (.cons s (.cons bv .nil)) ≤
      1000000000 + 500000000 * (m0 * (m0 + 1)) := by
  intro hw0 hw6 m0
  change exactX _ _ _ (reSampC (pqBaseSampFn w hw0)
    (canonPrfMkC tightWidths (shadowFstC prfMkRecvKindFinishC)))
    (.cons (t := m5SlotShadowStHTy) s (.cons (t := .bool) bv .nil)) ≤ _
  simp only [shadowFstC, prfMkRecvKindFinishC, canonPrfMkC,
    Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.mapQueryComp, reSampC, compRename]
  rw [exactX_bind_ret]
  show exprExtra (pqAuthEMF w) _ _ + exprExtra (pqAuthEMF w) _ _ ≤ _
  rw [exprExtra_eq_zero_of_noOp (pqAuthEMF w) _ rfl _,
      exprExtra_eq_zero_of_noOp (pqAuthEMF w) _ rfl _]
  exact Nat.zero_le _

/-! ## §6. Shared `FuelPoly.eval → min (...) (...)` Arithmetic Closers -/

private theorem eight_succ_le_pow_loc (k : ℕ) : 8 * (k + 1) ≤ 2 ^ k + 56 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases Nat.lt_or_ge k 3 with hk | hk
    · rcases k with _ | _ | _ | k
      · decide
      · decide
      · decide
      · omega
    · have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      rw [Nat.pow_succ]; omega

theorem eight_bits_le_loc (x : ℕ) : 8 * bits x ≤ x + 56 := by
  unfold bits
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [Nat.log_zero_right]
  · have h1 := Nat.pow_log_le_self 2 hx.ne'
    have h2 := eight_succ_le_pow_loc (Nat.log 2 x)
    omega

theorem m5_off_arith_close {S : Setup} {b : QueryBudget} {n X : ℕ}
    (hn : n ≤ 2 ^ 20) (p : FuelPoly)
    (hX : X ≤ p.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh (n / 9))
    (hp : p.kOn2 = 0 ∧ p.kDh2 = 0 ∧ p.kOn = 0 ∧ p.kDh = 0 ∧ p.kRo = 0 ∧
          p.kOnL = 0 ∧ p.kDhL = 0 ∧ p.kH ≤ 20000 ∧ p.kL ≤ 200 ∧ p.kHL ≤ 200 ∧
          p.c ≤ 400000000) :
    X ≤ min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (10800 * (4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750) + 30 * (n + 1) + 400000000) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hH, hL, hHL, hC⟩ := hp
  simp only [FuelPoly.eval, h1, h2, h3, h4, h5, h6, h7, Nat.zero_mul, Nat.add_zero] at hX
  have hAvl : avlHeightCap (AuthKindFuels.ofBudget S b).K_cap =
      2 * bits (AuthKindFuels.ofBudget S b).K_cap := rfl
  rw [hAvl] at hX
  have hLq : n / 9 ≤ 116508 := by omega
  have hKcap3 : (AuthKindFuels.ofBudget S b).K_cap ≤ 3 * b.q_total + 1 := by
    dsimp only [AuthKindFuels.ofBudget]
    have ha : min b.q_on b.q_total ≤ b.q_total := Nat.min_le_right _ _
    have hb : min (b.q_ro + b.q_roRoot) b.q_total ≤ b.q_total := Nat.min_le_right _ _
    omega
  have h8 := eight_bits_le_loc (AuthKindFuels.ofBudget S b).K_cap
  have h_pH : p.kH * (2 * bits (AuthKindFuels.ofBudget S b).K_cap) ≤
      20000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap) := Nat.mul_le_mul_right _ hH
  have h_pL : p.kL * (n / 9) ≤ 200 * (n / 9) := Nat.mul_le_mul_right _ hL
  have h_pHL : p.kHL * (2 * bits (AuthKindFuels.ofBudget S b).K_cap * (n / 9)) ≤
      200 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap * 116508) :=
    Nat.mul_le_mul hHL (Nat.mul_le_mul_left _ hLq)
  have h_mul : 2 * bits (AuthKindFuels.ofBudget S b).K_cap * 116508 =
      233016 * bits (AuthKindFuels.ofBudget S b).K_cap := by ring
  rw [h_mul] at h_pHL
  generalize bits (AuthKindFuels.ofBudget S b).K_cap = bk at hX h8 h_pH h_pHL ⊢
  generalize (AuthKindFuels.ofBudget S b).K_cap = kc at hKcap3 h8
  refine le_min ?_ ?_ <;> omega

/-- A `polyB` certificate on the kernel-reducible `mapQueryComp` form yields the `evalCompDXG`
certificate on `canonAuthPrimC tightWidths`. -/
theorem cert_of_polyB_ck {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) (cs : List LoopCapTag) (sh : EnvBShp Γ)
    (p : FuelPoly)
    (h : polyB ((evalCompDXG auCkOpH auCkRawCH cs sh
      (mapQueryComp (fun g e => canonAuthPTagQueryG wdX tightWidths
        (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') g e) c)).map (·.1)) p = true) :
    (evalCompDXG auCkOpH auCkRawCH cs sh (canonAuthPrimC tightWidths c)).map (·.1) = some p := by
  rw [canonAuthPrimC_eq_X]; exact polyB_sound _ _ h

/-- Unified online `FuelPoly.eval → min (...) (...)` closer covering all 4 Audit-M5 PRF arms
(using `K_cap ≤ K_ro + 2 * K_on + 1` and `8 * bits K_cap ≤ K_cap + 56`). -/
theorem m5_on_arith_close_v2 {S : Setup} {b : QueryBudget} {n X cOn : ℕ}
    (hn : n ≤ 2 ^ 20)
    (hcOn : 180000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
        32768 * (AuthKindFuels.ofBudget S b).M_dh + 825 * (AuthKindFuels.ofBudget S b).K_ro +
        8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ cOn)
    (p : FuelPoly)
    (hX : X ≤ p.eval (AuthKindFuels.ofBudget S b) (AuthKindFuels.ofBudget S b).M_dh (n / 9))
    (hp : p.kOn2 = 0 ∧ p.kDh = 0 ∧ p.kDh2 = 0 ∧ p.kDhL = 0 ∧
          p.c ≤ 3500000000 ∧ p.kOn ≤ 600000000 ∧ p.kRo ≤ 250000 ∧
          p.kH ≤ 39000000 ∧ p.kL ≤ 20000 ∧ p.kHL ≤ 200 ∧ p.kOnL ≤ 5000) :
    let m0 := authKindCounts b 0
    X ≤ min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
      (8800 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) := by
  intro m0
  obtain ⟨h1, h2, h3, h4, hC, hOn, hRo, hH, hL, hHL, hOnL⟩ := hp
  simp only [FuelPoly.eval, h1, h2, h3, h4, Nat.zero_mul, Nat.add_zero] at hX
  have hAvl : avlHeightCap (AuthKindFuels.ofBudget S b).K_cap =
      2 * bits (AuthKindFuels.ofBudget S b).K_cap := rfl
  rw [hAvl] at hX
  have hLq : n / 9 ≤ 116508 := by omega
  have hKon : (AuthKindFuels.ofBudget S b).K_on ≤ b.q_total := AuthKindFuels.K_on_le_q_total S b
  have hKro : (AuthKindFuels.ofBudget S b).K_ro ≤ b.q_total := AuthKindFuels.K_ro_le_q_total S b
  have hM0 : m0 = (AuthKindFuels.ofBudget S b).K_on := (AuthKindFuels.K_on_eq_M_on S b).symm
  rw [hM0]
  have hKcapEq : (AuthKindFuels.ofBudget S b).K_cap ≤
      (AuthKindFuels.ofBudget S b).K_ro + 2 * (AuthKindFuels.ofBudget S b).K_on + 1 := by
    dsimp only [AuthKindFuels.ofBudget]; omega
  have h8 := eight_bits_le_loc (AuthKindFuels.ofBudget S b).K_cap
  have hpOn : p.kOn * (AuthKindFuels.ofBudget S b).K_on ≤
      600000000 * (AuthKindFuels.ofBudget S b).K_on := Nat.mul_le_mul_right _ hOn
  have hpRo : p.kRo * (AuthKindFuels.ofBudget S b).K_ro ≤
      250000 * (AuthKindFuels.ofBudget S b).K_ro := Nat.mul_le_mul_right _ hRo
  have hpH : p.kH * (2 * bits (AuthKindFuels.ofBudget S b).K_cap) ≤
      39000000 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap) := Nat.mul_le_mul_right _ hH
  have hpL : p.kL * (n / 9) ≤ 20000 * 116508 := Nat.mul_le_mul hL hLq
  have hpHL : p.kHL * (2 * bits (AuthKindFuels.ofBudget S b).K_cap * (n / 9)) ≤
      200 * (2 * bits (AuthKindFuels.ofBudget S b).K_cap * 116508) :=
    Nat.mul_le_mul hHL (Nat.mul_le_mul_left _ hLq)
  have hpOnL : p.kOnL * ((AuthKindFuels.ofBudget S b).K_on * (n / 9)) ≤
      5000 * ((AuthKindFuels.ofBudget S b).K_on * 116508) :=
    Nat.mul_le_mul hOnL (Nat.mul_le_mul_left _ hLq)
  have hm1 : 2 * bits (AuthKindFuels.ofBudget S b).K_cap * 116508 =
      233016 * bits (AuthKindFuels.ofBudget S b).K_cap := by ring
  have hm2 : (AuthKindFuels.ofBudget S b).K_on * 116508 =
      116508 * (AuthKindFuels.ofBudget S b).K_on := Nat.mul_comm _ _
  rw [hm1] at hpHL; rw [hm2] at hpOnL
  generalize bits (AuthKindFuels.ofBudget S b).K_cap = bk at hcOn hX h8 hpH hpHL ⊢
  generalize (AuthKindFuels.ofBudget S b).K_cap = kc at hKcapEq h8
  generalize (AuthKindFuels.ofBudget S b).K_on = ko at hcOn hX hKon hKcapEq hpOn hpOnL ⊢
  generalize (AuthKindFuels.ofBudget S b).K_ro = kr at hcOn hX hKro hKcapEq hpRo ⊢
  refine le_min ?_ ?_ <;> omega

theorem m5CkSendSplitNums_cOn_ge (S : Setup) (b : QueryBudget) :
    180000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
      32768 * (AuthKindFuels.ofBudget S b).M_dh + 825 * (AuthKindFuels.ofBudget S b).K_ro +
      8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (m5CkSendSplitNums S b).cOn := by
  rw [m5CkSendSplitNums_cOn, AuthKindFuels.min_K_on_N_dh]; omega

theorem m5MkSendSplitNums_cOn_ge (S : Setup) (b : QueryBudget) :
    180000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
      32768 * (AuthKindFuels.ofBudget S b).M_dh + 825 * (AuthKindFuels.ofBudget S b).K_ro +
      8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (m5MkSendSplitNums S b).cOn := by
  rw [m5MkSendSplitNums_cOn, AuthKindFuels.min_K_on_N_dh]; omega

theorem m5CkRecvSplitNums_cOn_ge (S : Setup) (b : QueryBudget) :
    180000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
      32768 * (AuthKindFuels.ofBudget S b).M_dh + 825 * (AuthKindFuels.ofBudget S b).K_ro +
      8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (m5CkRecvSplitNums S b).cOn := by
  rw [m5CkRecvSplitNums_cOn, AuthKindFuels.min_K_on_N_dh]; omega

theorem m5MkRecvSplitNums_cOn_ge (S : Setup) (b : QueryBudget) :
    180000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
      32768 * (AuthKindFuels.ofBudget S b).M_dh + 825 * (AuthKindFuels.ofBudget S b).K_ro +
      8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ (m5MkRecvSplitNums S b).cOn := by
  rw [m5MkRecvSplitNums_cOn, AuthKindFuels.min_K_on_N_dh]; omega

/-! ## §7. Shared Loop-Cap Tables & 12-Arm `dispatchAuthQ` Closers (Reused by All 4 `*DynX` Modules) -/

@[expose] def m5SendCaps (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, F.K_on,
   min F.K_on S.N_dh, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_on, F.K_on,
   min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, F.K_ro, F.K_ro, 1,
   avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap]

@[expose] def m5SendTags : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn,
   .kRo, .kRo, .const 1, .hCap, .hCap, .const 1, .hCap, .hCap]

theorem m5SendCaps_ok (S : Setup) (F : AuthKindFuels) (M : ℕ) :
    CapsOK F M (m5SendCaps S F ++ []) m5SendTags := by
  simp only [m5SendCaps, m5SendTags, List.append_nil, CapsOK, LoopCapTag.ok, le_refl,
    Nat.min_le_left, and_self]

@[expose] def m5SlotRecvCapsT (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh,
   min F.K_on S.N_dh, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_on,
   F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, 1,
   avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap]

@[expose] def m5SlotRecvTagsT : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kRo, .kOn, .kRo, .kRo, .kRo,
   .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .const 1, .hCap, .hCap, .const 1, .hCap, .hCap]

theorem m5SlotRecvCapsT_ok (S : Setup) (F : AuthKindFuels) (M : ℕ) :
    CapsOK F M (m5SlotRecvCapsT S F ++ []) m5SlotRecvTagsT := by
  simp only [m5SlotRecvCapsT, m5SlotRecvTagsT, List.append_nil, CapsOK, LoopCapTag.ok, le_refl,
    Nat.min_le_left, and_self]

@[expose] def m5SlotRecvCapsF (S : Setup) (F : AuthKindFuels) : List ℕ :=
  [F.K_on, min F.K_on S.N_dh, F.K_on, F.K_on, F.K_on, F.K_on, min F.K_on S.N_dh, min F.K_on S.N_dh,
   F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_ro, F.K_ro, F.K_ro, F.K_on, F.K_on, F.K_on, F.K_on,
   min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, min F.K_on S.N_dh, 1,
   avlHeightCap F.K_cap, avlHeightCap F.K_cap, 1, avlHeightCap F.K_cap, avlHeightCap F.K_cap]

@[expose] def m5SlotRecvTagsF : List LoopCapTag :=
  [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kRo, .kRo, .kRo, .kOn, .kRo, .kRo, .kRo,
   .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .kOn, .const 1, .hCap, .hCap, .const 1, .hCap, .hCap]

theorem m5SlotRecvCapsF_ok (S : Setup) (F : AuthKindFuels) (M : ℕ) :
    CapsOK F M (m5SlotRecvCapsF S F ++ []) m5SlotRecvTagsF := by
  simp only [m5SlotRecvCapsF, m5SlotRecvTagsF, List.append_nil, CapsOK, LoopCapTag.ok, le_refl,
    Nat.min_le_left, and_self]

abbrev M5OnPolyOK (p : FuelPoly) : Prop :=
  p.kOn2 = 0 ∧ p.kDh = 0 ∧ p.kDh2 = 0 ∧ p.kDhL = 0 ∧
  p.c ≤ 3500000000 ∧ p.kOn ≤ 600000000 ∧ p.kRo ≤ 250000 ∧
  p.kH ≤ 39000000 ∧ p.kL ≤ 20000 ∧ p.kHL ≤ 200 ∧ p.kOnL ≤ 5000

abbrev M5OffPolyOK (p : FuelPoly) : Prop :=
  p.kOn2 = 0 ∧ p.kDh2 = 0 ∧ p.kOn = 0 ∧ p.kDh = 0 ∧ p.kRo = 0 ∧
  p.kOnL = 0 ∧ p.kDhL = 0 ∧ p.kH ≤ 20000 ∧ p.kL ≤ 200 ∧ p.kHL ≤ 200 ∧
  p.c ≤ 400000000

abbrev M5ArmCertCk (S : Setup) (F : AuthKindFuels) {σ : Ty pqAtomicSig} (stShp : BShp σ)
    {a : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqAuthPrimIface [a, σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (P : FuelPoly → Prop) : Prop :=
  ∃ cs p,
    (evalCompDXG auCkOpH auCkRawCH cs
      (.cons (bshpBot ⟨0, 1⟩ _) (.cons stShp (.cons (bshpBot ⟨0, 1⟩ _) .nil)))
      (canonAuthPrimC tightWidths arm)).map (·.1) = some p ∧
    CapsOK F F.M_dh (compLoopCaps (canonAuthPrimC tightWidths arm) ++ []) cs ∧
    P p

abbrev M5ArmCertMk (S : Setup) (F : AuthKindFuels) {σ : Ty pqAtomicSig} (stShp : BShp σ)
    {a : Ty pqAtomicSig}
    (arm : Comp pqAtomicOps pqPrfMkIface [a, σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (P : FuelPoly → Prop) : Prop :=
  ∃ cs p,
    (evalCompDXG auMkOpH auMkRawCH cs
      (.cons (bshpBot ⟨0, 1⟩ _) (.cons stShp (.cons (bshpBot ⟨0, 1⟩ _) .nil)))
      (canonPrfMkC tightWidths arm)).map (·.1) = some p ∧
    CapsOK F F.M_dh (compLoopCaps (canonPrfMkC tightWidths arm) ++ []) cs ∧
    P p

theorem m5_ck_dispatch_exactX_on {S : Setup} {b : QueryBudget} {w n X cOn : ℕ}
    {σ : Ty pqAtomicSig} {stShp : BShp σ} {s : σ.denote}
    (hs : UnboundedAuthSide S b w n) (hSt : BShpOK (n / 9) σ stShp s)
    (hcOn : 180000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
        32768 * (AuthKindFuels.ofBudget S b).M_dh + 825 * (AuthKindFuels.ofBudget S b).K_ro +
        8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ cOn)
    {a0 : Comp pqAtomicOps pqAuthPrimIface [.nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a1 : Comp pqAtomicOps pqAuthPrimIface [.nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a2 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a3 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a4 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a5 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a6 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a7 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a8 : Comp pqAtomicOps pqAuthPrimIface [PB 192, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a9 : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a10 : Comp pqAtomicOps pqAuthPrimIface [.unit, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a11 : Comp pqAtomicOps pqAuthPrimIface [PB 32, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    (t : AuthQuery S) (h0 : (authGame S).kind t = 0) (ht : ((authGame S).encQ t).length ≤ n)
    (hBase : X ≤ dynX auCkRawAns (auCkRawTightSiteD w)
      (canonAuthPrimC tightWidths (dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (c0 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a0 M5OnPolyOK)
    (c1 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a1 M5OnPolyOK)
    (c2 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a2 M5OnPolyOK)
    (c3 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a3 M5OnPolyOK)
    (c4 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a4 M5OnPolyOK)
    (c5 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a5 M5OnPolyOK)
    (c6 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a6 M5OnPolyOK)
    (c7 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a7 M5OnPolyOK)
    (c10 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a10 M5OnPolyOK)
    (c11 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a11 M5OnPolyOK) :
    let m0 := authKindCounts b 0
    X ≤ min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
      (8800 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) := by
  have hw0 := pos64 hs.1.1
  set F := AuthKindFuels.ofBudget S b
  have hQ := BShpOK.mono (Nat.div_le_div_right ht) _ _ _ (authQ_bshpOK S t)
  have closeArm : ∀ {a : Ty pqAtomicSig}
      (arm : Comp pqAtomicOps pqAuthPrimIface [a, σ, (authCodec S).Q] (.prod (authCodec S).R σ)),
      M5ArmCertCk S F stShp arm M5OnPolyOK →
      ∀ (x : a.denote),
        dynX auCkRawAns (auCkRawTightSiteD w)
            (canonAuthPrimC tightWidths (dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))
            (.cons s (.cons ((authCodec S).qenc t) .nil)) =
          dynX auCkRawAns (auCkRawTightSiteD w) (canonAuthPrimC tightWidths arm)
            (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) →
        BShpOK (n / 9) a (bshpBot ⟨0, 1⟩ _) x →
        X ≤ min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
          (8800 * cOn + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1)) := by
    rintro a arm ⟨cs, p, hc, hcap, hp⟩ x hdisp hx
    have hD := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) F F.M_dh (n / 9)
      (auCkOpH_ok _ _ _ hs.1.1) (auCkRawCH_ok _ _ _ hw0 hs.1.2) _ cs _ p hc hcap
      (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) ⟨hx, hSt, hQ, trivial⟩
    exact m5_on_arith_close_v2 hs.2.2.1 hcOn p (hBase.trans ((le_of_eq hdisp).trans hD)) hp
  cases t with
  | initPrin u => exact closeArm a0 c0 u.val (dynX_dispatch_0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (hQ.1 _ rfl)
  | corruptIK u => exact closeArm a1 c1 u.val (dynX_dispatch_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) ((hQ.2 _ rfl).1 _ rfl)
  | genSPK u j => exact closeArm a2 c2 (u.val, j.val) (dynX_dispatch_2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((hQ.2 _ rfl).2 _ rfl).1 _ rfl)
  | genOPK u j o => exact closeArm a3 c3 (u.val, (j.val, o.val)) (dynX_dispatch_3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) ((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | sendOPK _ _ _ _ _ => exact closeArm a4 c4 _ (dynX_dispatch_4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | sendNoOPK _ _ _ _ _ => exact closeArm a5 c5 _ (dynX_dispatch_5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) ((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | recvOPK _ _ _ _ => exact closeArm a6 c6 _ (dynX_dispatch_6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | recvNoOPK _ _ _ _ => exact closeArm a7 c7 _ (dynX_dispatch_7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) ((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | roQuery _ => cases h0
  | roRootQuery _ _ => cases h0
  | revealDhSecrets => exact closeArm a10 c10 () (dynX_dispatch_10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | registerKey sk => exact closeArm a11 c11 sk (dynX_dispatch_11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl)

theorem m5_ck_dispatch_exactX_off {S : Setup} {b : QueryBudget} {w n X : ℕ}
    {σ : Ty pqAtomicSig} {stShp : BShp σ} {s : σ.denote}
    (hs : UnboundedAuthSide S b w n) (hSt : BShpOK (n / 9) σ stShp s)
    {a0 : Comp pqAtomicOps pqAuthPrimIface [.nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a1 : Comp pqAtomicOps pqAuthPrimIface [.nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a2 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a3 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a4 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a5 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a6 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a7 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a8 : Comp pqAtomicOps pqAuthPrimIface [PB 192, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a9 : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a10 : Comp pqAtomicOps pqAuthPrimIface [.unit, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a11 : Comp pqAtomicOps pqAuthPrimIface [PB 32, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    (t : AuthQuery S) (h0 : (authGame S).kind t ≠ 0) (ht : ((authGame S).encQ t).length ≤ n)
    (hBase : X ≤ dynX auCkRawAns (auCkRawTightSiteD w)
      (canonAuthPrimC tightWidths (dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (c8 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a8 M5OffPolyOK)
    (c9 : M5ArmCertCk S (AuthKindFuels.ofBudget S b) stShp a9 M5OffPolyOK) :
    X ≤ min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (10800 * (4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750) + 30 * (n + 1) + 400000000) := by
  have hw0 := pos64 hs.1.1
  set F := AuthKindFuels.ofBudget S b
  have hQ := BShpOK.mono (Nat.div_le_div_right ht) _ _ _ (authQ_bshpOK S t)
  cases t with
  | roQuery sec =>
      rcases c8 with ⟨cs, p, hc, hcap, hp⟩
      have hD := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) F F.M_dh (n / 9)
        (auCkOpH_ok _ _ _ hs.1.1) (auCkRawCH_ok _ _ _ hw0 hs.1.2) _ cs _ p hc hcap
        (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
        ⟨(((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl),
         hSt, hQ, trivial⟩
      exact m5_off_arith_close hs.2.2.1 p
        (hBase.trans ((le_of_eq (dynX_dispatch_8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _)).trans hD)) hp
  | roRootQuery rk dh =>
      rcases c9 with ⟨cs, p, hc, hcap, hp⟩
      have hD := dynX_le_of_certPoly (A := auCkRawAns) (W := auCkRawTightSiteD w) F F.M_dh (n / 9)
        (auCkOpH_ok _ _ _ hs.1.1) (auCkRawCH_ok _ _ _ hw0 hs.1.2) _ cs _ p hc hcap
        (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))
        ⟨((((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl),
         hSt, hQ, trivial⟩
      exact m5_off_arith_close hs.2.2.1 p
        (hBase.trans ((le_of_eq (dynX_dispatch_9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _)).trans hD)) hp
  | _ => exact (h0 rfl).elim

theorem m5_mk_dispatch_exactX_on {S : Setup} {b : QueryBudget} {w n X cOn : ℕ}
    {σ : Ty pqAtomicSig} {stShp : BShp σ} {s : σ.denote}
    (hs : UnboundedAuthSide S b w n) (hSt : BShpOK (n / 9) σ stShp s)
    (hcOn : 180000 + 5400 * (AuthKindFuels.ofBudget S b).K_on +
        32768 * (AuthKindFuels.ofBudget S b).M_dh + 825 * (AuthKindFuels.ofBudget S b).K_ro +
        8500 * bits (AuthKindFuels.ofBudget S b).K_cap ≤ cOn)
    {a0 : Comp pqAtomicOps pqPrfMkIface [.nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a1 : Comp pqAtomicOps pqPrfMkIface [.nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a2 : Comp pqAtomicOps pqPrfMkIface [.prod .nat .nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a3 : Comp pqAtomicOps pqPrfMkIface [.prod .nat (.prod .nat .nat), σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a4 : Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a5 : Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a6 : Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a7 : Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a8 : Comp pqAtomicOps pqPrfMkIface [PB 192, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a9 : Comp pqAtomicOps pqPrfMkIface [.prod (PB 32) (PB 32), σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a10 : Comp pqAtomicOps pqPrfMkIface [.unit, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a11 : Comp pqAtomicOps pqPrfMkIface [PB 32, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    (t : AuthQuery S) (h0 : (authGame S).kind t = 0) (ht : ((authGame S).encQ t).length ≤ n)
    (hBase : X ≤ dynX auMkRawAns (auMkRawTightSiteD w)
      (canonPrfMkC tightWidths (dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (c0 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a0 M5OnPolyOK)
    (c1 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a1 M5OnPolyOK)
    (c2 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a2 M5OnPolyOK)
    (c3 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a3 M5OnPolyOK)
    (c4 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a4 M5OnPolyOK)
    (c5 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a5 M5OnPolyOK)
    (c6 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a6 M5OnPolyOK)
    (c7 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a7 M5OnPolyOK)
    (c10 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a10 M5OnPolyOK)
    (c11 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a11 M5OnPolyOK) :
    let m0 := authKindCounts b 0
    X ≤ min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
      (8800 * cOn + 4000000000 * (m0 + 1) + 5800000000 + 150 * (n + 1)) := by
  have hw6 := ge6_of_ge64 hs.1.1
  set F := AuthKindFuels.ofBudget S b
  have hQ := BShpOK.mono (Nat.div_le_div_right ht) _ _ _ (authQ_bshpOK S t)
  have closeArm : ∀ {a : Ty pqAtomicSig}
      (arm : Comp pqAtomicOps pqPrfMkIface [a, σ, (authCodec S).Q] (.prod (authCodec S).R σ)),
      M5ArmCertMk S F stShp arm M5OnPolyOK →
      ∀ (x : a.denote),
        dynX auMkRawAns (auMkRawTightSiteD w)
            (canonPrfMkC tightWidths (dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))
            (.cons s (.cons ((authCodec S).qenc t) .nil)) =
          dynX auMkRawAns (auMkRawTightSiteD w) (canonPrfMkC tightWidths arm)
            (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) →
        BShpOK (n / 9) a (bshpBot ⟨0, 1⟩ _) x →
        X ≤ min (4000000000 * (b.q_total + 1) + 5800000000 + 150 * (n + 1))
          (8800 * cOn + 4000000000 * (authKindCounts b 0 + 1) + 5800000000 + 150 * (n + 1)) := by
    rintro a arm ⟨cs, p, hc, hcap, hp⟩ x hdisp hx
    have hD := dynX_le_of_certPoly (A := auMkRawAns) (W := auMkRawTightSiteD w) F F.M_dh (n / 9)
      (auMkOpH_ok _ _ _ hs.1.1) (auMkRawCH_ok _ _ _ hw6 hs.1.2) _ cs _ p hc hcap
      (.cons x (.cons s (.cons ((authCodec S).qenc t) .nil))) ⟨hx, hSt, hQ, trivial⟩
    exact m5_on_arith_close_v2 hs.2.2.1 hcOn p (hBase.trans ((le_of_eq hdisp).trans hD)) hp
  cases t with
  | initPrin u => exact closeArm a0 c0 u.val (dynX_mk_dispatch_0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (hQ.1 _ rfl)
  | corruptIK u => exact closeArm a1 c1 u.val (dynX_mk_dispatch_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) ((hQ.2 _ rfl).1 _ rfl)
  | genSPK u j => exact closeArm a2 c2 (u.val, j.val) (dynX_mk_dispatch_2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((hQ.2 _ rfl).2 _ rfl).1 _ rfl)
  | genOPK u j o => exact closeArm a3 c3 (u.val, (j.val, o.val)) (dynX_mk_dispatch_3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) ((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | sendOPK _ _ _ _ _ => exact closeArm a4 c4 _ (dynX_mk_dispatch_4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | sendNoOPK _ _ _ _ _ => exact closeArm a5 c5 _ (dynX_mk_dispatch_5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) ((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | recvOPK _ _ _ _ => exact closeArm a6 c6 _ (dynX_mk_dispatch_6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | recvNoOPK _ _ _ _ => exact closeArm a7 c7 _ (dynX_mk_dispatch_7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) ((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | roQuery _ => cases h0
  | roRootQuery _ _ => cases h0
  | revealDhSecrets => exact closeArm a10 c10 () (dynX_mk_dispatch_10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
  | registerKey sk => exact closeArm a11 c11 sk (dynX_mk_dispatch_11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _) (((((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl)

theorem m5_mk_dispatch_exactX_off {S : Setup} {b : QueryBudget} {w n X : ℕ}
    {σ : Ty pqAtomicSig} {stShp : BShp σ} {s : σ.denote}
    (hs : UnboundedAuthSide S b w n) (hSt : BShpOK (n / 9) σ stShp s)
    {a0 : Comp pqAtomicOps pqPrfMkIface [.nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a1 : Comp pqAtomicOps pqPrfMkIface [.nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a2 : Comp pqAtomicOps pqPrfMkIface [.prod .nat .nat, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a3 : Comp pqAtomicOps pqPrfMkIface [.prod .nat (.prod .nat .nat), σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a4 : Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a5 : Comp pqAtomicOps pqPrfMkIface [authSendQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a6 : Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a7 : Comp pqAtomicOps pqPrfMkIface [authRecvQAtomicTy, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a8 : Comp pqAtomicOps pqPrfMkIface [PB 192, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a9 : Comp pqAtomicOps pqPrfMkIface [.prod (PB 32) (PB 32), σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a10 : Comp pqAtomicOps pqPrfMkIface [.unit, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    {a11 : Comp pqAtomicOps pqPrfMkIface [PB 32, σ, (authCodec S).Q] (.prod (authCodec S).R σ)}
    (t : AuthQuery S) (h0 : (authGame S).kind t ≠ 0) (ht : ((authGame S).encQ t).length ≤ n)
    (hBase : X ≤ dynX auMkRawAns (auMkRawTightSiteD w)
      (canonPrfMkC tightWidths (dispatchAuthQ .v1 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11))
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (c8 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a8 M5OffPolyOK)
    (c9 : M5ArmCertMk S (AuthKindFuels.ofBudget S b) stShp a9 M5OffPolyOK) :
    X ≤ min (4000000000 * (b.q_total + 1) + 150 * (n + 1))
      (10800 * (4420 * bits (AuthKindFuels.ofBudget S b).K_cap + 1750) + 30 * (n + 1) + 400000000) := by
  have hw6 := ge6_of_ge64 hs.1.1
  set F := AuthKindFuels.ofBudget S b
  have hQ := BShpOK.mono (Nat.div_le_div_right ht) _ _ _ (authQ_bshpOK S t)
  cases t with
  | roQuery sec =>
      rcases c8 with ⟨cs, p, hc, hcap, hp⟩
      have hD := dynX_le_of_certPoly (A := auMkRawAns) (W := auMkRawTightSiteD w) F F.M_dh (n / 9)
        (auMkOpH_ok _ _ _ hs.1.1) (auMkRawCH_ok _ _ _ hw6 hs.1.2) _ cs _ p hc hcap
        (.cons sec (.cons s (.cons ((authCodec S).qenc (.roQuery sec)) .nil)))
        ⟨(((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl),
         hSt, hQ, trivial⟩
      exact m5_off_arith_close hs.2.2.1 p
        (hBase.trans ((le_of_eq (dynX_mk_dispatch_8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _)).trans hD)) hp
  | roRootQuery rk dh =>
      rcases c9 with ⟨cs, p, hc, hcap, hp⟩
      have hD := dynX_le_of_certPoly (A := auMkRawAns) (W := auMkRawTightSiteD w) F F.M_dh (n / 9)
        (auMkOpH_ok _ _ _ hs.1.1) (auMkRawCH_ok _ _ _ hw6 hs.1.2) _ cs _ p hc hcap
        (.cons (rk, dh) (.cons s (.cons ((authCodec S).qenc (.roRootQuery rk dh)) .nil)))
        ⟨((((((((((hQ.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl),
         hSt, hQ, trivial⟩
      exact m5_off_arith_close hs.2.2.1 p
        (hBase.trans ((le_of_eq (dynX_mk_dispatch_9 _ _ _ _ _ _ _ _ _ _ _ _ _ _ s .nil _)).trans hD)) hp
  | _ => exact (h0 rfl).elim

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthM5WPrfDynXBase
